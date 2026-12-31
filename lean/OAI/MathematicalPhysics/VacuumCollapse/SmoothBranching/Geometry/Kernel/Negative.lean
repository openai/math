module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Color
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.API
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Estimates in negative regularity and radial kernels

We need to estimate averages of fields
on scales which can be larger than the wavelength. These are
smooth compact averages, over an offset variable in `W`, depending
on parameters. The field itself need not enjoy the estimate, only its
integral against any test from a class.

* `Stamp`: test functions
* `Negative`: estimates in negative regularity
* `evaluation_negative`: an integration-by-parts lemma
* `Negative.roll`: enhancing color estimates from rolling averages
* `Radial`: the averaging kernels, and a compact reconstruction formula
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Ultra.Grow

open Ultra Filter MeasureTheory Metric
open scoped Topology FastInstances FastInstances.Normed
open Hue

variable {E W F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Qualitative regularity -/

/-- Cⁿ around every bounded point. -/
structure Nice (P : Palette) (n : ℕ) (f : Hy (Ω → E → F)) : Prop where
  cd : ∀ {x : Hy E} (i : Hy Ω), ‖x‖ ≲[P.B] 1 → Ev (ContDiffAt ℝ n (f i) x)

variable {P : Palette} {n m r s : ℕ} {c d : Hue} {a b w : Hy ℝ}

lemma Reg.nice {f : Hy (Ω → E → F)} (h : Reg P n c a f) : Nice P n f :=
  ⟨fun i hx => h.cd i hx⟩

namespace Nice

variable {f g : Hy (Ω → E → F)} {x : Hy E}

lemma diff (hf : Nice P n f) (hn : 1 ≤ n) (i : Hy Ω) (hx : ‖x‖ ≲[P.B] 1) :
    Ev (DifferentiableAt ℝ (f i) x) :=
  (hf.cd i hx).mono fun h =>
    h.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hn)

lemma cut (hf : Nice P n f) (hm : m ≤ n) : Nice P m f where
  cd i hx := (hf.cd i hx).mono fun h => h.of_le (by exact_mod_cast hm)

lemma congr (hf : Nice P n f)
    (he : ∀ (i : Hy Ω) (x : Hy E), ‖x‖ ≲[P.B] 1 → Ev (f i x = g i x)) :
    Nice P n g where
  cd i hx := by
    filter_upwards [hf.cd i hx, nhds_bound (fun z => f i z = g i z) (he i) hx] with j h e
    exact h.congr_of_eventuallyEq (EventuallyEq.symm e)

lemma map (C : Hy (F →L[ℝ] G)) (hf : Nice P n f) :
    Nice P n (fun i x => C (f i x)) where
  cd i hx := (hf.cd i hx).mono fun h => C.contDiff.comp_contDiffAt _ h

lemma add (hf : Nice P n f) (hg : Nice P n g) :
    Nice P n (fun i x => f i x + g i x) where
  cd i hx := by
    filter_upwards [hf.cd i hx, hg.cd i hx] with j h g using h.add g

lemma smul {u : Hy (Ω → E → ℝ)} (hu : Nice P n u) (hf : Nice P n f) :
    Nice P n (fun i x => u i x • f i x) where
  cd i hx := by
    filter_upwards [hu.cd i hx, hf.cd i hx] with j h g using h.smul g

lemma deriv (hf : Nice P (n + 1) f) :
    Nice P n (fun i => fderiv ℝ (f i)) where
  cd i hx := (hf.cd i hx).mono fun h => h.fderiv_right (by simp)

lemma dir (hf : Nice P (n + 1) f) (v : E) :
    Nice P n (fun i x => fderiv ℝ (f i) x v) :=
  hf.deriv.map (ContinuousLinearMap.apply ℝ F v)

end Nice

/-! ## Offset cube and tests -/

def cube (W : Type) [NormedAddCommGroup W] : Set W :=
  closedBall 0 1

lemma cube_compact [ProperSpace W] : IsCompact (cube W) :=
  isCompact_closedBall ..

lemma cube_bound {B : Budget} {y : Hy W} (hy : Ev (y ∈ cube W)) : ‖y‖ ≲[B] 1 := by
  simp only [cube, mem_closedBall, dist_zero_right] at hy
  ugrow [hy]

omit [NormedSpace ℝ E] in
lemma cube_pair {B : Budget} {x : Hy E} {y : Hy W}
    (hx : ‖x‖ ≲[B] 1) (hy : Ev (y ∈ cube W)) :
    ‖(x, y)‖ ≲[B] 1 := by
  vgrow [hx, cube_bound (B := B) hy]

variable [NormedSpace ℝ W]

lemma Nice.joint {f : Hy (Ω → E × W → F)} (hf : Nice P n f)
    (i : Hy Ω) {x : Hy E} (hx : ‖x‖ ≲[P.B] 1) :
    Ev (∀ y ∈ cube W, ContDiffAt ℝ n (f i) (x, y)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hy => hf.cd i (cube_pair hx hy)

/-- A smooth compact test. -/
structure Stamp (P : Palette) (n : ℕ) (a : Hy ℝ)
    (φ : Hy (Ω → E × W → ℝ)) : Prop where
  reg : Reg P n steady a φ
  supp : Ev (∀ i z, z.2 ∉ cube W → φ i z = 0)

namespace Stamp

variable {φ : Hy (Ω → E × W → ℝ)}

lemma cut (h : Stamp P n a φ) (hm : m ≤ n) : Stamp P m a φ :=
  ⟨h.reg.cut hm, h.supp⟩

lemma mul {u : Hy (Ω → E × W → ℝ)} (h : Stamp P n a φ)
    (hu : Reg P n steady b u) :
    Stamp P n (a * b) (fun i z => φ i z * u i z) :=
  ⟨h.reg.mul hu, h.supp.mono fun he i z hz => by rw [he i z hz, zero_mul]⟩

lemma freeze (h : Stamp P n a φ) {x : Hy E} (hx : ‖x‖ ≲[P.B] 1) :
    Stamp P n a (fun i (z : E × W) => φ i (x, z.2)) :=
  ⟨(h.reg.fix_left hx).snd_pre, h.supp.mono fun he i z hz => he i (x, z.2) hz⟩

lemma dir (h : Stamp P (n + 1) a φ) (hn : 1 ≤ n) (v : E × W) :
    Stamp P n a (fun i z => fderiv ℝ (φ i) z v) where
  reg := (h.reg.deriv hn).apply_const v
  supp := by
    filter_upwards [h.supp] with j he i z hz
    have he' : φ i =ᶠ[𝓝 z] fun _ => 0 := by
      have ho : IsOpen (cube W)ᶜ := isClosed_closedBall.isOpen_compl
      filter_upwards [continuousAt_snd (ho.mem_nhds hz)] with u hu using he i u hu
    rw [he'.fderiv_eq, fderiv_fun_const]
    rfl

end Stamp

variable [MeasureSpace W]

def stampOut (φ : Ω → E × W → ℝ) (f : Ω → E × W → F)
    (i : Ω) (x : E) : F :=
  ∫ y in cube W, φ i (x, y) • f i (x, y)

/-- A regularity estimate on a function of a parameter and
offset. This is in negative regularity in offset: we allow a
distribution loss `r`. Stamping it gives an ordinary regularity
estimate: at order `m ≤ n`, for tests of order `m + r + 1`.

Technical point: when asking for zero-order bounds, just demand
rough ones (this way we don't need to interpolate the last derivative
down to order zero). -/
structure Negative (P : Palette) (n r : ℕ) (c : Hue) (a : Hy ℝ)
    (f : Hy (Ω → E × W → F)) : Prop where
  nice : Nice P n f
  output : ∀ {m d} {w : Hy ℝ} {φ : Hy (Ω → E × W → ℝ)},
    m ≤ n → c ≤ d → (1 ≤ m ∨ d = rough) → Stamp P (m + r + 1) w φ →
      Reg P m d (w * a) (stampOut φ f)

namespace Negative

variable {f g : Hy (Ω → E × W → F)}

lemma test (h : Negative P n r c a f) (hn : 1 ≤ n)
    {φ : Hy (Ω → E × W → ℝ)} (hφ : Stamp P (n + r + 1) w φ) :
    Reg P n c (w * a) (stampOut φ f) :=
  h.output le_rfl le_rfl (.inl hn) hφ

lemma shift (h : Negative P n r c a f) (hm : m ≤ n) (hs : r ≤ s) :
    Negative P m s c a f :=
  ⟨h.nice.cut hm, fun hle hd hpos hφ =>
    h.output (hle.trans hm) hd hpos (hφ.cut (by omega))⟩

lemma cut (h : Negative P n r c a f) (hm : m ≤ n) :
    Negative P m r c a f :=
  h.shift hm le_rfl

lemma loss (h : Negative P n r c a f) (hs : r ≤ s) :
    Negative P n s c a f :=
  h.shift le_rfl hs

lemma relax (h : Negative P n r c a f) (hd : c ≤ d) : Negative P n r d a f :=
  ⟨h.nice, fun hm hd' => h.output hm (hd.trans hd')⟩

lemma mono (h : Negative P n r c a f) (hb : a ≲[P.B] b) : Negative P n r c b f :=
  ⟨h.nice, fun hm hd hp hφ =>
    (h.output hm hd hp hφ).mono ((.refl _ : _ ≲[P.B] _).mul hb)⟩

lemma small (h : Negative P n r c a f) (hb : a ≺₀[P.B] b) : Negative P n r d b f :=
  ⟨h.nice, fun hm _ _ hφ =>
    (h.output hm (le_rough _) (.inr rfl) hφ).small (by ugrow [hb])⟩

/-- To enhance color, it suffices to test values. -/
lemma recolor (h : Negative P n r c a f)
    (hc : 1 ≤ n → ∀ {w : Hy ℝ} {φ : Hy (Ω → E × W → ℝ)},
      Stamp P (1 + r + 1) w φ → ∀ x : Hy E, ‖x‖ ≲[P.B] 1 →
      Color P d (w * a) (fun i => stampOut φ f i x)) :
    Negative P n r d a f where
  nice := h.nice
  output hm hd hp hφ := by
    rcases hp with hp | rfl
    · refine (h.output hm (le_rough _) (.inr rfl) hφ).recolor ?_
      exact fun x hx => (hc (hp.trans hm) (hφ.cut (by omega)) x hx).relax hd
    · exact h.output hm (le_rough _) (.inr rfl) hφ

end Negative

variable [BorelSpace W]

lemma Negative.congr {f g : Hy (Ω → E × W → F)} (hf : Negative P n r c a f)
    (he : ∀ (i : Hy Ω) (z : Hy (E × W)), ‖z‖ ≲[P.B] 1 → Ev (f i z = g i z)) :
    Negative P n r c a g where
  nice := hf.nice.congr he
  output hm hd hp hφ := by
    refine (hf.output hm hd hp hφ).congr ?_
    intro i x hx
    have h : Ev (∀ y ∈ cube W, f i (x, y) = g i (x, y)) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hy => he i _ (cube_pair hx hy)
    filter_upwards [h] with _ h
    exact setIntegral_congr_fun measurableSet_closedBall
      (fun y hy => by rw [h y hy])

variable [FiniteDimensional ℝ W] [Measure.IsAddHaarMeasure (volume (α := W))]

lemma Nice.integrable {f : Hy (Ω → E × W → F)} (hf : Nice P n f)
    (i : Hy Ω) {x : Hy E} (hx : ‖x‖ ≲[P.B] 1) :
    Ev (IntegrableOn (fun y => f i (x, y)) (cube W)) :=
  integrable_ev volume cube_compact _ fun _ hy =>
    (hf.cd i (cube_pair hx hy)).mono fun h =>
      h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

lemma Stamp.integrable {φ : Hy (Ω → E × W → ℝ)} {f : Hy (Ω → E × W → F)}
    (hφ : Stamp P n a φ) (hf : Nice P m f)
    (i : Hy Ω) {x : Hy E} (hx : ‖x‖ ≲[P.B] 1) :
    Ev (IntegrableOn (fun y => φ i (x, y) • f i (x, y)) (cube W)) :=
  ((hφ.reg.nice.cut (Nat.zero_le _)).smul (hf.cut (Nat.zero_le _))).integrable i hx

/-! ## Algebra -/

lemma Reg.negative {f : Hy (Ω → E × W → F)} (h : Reg P n c a f) :
    Negative P n r c a f where
  nice := h.nice
  output hm hd _ hφ :=
    ((hφ.reg.cut (by omega)).smul ((h.cut hm).relax hd)).integrate volume cube_compact

namespace Negative

variable {f g : Hy (Ω → E × W → F)}

lemma zero :
    Negative P n r c a (fun _ (_ : E × W) => (0 : F)) :=
  Reg.zero.negative

lemma recolor_point (h : Negative P n r c a f)
    (hc : ∀ z : Hy (E × W), ‖z‖ ≲[P.B] 1 → Color P d a (fun i => f i z)) :
    Negative P n r d a f := by
  apply h.recolor
  intro _ w φ hφ x hx
  exact Color.integral cube_compact.measure_lt_top
    (fun i y => φ i (x, y) • f i (x, y)) (fun i => hφ.integrable h.nice i hx)
    (fun _ hy => (hφ.reg.color (cube_pair hx hy)).smul (hc _ (cube_pair hx hy)))

lemma add (hf : Negative P n r c a f) (hg : Negative P n r c a g) :
    Negative P n r c a (fun i z => f i z + g i z) where
  nice := hf.nice.add hg.nice
  output hm hd hp hφ := by
    refine ((hf.output hm hd hp hφ).add (hg.output hm hd hp hφ)).congr ?_
    intro i x hx
    filter_upwards [hφ.integrable hf.nice i hx, hφ.integrable hg.nice i hx] with _ h g
    simp only [stampOut, smul_add, integral_add h g]

omit [BorelSpace W] [FiniteDimensional ℝ W] [Measure.IsAddHaarMeasure (volume (α := W))] in
lemma neg (hf : Negative P n r c a f) :
    Negative P n r c a (fun i z => -f i z) where
  nice := hf.nice.map (-ContinuousLinearMap.id ℝ F)
  output hm hd hp hφ := by
    unfold stampOut
    simpa only [stampOut, smul_neg, integral_neg] using (hf.output hm hd hp hφ).neg

lemma sub (hf : Negative P n r c a f) (hg : Negative P n r c a g) :
    Negative P n r c a (fun i z => f i z - g i z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {ι : Type} (s : Finset ι) (f : Hy (ι → Ω → E × W → F))
    (h : ∀ j ∈ s, Negative P n r c a (f j)) :
    Negative P n r c a (fun i z => ∑ j ∈ s, f j i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih (fun k hk => h _ (Finset.mem_insert_of_mem hk)))

section
omit [BorelSpace W] [FiniteDimensional ℝ W] [Measure.IsAddHaarMeasure (volume (α := W))]

/-- Multiply by a regular coefficient by absorbing it into the test. -/
lemma smul (hf : Negative P n r c a f) {g : Hy (Ω → E × W → ℝ)}
    (hg : Reg P (n + r + 1) steady b g) :
    Negative P n r c (b * a) (fun i z => g i z • f i z) where
  nice := (hg.nice.cut (by omega)).smul hf.nice
  output hm hd hp hφ := by
    have h := hf.output hm hd hp (hφ.mul (hg.cut (by omega)))
    unfold stampOut at *
    simpa only [mul_smul, mul_assoc] using h

lemma scale (hf : Negative P n r c a f) (u : Hy ℝ) (hb : u * a ≲[P.B] b) :
    Negative P n r c b (fun i z => u • f i z) :=
  (hf.smul (Reg.const (a := u) (x := u) (by vgrow []))).mono hb

end

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma map_bound (C : Hy (F →L[ℝ] G)) (hf : Negative P n r c a f)
    (hb : ‖C‖ * a ≲[P.B] b) :
    Negative P n r c b (fun i z => C (f i z)) where
  nice := hf.nice.map C
  output hm hd hp hφ := by
    refine ((hf.output hm hd hp hφ).map_bound C (by ugrow [hb])).congr ?_
    intro i x hx
    filter_upwards [hφ.integrable hf.nice i hx] with _ h
    rw [stampOut, ← C.integral_comp_comm h]
    simp only [stampOut, map_smul]

lemma map (C : F →L[ℝ] G) (hf : Negative P n r c a f) :
    Negative P n r c a (fun i z => C (f i z)) :=
  hf.map_bound C (by ugrow [])

lemma bilin {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (C : G →L[ℝ] F →L[ℝ] H)
    (hf : Negative P n r c a f) {g : Hy (Ω → E × W → G)}
    (hg : Reg P (n + r + 1) steady b g) :
    Negative P n r c (b * a) (fun i z => C (g i z) (f i z)) := by
  let e := Module.finBasis ℝ G
  have eq (x : G) (y : F) :
      ∑ j, coordL e j x • C (e j) y = C x y := by
    have h := congrArg (C.flip y) (sum_coordL e x)
    simp only [map_sum, map_smul] at h
    exact h
  have h := Negative.sum Finset.univ
    (fun j i z => coordL e j (g i z) • C (e j) (f i z))
    (fun j _ => (hf.map (C (e j))).smul (hg.map (coordL e j)))
  simpa only [eq] using h

lemma reconstruct {ι : Type} [Fintype ι] (L : ι → F →L[ℝ] G) (R : ι → G →L[ℝ] F)
    (he : ∀ y : F, ∑ j, R j (L j y) = y)
    (h : ∀ j, Negative P n r c a (fun i z => L j (f i z))) :
    Negative P n r c a f :=
  (sum Finset.univ (fun j i z => R j (L j (f i z)))
    (fun j _ => (h j).map (R j))).congr
    (fun _ _ _ => .of_forall (he _))

lemma of_apply {f : Hy (Ω → E × W → F →L[ℝ] G)}
    (h : ∀ v : F, Negative P n r c a (fun i z => f i z v)) :
    Negative P n r c a f :=
  let e := Module.finBasis ℝ F
  .reconstruct (fun j => ContinuousLinearMap.apply ℝ G (e j)) (columnL e)
    (sum_columnL e) (fun _ => h _)

lemma pi {ι : Type} [Fintype ι] {f : Hy (Ω → E × W → ι → F)}
    (h : ∀ j, Negative P n r c a (fun i z => f i z j)) :
    Negative P n r c a f := by
  classical
  exact .reconstruct ContinuousLinearMap.proj
    (ContinuousLinearMap.single ℝ (fun _ => F)) Finset.univ_sum_single h

end Negative

/-! ## Parameter derivatives -/

lemma integral_dir [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {K : Set G}
    (hK : IsCompact K) (f : E × G → F) (x v : E)
    (h : ∀ y ∈ K, ContDiffAt ℝ 1 f (x, y)) :
    fderiv ℝ (fun z => ∫ y in K, f (z, y) ∂μ) x v =
      ∫ y in K, fderiv ℝ f (x, y) (v, 0) ∂μ := by
  let d y := (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ E G)
  have hi : IntegrableOn d K μ := ContinuousOn.integrableOn_compact hK
    fun y hy =>
      ((((h y hy).continuousAt_fderiv one_ne_zero).comp
        (continuousAt_const.prodMk continuousAt_id)).clm_comp
        continuousAt_const).continuousWithinAt
  have he : (∫ y in K, fderiv ℝ (fun z => f (z, y)) x ∂μ) = ∫ y in K, d y ∂μ :=
    setIntegral_congr_fun hK.measurableSet fun y hy =>
      (((h y hy).differentiableAt one_ne_zero).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x y)).fderiv
  rw [(hasFDerivAt_setIntegral_compact (f := fun z y => f (z, y)) hK h).fderiv, he]
  exact ContinuousLinearMap.integral_apply hi v

variable {φ : Hy (Ω → E × W → ℝ)} {f : Hy (Ω → E × W → F)}

lemma Nice.stampOut_nice (hφ : Nice P n φ) (hf : Nice P n f) :
    Nice P n (stampOut φ f) where
  cd i hx := ((hφ.smul hf).joint i hx).mono fun h =>
    contDiffAt_setIntegral_compact cube_compact h (by simp)

lemma Nice.stampOut_dir (hφ : Nice P 1 φ) (hf : Nice P 1 f) (v : E)
    (i : Hy Ω) {x : Hy E} (hx : ‖x‖ ≲[P.B] 1) :
    Ev (fderiv ℝ (stampOut φ f i) x v =
      stampOut φ (fun j z => fderiv ℝ (f j) z (v, 0)) i x +
      stampOut (fun j z => fderiv ℝ (φ j) z (v, 0)) f i x) := by
  filter_upwards [hφ.joint i hx, hf.joint i hx,
    ((hφ.cut (Nat.zero_le _)).smul (hf.dir (n := 0) (v, 0))).integrable i hx,
    ((hφ.dir (n := 0) (v, 0)).smul (hf.cut (Nat.zero_le _))).integrable i hx]
    with _ h g h₁ h₂
  have hcd (y) (hy : y ∈ cube W) : ContDiffAt ℝ 1 (φ i • f i) (x, y) :=
    (h y hy).smul (g y hy)
  refine (integral_dir volume cube_compact (φ i • f i) x v hcd).trans
    (Eq.trans ?_ (integral_add h₁ h₂))
  apply setIntegral_congr_fun cube_compact.measurableSet
  intro y hy
  exact DFunLike.congr_fun (fderiv_smul ((h y hy).differentiableAt (by decide))
    ((g y hy).differentiableAt (by decide))) (v, 0)

lemma Negative.dir (hf : Negative P (n + 1) r c a f) (v : E) :
    Negative P n (r + 1) c a (fun i z => fderiv ℝ (f i) z (v, 0)) where
  nice := hf.nice.dir _
  output := by
    intro m d w φ hm hd hp hφ
    have h := hf.output (Nat.succ_le_succ hm) hd (.inl (Nat.succ_pos _))
      (hφ.cut (by omega))
    have h₁ : Reg P m d (w * a) (fun i => fderiv ℝ (stampOut φ f i)) := by
      rcases hp with hp | rfl
      · exact h.deriv hp
      · exact h.deriv_rough
    have h₂ := hf.output (hm.trans (Nat.le_succ _)) hd hp
      ((hφ.cut (by omega)).dir (by omega) (v, 0))
    refine ((h₁.apply_const v).sub h₂).congr ?_
    intro i x hx
    exact ((hφ.reg.nice.cut (by omega)).stampOut_dir (hf.nice.cut (by omega)) v i hx).mono
      fun h => sub_eq_of_eq_add h

lemma Negative.step [FiniteDimensional ℝ E]
    (hnice : Nice P (n + 1) f)
    (hf : Negative P n r rough a f)
    (hd : ∀ v : E, Negative P n (r + 1) rough a
      (fun i z => fderiv ℝ (f i) z (v, 0))) :
    Negative P (n + 1) r rough a f where
  nice := hnice
  output := by
    intro m d w φ hm hrough hp hφ
    cases m with
    | zero => exact hf.output (Nat.zero_le _) hrough hp hφ
    | succ m =>
      replace hm : m ≤ n := Nat.le_of_succ_le_succ hm
      suffices Reg P (m + 1) rough (w * a) (stampOut φ f) from this.relax hrough
      have hf₁ := hnice.cut (Nat.succ_pos n)
      have hφ₁ := hφ.reg.nice.cut (m := 1) (by omega)
      have hm' := hf.output hm le_rfl (.inr rfl) (hφ.cut (by omega))
      have h : Reg P m rough (w * a) (fun i => fderiv ℝ (stampOut φ f i)) := by
        apply Reg.of_apply
        intro v
        have h₁ := (hd v).output hm le_rfl (.inr rfl) (hφ.cut (by omega))
        have h₂ := hf.output hm le_rfl (.inr rfl)
          ((hφ.cut (by omega)).dir (by omega) (v, 0))
        exact (h₁.add h₂).congr fun i x hx =>
          (hφ₁.stampOut_dir hf₁ v i hx).mono fun e => e.symm
      exact h.of_hasFDerivAt (fun _ hx => hm'.color hx) fun i x hx =>
        ((hφ₁.stampOut_nice hf₁).diff le_rfl i hx).mono fun h => h.hasFDerivAt

/-! ## Offset integration by parts -/

lemma ibp {u : W → ℝ} {g : W → F}
    (hs : ∀ y ∉ cube W, u y = 0)
    (hu : ∀ y ∈ cube W, ContDiffAt ℝ 1 u y)
    (hg : ∀ y ∈ cube W, ContDiffAt ℝ 1 g y)
    (v : W) :
    ∫ y in cube W, u y • fderiv ℝ g y v =
      - ∫ y in cube W, fderiv ℝ u y v • g y := by
  have hs' : tsupport u ⊆ cube W :=
    closure_minimal (fun y hy => Classical.byContradiction fun h => hy (hs y h))
      cube_compact.isClosed
  have hz (y) (hy : y ∉ cube W) : u =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [cube_compact.isClosed.isOpen_compl.mem_nhds hy] with z hz using hs z hz
  have h₁ (y) (hy : y ∉ cube W) : u y • fderiv ℝ g y v = 0 := by
    rw [hs y hy, zero_smul]
  have h₂ (y) (hy : y ∉ cube W) : fderiv ℝ u y v • g y = 0 := by
    rw [(hz y hy).fderiv_eq, fderiv_fun_const]
    exact zero_smul ℝ _
  have int {f : W → F} (hs : ∀ y ∉ cube W, f y = 0)
      (hc : ∀ y ∈ cube W, ContinuousAt f y) : Integrable f :=
    (integrableOn_iff_integrable_of_support_subset
      (fun y hy => Classical.byContradiction fun h => hy (hs y h))).mp
      (ContinuousOn.integrableOn_compact cube_compact
        fun y hy => (hc y hy).continuousWithinAt)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
      setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact int h₂ fun y hy =>
      (((hu y hy).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).smul
        (hg y hy).continuousAt
  · exact int h₁ fun y hy =>
      (hu y hy).continuousAt.smul
        (((hg y hy).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  · refine int (fun y hy => by rw [hs y hy, zero_smul]) ?_
    exact fun y hy => (hu y hy).continuousAt.smul (hg y hy).continuousAt
  · intro y _
    by_cases hy : y ∈ cube W
    · exact (hu y hy).differentiableAt one_ne_zero
    · exact (differentiableAt_const _).congr_of_eventuallyEq (hz y hy)
  · exact fun y hy => (hg y (hs' hy)).differentiableAt one_ne_zero

lemma Negative.offset (hnice : Nice P (n + 1) f) (hf : Negative P n r c a f)
    (v : W) :
    Negative P n (r + 1) c a (fun i z => fderiv ℝ (f i) z (0, v)) where
  nice := hnice.dir _
  output := by
    intro m d w φ hm hd hp hφ
    have h := hf.output hm hd hp
      ((hφ.cut (by omega)).dir (by omega) (0, v))
    refine h.neg.congr ?_
    intro i x hx
    filter_upwards [(hnice.cut (m := 1) (by omega)).joint i hx,
      (hφ.reg.nice.cut (m := 1) (by omega)).joint i hx, hφ.supp] with _ hg hu hs
    have e := ibp (u := fun y => φ i (x, y)) (g := fun y => f i (x, y))
      (fun y hy => hs i (x, y) hy)
      (fun y hy => (hu y hy).comp y (contDiffAt_const.prodMk contDiffAt_id))
      (fun y hy => (hg y hy).comp y (contDiffAt_const.prodMk contDiffAt_id)) v
    symm
    refine Eq.trans ?_ (e.trans (congrArg Neg.neg ?_))
    · exact setIntegral_congr_fun cube_compact.measurableSet fun y hy =>
        congrArg (φ i (x, y) • ·) (DFunLike.congr_fun
          (((hg y hy).differentiableAt (by decide)).hasFDerivAt.comp y
            (hasFDerivAt_prodMk_right x y)).fderiv.symm v)
    · exact setIntegral_congr_fun cube_compact.measurableSet fun y hy =>
        congrArg (fun s : ℝ => s • f i (x, y)) (DFunLike.congr_fun
          (((hu y hy).differentiableAt (by decide)).hasFDerivAt.comp y
            (hasFDerivAt_prodMk_right x y)).fderiv v)

/-! ## Evaluation on oscillating fields -/

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma boost_zero (f : E → F) (r : ℝ) (x : E) : boost r f x 0 = f x := by
  simp [boost]

open scoped ContDiff

lemma boost_cd {f : E → F} {x : E} {r : ℝ} (hr : r ≠ 0) (k : ℕ∞ω) :
    ContDiffAt ℝ k (boost r f x) 0 ↔ ContDiffAt ℝ k f x := by
  constructor
  · intro h
    have hg : ContDiffAt ℝ k (fun y => r⁻¹ • (y - x)) x :=
      contDiffAt_const.smul (contDiffAt_id.sub contDiffAt_const)
    have h' : ContDiffAt ℝ k (fun y => boost r f x (r⁻¹ • (y - x))) x :=
      ContDiffAt.comp (g := boost r f x) (f := fun y => r⁻¹ • (y - x)) x
        (by simpa using h) hg
    simpa only [boost, smul_inv_smul₀ hr, add_sub_cancel] using h'
  · intro h
    exact ContDiffAt.comp (f := fun y => x + r • y) 0 (by simpa using h)
      (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id))

lemma boost_deriv (f : E → F) (x : E) (r : ℝ) :
    fderiv ℝ (boost r f x) = boost r (fun y => r • fderiv ℝ f y) x := by
  funext z
  have h := fderiv_comp_smul (f := fun y => f (x + y)) (x := z) r
  rw [fderiv_comp_add_left] at h
  exact h

namespace BoostJet

variable {B : Budget} {f : Hy (E → F)} {x : Hy E} {ε : Hy ℝ}

lemma jet (h : BoostJet B n ε a f x) : JetAt B n a (boost ε f x) 0 := h

lemma val (h : BoostJet B n ε a f x) : ‖f x‖ ≲[B] a := by
  simpa only [boost_zero] using h.jet.val

lemma cd (h : BoostJet B n ε a f x) (he : Ev (ε ≠ 0)) :
    Ev (ContDiffAt ℝ n f x) := by
  filter_upwards [h.jet.cd, he] with _ h e using (boost_cd e _).mp h

lemma cut (h : BoostJet B n ε a f x) (hm : m ≤ n) :
    BoostJet B m ε a f x :=
  h.jet.of_le (.of_forall hm)

lemma deriv (h : BoostJet B (n + 1) ε a f x) :
    BoostJet B n ε a (fun y => ε • fderiv ℝ f y) x := by
  simpa only [boost_deriv, BoostJet] using h.jet.fderiv (k := n)

end BoostJet

/-- The parameter derivative of the evaluation point can be written
as a small displacement plus an offset motion. -/
structure Motion (P : Palette) (n : ℕ) (ε : Hy ℝ) (Y : Hy (Ω → E × W → G)) : Prop where
  nice : Nice P n Y
  split (v : E) : ∃ (u : Hy (Ω → E × W → G)) (w : Hy (Ω → E × W → W)),
    Reg P (n + 1) steady 1 u ∧ Reg P (n + 1) steady 1 w ∧
    ∀ (i : Hy Ω) (z : Hy (E × W)), ‖z‖ ≲[P.B] 1 →
      Ev (fderiv ℝ (Y i) z (v, 0) =
        ε • u i z + fderiv ℝ (Y i) z (0, w i z))

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ G]

lemma evaluation_negative {ε : Hy ℝ} (he : Ev (ε ≠ 0))
    (Y : Hy (Ω → E × W → G)) (hY : Motion P n ε Y)
    (g : Hy (G → F))
    (hg : ∀ (i : Hy Ω) (z : Hy (E × W)), ‖z‖ ≲[P.B] 1 →
      BoostJet P.B n ε a g (Y i z)) :
    Negative P n 0 rough a (fun i z => g (Y i z)) := by
  induction n generalizing F
  all_goals
    have nice : Nice P _ (fun i z => g (Y i z)) :=
      ⟨fun i hz => ((hg i _ hz).cd he).and (hY.nice.cd i hz) |>.mono
        (fun h => h.1.comp _ h.2)⟩
  case zero =>
    apply Reg.negative
    exact .of_rough fun i hz => .of_order_zero (nice.cd i hz) (hg i _ hz).val
  case succ n ih _ _ _ =>
    have hY' : Motion P n ε Y := by
      refine ⟨hY.nice.cut (Nat.le_succ _), fun v => ?_⟩
      obtain ⟨u, w, hu, hw, e⟩ := hY.split v
      exact ⟨u, w, hu.cut (Nat.le_succ _), hw.cut (Nat.le_succ _), e⟩
    have h₀ := ih hY' g (fun i z hz => (hg i z hz).cut (Nat.le_succ _))
    have h₁ := ih hY' (fun x => ε • fderiv ℝ g x) (fun i z hz => (hg i z hz).deriv)
    apply Negative.step nice h₀
    intro v
    obtain ⟨u, w, hu, hw, e⟩ := hY.split v
    let D : Hy (Ω → E × W → W →L[ℝ] F) :=
      fun i z => (fderiv ℝ (fun z => g (Y i z)) z).comp (ContinuousLinearMap.inr ℝ E W)
    have h₂ : Negative P n 1 rough a D :=
      .of_apply fun v => h₀.offset nice v
    have h := ((h₁.loss (s := 1) (by decide)).bilin (ContinuousLinearMap.apply ℝ F) hu).add
      (h₂.bilin (ContinuousLinearMap.apply ℝ F) hw)
    refine (h.mono (by ugrow [])).congr ?_
    intro i z hz
    filter_upwards [(hg i z hz).cd he, hY.nice.diff (Nat.succ_pos n) i hz, e i z hz]
      with _ h k e
    change ε • (fderiv ℝ g (Y i z) (u i z)) +
      fderiv ℝ (g ∘ Y i) z (0, w i z) = fderiv ℝ (g ∘ Y i) z (v, 0)
    rw [fderiv_comp z (h.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)) k,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e, map_add, map_smul]

end

/-! ## Rolling -/

def band : Set ℝ := Set.Icc 0 1

lemma band_compact : IsCompact band := isCompact_Icc

lemma band_interval (g : ℝ → F) :
    ∫ t in band, g t = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_Icc_eq_integral_Ioc

lemma average_close [CompleteSpace F] {B : Budget} (g : Hy (ℝ → F))
    (x : Hy F) (hi : Ev (IntegrableOn g band))
    (h : ∀ t : Hy ℝ, Ev (t ∈ band) → ‖x - g t‖ ≺₀[B] a) :
    ‖x - ∫ t in band, g t‖ ≺₀[B] a := by
  have hl := integral_little (μ := volume) band_compact.measure_lt_top
    (fun t => x - g t) h
  have he : Ev ((∫ t in band, x - g t) = x - ∫ t in band, g t) := by
    filter_upwards [hi] with _ hi
    rw [integral_sub (continuousOn_const.integrableOn_compact band_compact) hi,
      band_interval (fun _ => x), intervalIntegral.integral_const, sub_zero, one_smul]
  vgrow [he, hl]

lemma band_bound {B : Budget} {t : Hy ℝ} (h : Ev (t ∈ band)) :
    t ≲[B] 1 := by
  have hl : Ev (0 ≤ t ∧ t ≤ 1) := h
  ugrow [hl.left, hl.right]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ G] in
lemma Color.fubini [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} [SFinite μ] [SFinite ν]
    {s : Set E} {t : Set G} (ht : ν t < ⊤)
    (g : Hy (Ω → E → G → F))
    (hi : ∀ i : Hy Ω, Ev (IntegrableOn (Function.uncurry (g i)) (s ×ˢ t) (μ.prod ν)))
    (h : ∀ y : Hy G, Ev (y ∈ t) → Color P c a (fun i => ∫ x in s, g i x y ∂μ)) :
    Color P c a (fun i => ∫ x in s, ∫ y in t, g i x y ∂ν ∂μ) := by
  have hi' (i : Hy Ω) : Ev (Integrable (Function.uncurry (g i))
      ((μ.restrict s).prod (ν.restrict t))) := by
    simpa only [Measure.prod_restrict, IntegrableOn] using hi i
  have hc := Color.integral ht (fun i y => ∫ x in s, g i x y ∂μ)
    (fun i => (hi' i).mono fun h => h.integral_prod_right) h
  exact hc.congr fun i => (hi' i).mono fun h => (integral_integral_swap h).symm

/-- Roll by a tiny amount in parameter space: if this short
averaging gives better color (even before testing), we can improve
the negative-regularity estimate as well. -/
lemma Negative.roll [CompleteSpace F] (h : Negative P n r c a f)
    {v : Hy E} (hv : ‖v‖ ≺₀[P.B] 1)
    (hc : ∀ (x : Hy E) (y : Hy W), ‖x‖ ≲[P.B] 1 → ‖y‖ ≲[P.B] 1 →
      Color P d a (fun i => ∫ t in band, f i (x + t • v, y))) :
    Negative P n r d a f := by
  apply h.recolor
  intro hn w φ hφ x hx
  let A : Hy (Ω → E → F) := stampOut (fun i z => φ i (x, z.2)) f
  have hA : Reg P 1 c (w * a) A :=
    h.output hn le_rfl (.inl le_rfl) (hφ.freeze hx)
  have hy (t : Hy ℝ) (ht : Ev (t ∈ band)) : ‖x + t • v‖ ≲[P.B] 1 := by
    vgrow [hx, hv, band_bound (B := P.B) ht]
  suffices hr : Color P d (w * a) (fun i => ∫ t in band, A i (x + t • v)) by
    refine hr.near ?_
    intro i
    change ‖A i x - ∫ t in band, A i (x + t • v)‖ ≺₀[P.B] (w * a)
    apply average_close
    · exact integrable_ev volume band_compact (fun t => A i (x + t • v))
        fun t ht => (hA.cd i (hy t ht)).mono fun h =>
          h.continuousAt.comp (f := fun t : ℝ => x + t • v) (continuousAt_const.add
            (continuousAt_id.smul continuousAt_const))
    · intro t ht
      have hl := hA.lip le_rfl i (hy t ht) hx
      simp only [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg] at hl
      vgrow [hl, hv, band_bound (B := P.B) ht]
  apply Color.fubini (μ := volume) (s := band) (ν := volume) cube_compact.measure_lt_top
    (fun i t y => φ i (x, y) • f i (x + t • v, y))
  · intro i
    refine integrable_ev (G := ℝ × W) (volume.prod volume) (band_compact.prod cube_compact)
      (fun z => φ i (x, z.2) • f i (x + z.1 • v, z.2)) ?_
    intro z hz
    have ht : Ev (z.1 ∈ band) := hz.mono fun h => h.1
    have hw : Ev (z.2 ∈ cube W) := hz.mono fun h => h.2
    filter_upwards [hφ.reg.cd i (cube_pair hx hw),
      h.nice.cd i (cube_pair (hy _ ht) hw)] with _ h₁ h₂
    exact (h₁.continuousAt.comp (f := fun z : ℝ × W => (x, z.2))
      (continuousAt_const.prodMk continuousAt_snd)).smul
      (h₂.continuousAt.comp (f := fun z : ℝ × W => (x + z.1 • v, z.2))
        ((continuousAt_const.add
        (continuousAt_fst.smul continuousAt_const)).prodMk continuousAt_snd))
  · intro y hw
    simp only [integral_smul]
    exact (hφ.reg.color (cube_pair hx hw)).smul (hc x y hx (cube_bound hw))

end

namespace Radial

/-! ## Radial kernels

We use one offset cube in **eight** dimensions for both the
isotropic and the transverse averaging. The first kernel has mass
one. We construct further radial kernels by taking primitives. This
gives a compact FTC reconstruction in either of two widths.
-/

open Ultra Filter MeasureTheory Metric Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

local notation "X" => V 4

abbrev Slot := Bool × Fin 4

abbrev Offset := Slot → ℝ

def profile : ℕ → ℝ → ℝ
  | 0 => expNegInvGlue
  | n + 1 => fun t => (-1 / 2) * ∫ u in (0 : ℝ)..t, profile n u

variable (n : ℕ)

lemma profile_nonpos {t : ℝ} (ht : t ≤ 0) : profile n t = 0 := by
  induction n generalizing t with
  | zero => rw [profile]; exact expNegInvGlue.zero_of_nonpos ht
  | succ n ih =>
    have e : EqOn (profile n) (fun _ => 0) (uIcc 0 t) := by
      rw [uIcc_of_ge ht]
      exact fun _ h => ih h.2
    simp only [profile, intervalIntegral.integral_congr e, intervalIntegral.integral_zero, mul_zero]

lemma profile_deriv (h : Continuous (profile n)) (t : ℝ) :
    HasDerivAt (profile (n + 1)) ((-1 / 2) * profile n t) t := by
  rw [profile]
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter ..) h.continuousAt).const_mul _

lemma profile_cd : ContDiff ℝ ∞ (profile n) := by
  induction n with
  | zero => rw [profile]; exact expNegInvGlue.contDiff
  | succ n ih =>
    have h := profile_deriv n ih.continuous
    have e : deriv (profile (n + 1)) = fun t => (-1 / 2) * profile n t :=
      funext fun t => (h t).deriv
    rw [contDiff_infty_iff_deriv, e]
    exact ⟨fun t => (h t).differentiableAt, contDiff_const.mul ih⟩

def defining (z : Offset) : ℝ :=
  1 - ∑ i, (z i)^2

lemma defining_cd : ContDiff ℝ ∞ defining := by
  unfold defining
  fun_prop

lemma defining_pd (i : Slot) (z : Offset) : pd i defining z = -2 * z i := by
  have h (j : Slot) : DifferentiableAt ℝ (fun z : Offset => z j) z := by fun_prop
  have e (j : Slot) :
      pd i (fun z : Offset => (z j)^2) z = if j = i then 2 * z j else 0 := by
    simp only [sq, pd_fun_mul (h j) (h j), pd_proj]
    split <;> ring
  unfold defining
  rw [pd_fun_sub (by fun_prop) (by fun_prop), pd_const,
      pd_fun_sum (φ := fun j z => (z j)^2) (fun j _ => (h j).pow 2)]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

lemma defining_nonpos {z : Offset} (hz : z ∉ cube Offset) : defining z ≤ 0 := by
  by_contra h
  have hsum : ∑ i, (z i)^2 ≤ 1 := (sub_pos.mp (not_le.mp h)).le
  apply hz
  rw [cube, mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  refine abs_le_of_sq_le_sq ?_ zero_le_one
  rw [one_pow]
  exact le_trans (Finset.single_le_sum (f := fun j => (z j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hsum

def mass : ℝ :=
  ∫ z in cube Offset, profile 0 (defining z)

def weight (n : ℕ) (z : Offset) : ℝ :=
  mass⁻¹ * profile n (defining z)

lemma weight_cd : ContDiff ℝ ∞ (weight n) :=
  contDiff_const.mul ((profile_cd n).comp defining_cd)

lemma weight_zero (z : Offset) (hz : z ∉ cube Offset) : weight n z = 0 := by
  rw [weight, profile_nonpos n (defining_nonpos hz), mul_zero]

lemma weight_pd (i : Slot) (z : Offset) :
    pd i (weight (n + 1)) z = weight n z * z i := by
  have h := profile_deriv n (profile_cd n).continuous (defining z)
  change pd i (fun y => mass⁻¹ * (profile (n + 1) ∘ defining) y) z = _
  rw [pd_const_mul, pd_comp h.differentiableAt (defining_cd.differentiable (by simp) z),
    h.hasFDerivAt.fderiv, defining_pd, weight]
  simp
  ring

lemma mass_pos : 0 < mass := by
  have hs (z) (hz : z ∉ cube Offset) : profile 0 (defining z) = 0 :=
    profile_nonpos 0 (defining_nonpos hz)
  have hc : Continuous (fun z => profile 0 (defining z)) :=
    (profile_cd _).continuous.comp defining_cd.continuous
  rw [mass, setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
  · exact .of_support_subset_isCompact cube_compact
      fun z hz => Classical.byContradiction fun h => hz (hs z h)
  · intro z
    simp only [profile, Pi.zero_apply]
    exact expNegInvGlue.nonneg _
  · simp [profile, defining, expNegInvGlue.zero_iff_nonpos]

lemma weight_integral : (∫ z in cube Offset, weight 0 z) = 1 := by
  unfold weight
  rw [integral_const_mul]
  exact inv_mul_cancel₀ mass_pos.ne'

lemma weight_reg (P : Palette) (k : ℕ) : Reg P k .steady 1 (fun _ => weight n) := by
  apply Reg.fixed
  intro x _
  by_cases hx : Ev (x ∈ cube Offset)
  · exact .of_compact cube_compact
      (fun _ _ => (contDiff_infty.mp (weight_cd n) k).contDiffAt) hx
  · apply JetAt.zero.congr
    filter_upwards [ev_not.mpr hx] with _ hx
    filter_upwards [cube_compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact weight_zero _ _ hy

lemma weight_stamp (P : Palette) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) : Stamp P k 1 (fun _ (z : E × Offset) => weight n z.2) :=
  ⟨(weight_reg n P k).snd_pre, .of_forall (fun _ _ => weight_zero _ _)⟩

/-! ## Reconstruction from Laplacians -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `true` for isotropic; `false` for transverse. -/
def directions (b : Bool) : Finset (Fin 4) :=
  if b then Finset.univ else {0, 2, 3}

def lap (b : Bool) (f : X → F) (x : X) : F :=
  ∑ i ∈ directions b, pd i (pd i f) x

/-- Select a block of the offsets, keeping all or three coordinates. -/
def block (b : Bool) : Offset →L[ℝ] X :=
  ContinuousLinearMap.pi (fun i =>
    if i ∈ directions b then ContinuousLinearMap.proj (b, i) else 0)

lemma block_apply (b : Bool) (z : Offset) (i) :
    block b z i = if i ∈ directions b then z (b, i) else 0 := by
  rw [block, ContinuousLinearMap.pi_apply]
  split <;> rfl

/-- Isotropic and transverse widths. -/
def shift (t r : ℝ) : Offset →L[ℝ] X :=
  t • block true + r • block false

def move (b : Bool) (t d : ℝ) : Offset →L[ℝ] X :=
  if b then shift t d else shift d t

def moll (n : ℕ) (C : Offset →L[ℝ] X) (f : X → F) : F :=
  ∫ z in cube Offset, weight n z • f (C z)

lemma shift_apply (t r : ℝ) (z : Offset) :
    shift t r z = t • block true z + r • block false z := rfl

lemma move_apply (b : Bool) (t d : ℝ) (z : Offset) :
    move b t d z = t • block b z + d • block (!b) z := by
  cases b
  · exact add_comm _ _
  · rfl

lemma move_cd (b : Bool) (d : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Offset => move b z.1 d z.2) := by
  simp only [move_apply]
  fun_prop

lemma move_deriv (b : Bool) (t d : ℝ) (z : Offset) :
    HasDerivAt (fun s => move b s d z) (block b z) t := by
  simp only [move_apply]
  simpa only [one_smul] using
    (((hasDerivAt_id' t).smul_const (block b z)).add_const (d • block (!b) z))

lemma move_slot (b : Bool) (t d : ℝ) {i} (hi : i ∈ directions b) :
    move b t d (Pi.single (b, i) 1) = t • Pi.single i 1 := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [move_apply, block_apply, hi]
  · simp [move_apply, block_apply, hj]

lemma block_sum (b : Bool) (z : Offset) :
    block b z = ∑ i ∈ directions b, z (b, i) • Pi.single i 1 := by
  ext j
  simp [block_apply, Finset.sum_apply, Pi.single_apply]

private lemma slot_ibp (b : Bool) (t d : ℝ) {i} (hi : i ∈ directions b)
    (g : X → F) (h : ∀ z ∈ cube Offset, ContDiffAt ℝ 1 g (move b t d z)) :
    (∫ z in cube Offset, weight n z • z (b, i) • g (move b t d z)) =
      -(t • moll (n + 1) (move b t d) (pd i g)) := by
  let C := move b t d
  let v : Offset := Pi.single (b, i) (1 : ℝ)
  have e := ibp (weight_zero (n + 1))
    (fun _ _ => ((weight_cd _).of_le (by simp)).contDiffAt)
    (g := g ∘ C) (fun z hz => (h z hz).comp z C.contDiff.contDiffAt) v
  have hw (z : Offset) :
      fderiv ℝ (weight (n + 1)) z v = weight n z * z (b, i) :=
    weight_pd n (b, i) z
  simp only [hw, mul_smul, Function.comp_apply] at e
  rw [← neg_neg (∫ z in cube Offset, weight n z • z (b, i) • g (move b t d z)), ← e,
    moll, ← integral_smul]
  congr 1
  refine setIntegral_congr_fun cube_compact.measurableSet ?_
  intro z hz
  dsimp only
  have hc : C v = t • Pi.single i 1 := move_slot b t d hi
  rw [fderiv_comp z ((h z hz).differentiableAt one_ne_zero) C.differentiableAt,
      ContinuousLinearMap.comp_apply, C.fderiv, hc, map_smul, smul_comm]
  rfl

section
open SmoothBranching.Extensions

variable (b : Bool) (t d : ℝ) (f : X → F)
    (h : ∀ z ∈ cube Offset, ContDiffAt ℝ 2 f (move b t d z))
include h

private lemma joint (z : Offset) (hz : z ∈ cube Offset) :
    ContDiffAt ℝ 1 (fun p : ℝ × Offset => weight n p.2 • f (move b p.1 d p.2)) (t, z) :=
  (((weight_cd n).of_le (by simp)).contDiffAt.comp _ contDiffAt_snd).smul
    (((h z hz).of_le (show 1 ≤ _ by decide)).comp
      (f := fun p : ℝ × Offset => move b p.1 d p.2) (t, z)
      (((move_cd b d).of_le (by simp)).contDiffAt))

lemma moll_cd :
    ContDiffAt ℝ 1 (fun t => moll n (move b t d) f) t :=
  contDiffAt_setIntegral_compact (f := fun t z => weight n z • f (move b t d z))
    cube_compact (joint n b t d f h) (by decide)

lemma moll_deriv :
    HasDerivAt (fun t => moll n (move b t d) f)
      (-(t • moll (n + 1) (move b t d) (lap b f))) t := by
  let C := move b t d
  let G (i : Fin 4) (z : Offset) :=
    weight n z • z (b, i) • pd i f (C z)
  have ed (z) (hz : z ∈ cube Offset) :
      deriv (fun s => weight n z • f (move b s d z)) t = ∑ i ∈ directions b, G i z := by
    have hd := ((((h z hz).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      t (move_deriv b t d z)).const_smul (weight n z)).deriv
    rw [block_sum b z, map_sum, Finset.smul_sum] at hd
    simp only [map_smul] at hd
    exact hd
  have h₁ i z (hz : z ∈ cube Offset) : ContDiffAt ℝ 1 (pd i f) (C z) :=
    (h z hz).pd i le_rfl
  have hint i : IntegrableOn (G i) (cube Offset) :=
    ContinuousOn.integrableOn_compact cube_compact
      fun z hz => ((weight_cd n).continuous.continuousAt.smul
        (continuousAt_apply (b, i) z |>.smul
          ((h₁ i z hz).continuousAt.comp C.continuous.continuousAt))).continuousWithinAt
  have es :
      moll (n + 1) C (lap b f) = ∑ i ∈ directions b, moll (n + 1) C (pd i (pd i f)) := by
    simp only [moll, lap, Finset.smul_sum]
    apply integral_finsetSum
    intro i _
    exact ContinuousOn.integrableOn_compact cube_compact fun z hz =>
      ((weight_cd (n + 1)).continuous.continuousAt.smul
        (((h₁ i z hz).pd (m := 0) i (by simp)).continuousAt.comp
          C.continuous.continuousAt)).continuousWithinAt
  have hd := hasDerivAt_setIntegral_compact (μ := volume)
    (f := fun s z => weight n z • f (move b s d z))
    cube_compact (joint n b t d f h)
  rw [setIntegral_congr_fun cube_compact.measurableSet ed,
      integral_finsetSum _ (fun i _ => hint i),
      Finset.sum_congr rfl (fun i hi => slot_ibp n b t d hi (pd i f) (h₁ i)),
      Finset.sum_neg_distrib, ← Finset.smul_sum, ← es] at hd
  exact hd

end

variable [CompleteSpace F]

lemma moll_zero (f : X → F) :
    moll 0 (shift 0 0) f = f 0 := by
  simp only [moll, shift_apply, zero_smul, add_zero, integral_smul_const, weight_integral,
    one_smul]

lemma ftc {f g : ℝ → F} (h : ∀ t ∈ band, ContDiffAt ℝ 1 f t)
    (hd : ∀ t ∈ band, HasDerivAt f (g t) t) :
    ∫ t in band, g t = f 1 - f 0 := by
  have he : uIcc 0 1 = band := uIcc_of_le zero_le_one
  rw [band_interval]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [he]; exact hd) ?_
  apply ContinuousOn.intervalIntegrable
  rw [he]
  have hc : ContinuousOn (deriv f) band := fun t ht =>
    (((h t ht).continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := (1 : ℝ)))).continuousWithinAt
  exact hc.congr (fun t ht => (hd t ht).deriv.symm)

/-- Width reconstruction. -/
lemma reconstruction (b : Bool) (d : ℝ) (f : X → F) (t v : ℝ → ℝ)
    (ht : ∀ s ∈ band, ContDiffAt ℝ 1 t s)
    (hv : ∀ s ∈ band, HasDerivAt t (v s) s)
    (hf : ∀ s ∈ band, ∀ z ∈ cube Offset, ContDiffAt ℝ 2 f (move b (t s) d z)) :
    moll n (move b (t 0) d) f = moll n (move b (t 1) d) f +
      ∫ s in band, (v s * t s) • moll (n + 1) (move b (t s) d) (lap b f) := by
  let g s := moll n (move b (t s) d) f
  have hg (s) (hs : s ∈ band) : ContDiffAt ℝ 1 g s :=
    (moll_cd n b _ d f (hf s hs)).comp s (ht s hs)
  have h := ftc hg (g := fun s => -((v s * t s) • moll (n + 1) (move b (t s) d) (lap b f)))
    (fun s hs => by
      rw [mul_smul, ← smul_neg]
      exact (moll_deriv n b _ d f (hf s hs)).scomp s (hv s hs))
  rw [integral_neg] at h
  have he := congrArg Neg.neg h
  rw [neg_neg, neg_sub] at he
  rw [he]
  exact (add_sub_cancel ..).symm

end Radial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
