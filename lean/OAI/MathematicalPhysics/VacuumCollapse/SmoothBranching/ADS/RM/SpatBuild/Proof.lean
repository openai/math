module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SpatBuild.Tensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsDyadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrame

/-!
# Construction of spatial operators

Contract `SpatAPI`, in particular its spatial quantization
(`SpatAPI.shoot`). We have to make operators with prescribed symbol
both spatially on each slice and (with the paired calculus and
smooth completions) in a space-time cone. Compare ADS Xlocal
(construction of the root operator).

To construct spatial operators with completions from matching
symbols, divide out powers of z from the difference of symbols.
Then, instead of quantizing a piecewise symbol, we can work with
smooth symbols times stationary scalar multipliers. There'll be
one term with multiplier one, and one term with multiplier
`z₊ ^ k` (and smooth completions). See `reduce`.

Such scalar multipliers are already in the sewn calculus; and they
preserve spatial profiles when multiplying the symbol.

We reduce further, to symbols supported in stripes sparse in
spatial frequency (`sparse`). First, it's enough to obtain the exact
symbol at high frequencies if the slice symbols are controlled at
all scales (`Mask.fill`). Second, we can superpose results for pieces
of the symbol cut out by an annular partition of unity. We can take
these cutoffs supported in arbitrarily thin annuli repeated at
scales separated by a large factor.

`Grid` packages the parameters for the sparse case. We prove some
geometry of the partition and of related cutoffs, including facts
about which scale index is relevant (`Pins`).

For such a sparse problem the construction amounts to combining
single-scale operators as in Spat.Tensor, with exact spectral support
gettable by squeezing each between spatial spectral cutoffs.
The slice calculus readily applies. For the space-time cone we
compare to a proxy `shield` which has additional temporal cutoffs.
The proxy is in the paired calculus by `Packet.gate`, geometric-scale
summation, and composition. Its exact agreement from cone to cone
uses scale separation, exact temporal bandwidth, and `FiberSymbol.left`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SpatBuild

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix
open Micro Ultra Set Filter MeasureTheory
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped SchwartzMap FourierTransform Real Topology
sb_fix_matrix

open Spat

section

variable {I J : Type} [Fintype I] [Fintype J] {b : Budget}
variable {A p : Hy ℝ} {m : ℝ} {k n : ℕ}

structure Tint (k : ℕ) (μ : S3 → ℂ) : Prop where
  cont : Continuous μ
  apply [HPeriod] {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {A : Hy ℝ} {n : ℕ} {a : Hy (Page.space.Sym I J)}
      (ha : Profile .space b A 1 n k a) :
    Profile .space b A 1 n k (fun x ξ => μ x • a x ξ)

def dye [Period] (μ : S3 → ℂ) : COp I I := scalarOp (fun x => μ x.2)

structure Mask (k : ℕ) (M : Option Bool → S3 → ℂ) : Prop where
  tint (o) : Tint k (M o)
  glue (q : ESU) : M none q.2 = M (some (decide (0 ≤ ESU.z q))) q.2
  sewn [HPeriod] {I : Type} [Fintype I] {b : Budget} :
    Sewn b 1 0 .T .T k (dye (I := I) (M none)) (fun s => dye (M (some s)))
  principal [HPeriod] {I : Type} [Fintype I] [DecidableEq I] {b : Budget} (s : Bool) :
    Principal b 1 0 (dye (I := I) (M (some s))) (fun q _ => M (some s) q.2 • 1)

section
variable [SnapAPI]

theorem tint_smooth {μ : S3 → ℂ} (h : Cm S3 2 μ) : Tint k μ where
  cont := h.continuous
  apply ha := Profile.with_smooth (ContinuousLinearMap.lsmul ℝ ℂ) ha (Ev.of_forall le_rfl) h

def upper (k : ℕ) : Option Bool → S3 → ℂ
  | some true => fun x => ↑(S3.z x ^ k)
  | some false => fun _ => 0
  | none => fun x => if 0 ≤ S3.z x then ↑(S3.z x ^ k) else 0

omit [SnapAPI] in
theorem cm_upper {j} (s : Bool) : Cm S3 j (upper k (some s)) := by
  cases s
  · exact cm_const
  · exact (S3.cm_z.pow k).postcomp Complex.ofRealCLM.contDiff

theorem tint_upper (hk : k = 1 ∨ k = 2) (o : Option Bool) : Tint k (upper k o) := by
  obtain _|s := o
  case some => exact tint_smooth (cm_upper s)
  have hk0 : k ≠ 0 := by omega
  constructor
  · refine Continuous.if_le (cm_upper (k := k) (j := 1) true).continuous continuous_const
      continuous_const (S3.cm_z (k := 1)).continuous ?_
    intro x hx
    simp [← hx, hk0]
  intro _ I J _ _ b A n a ha
  have hz := (tint_smooth (cm_upper (k := k) true)).apply ha
  have h1 : Ev (1 ≤ (1 : ℝ)) := .of_forall le_rfl
  refine (hz.glue Profile.zero h1 ?_ ?_).congr ?_
  · exact .of_forall fun x hx => by
      change S3.z x = 0 at hx
      funext ξ
      simp [upper, hx, hk0]
  · intro hk'
    have : k = 2 := by omega
    subst k
    filter_upwards [ha.cm h1] with _ hac x hx i ξ
    change S3.z x = 0 at hx
    change Qderiv i (fun y => ((S3.z y ^ 2 : ℝ) : ℂ) • a y ξ) x =
      Qderiv i (fun _ => 0) x
    simp only [Complex.coe_smul, pow_two, mul_smul, Qderiv]
    have hf : Cm S3 1 (fun y => a y ξ) := hac ξ
    rw [frD_smul _ S3.cm_z.cmAt (S3.cm_z.cmAt.smul hf.cmAt), hx, frD_const]
    simp
  · exact .of_forall (by
      intro _
      funext x ξ
      dsimp only [Page.z, upper]
      split
      · rfl
      · simp)

variable [RoughAPI] [SeamAPI] [SymbolAPI]

theorem mask_one : Mask k (fun _ _ => 1) where
  tint _ := tint_smooth cm_const
  glue _ := rfl
  sewn := Sewn.scalar (Coeff.const_std 1)
  principal _ := (Coeff.const_std 1).principal_scalarOp

theorem mask_upper (hk : k = 1 ∨ k = 2) : Mask k (upper k) where
  tint := tint_upper hk
  glue q := by
    by_cases h : 0 ≤ S3.z q.2 <;> simp [upper, ESU.z, h]
  sewn := by
    refine Sewn.scalar_match (fun s => Coeff.of_spatial (cm_upper s)) (Coeff.const_std 1) ?_
    exact .of_forall fun q => by simp [upper, ESU.z, Complex.real_smul]
  principal s := (Coeff.of_spatial (cm_upper s)).principal_scalarOp

end

/-! ## Division -/

section

variable [HPeriod] {a d : Hy (SpatialSym I J)}

theorem symbol_sub (ha : SpatialSymbol b A m a) (hd : SpatialSymbol b A m d) :
    SpatialSymbol b A m (a - d) where
  per := (ha.per.and hd.per).mono fun h ξ hξ => (h.1 ξ hξ).sub (h.2 ξ hξ)
  jet s x hx c hc ξ hξ := (ha.jet s x hx c hc ξ hξ).sub (hd.jet s x hx c hc ξ hξ)

def blow (a : SpatialSym I J) (ξ : V 3) : SpatialSym I J :=
  fun q t => a q (ξ + brk ξ • t)

theorem symbol_blow (ha : SpatialSymbol b A m a)
    (c : ℝ) (hc : 0 < c) (ξ : Hy (V 3)) (hξ : Ev (c ≤ ‖ξ‖))
    (s : Hy Patch) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) :
    AllJetAt b (A * brk ξ ^ m) (fun z : V 4 × V 3 => blow a ξ (s.pt z.1) z.2) (x, 0) := by
  apply uncenter
  simp only [Prod.snd_add, zero_add]
  exact ha.jet s x hx c hc ξ hξ

theorem symbol_cm [LocalGeoAPI] (ha : SpatialSymbol b A m a) (c : ℝ) (hc : 0 < c) :
    Ev (∀ ξ, c ≤ ‖ξ‖ → Cm ESU 1 (fun q => a q ξ)) := by
  refine ev_forall.mpr fun ξ => ev_imp.mpr fun hξ => ?_
  have h : Ev (∀ (s : Patch) (x : V 4), ‖x‖ ≤ 1/4 →
      ContDiffAt ℝ 1 (fun y => a (s.pt y) ξ) x) := by
    refine ev_forall.mpr fun s => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [(symbol_blow ha c hc ξ hξ s x hx 1).cd] with i h
    simpa [Function.comp_def, blow] using h.comp x
      (f := fun y => (y, 0)) (contDiffAt_id.prodMk contDiffAt_const)
  filter_upwards [h] with i h q
  obtain ⟨s, x, hx, rfl⟩ := Patch.cover q
  exact (s.cmAt_pt (by simp)).mpr (h s x (by linarith only [hx]))

def Vanish (a : Hy (SpatialSym I J)) : Prop :=
  ∀ c : ℝ, 0 < c → Ev (∀ q, ESU.z q = 0 → ∀ ξ, c ≤ ‖ξ‖ → a q ξ = 0)

def strip (a : SpatialSym I J) : SpatialSym I J :=
  fun q ξ => wallDiv (fun x => a x ξ) q

variable [DivisionAPI]

omit [DivisionAPI] [HPeriod] in
theorem center {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : Hy E} {f : Hy (E → F)}
    (h : AllJetAt b A f x) : AllJetAt b A (fun z => f (x+z)) 0 :=
  .comp_add_left x (by simpa only [add_zero])

theorem symbol_strip (ha : SpatialSymbol b A m a) (hz : Vanish a) :
    SpatialSymbol b A m (strip a) where
  per := ha.per.mono fun h ξ hξ => wallDiv_per (h ξ hξ)
  jet s x hx c hc ξ hξ := by
    have h := wallDiv_jet (symbol_blow ha c hc ξ hξ) ?_ s x hx
    · simpa only [Prod.snd_add, zero_add] using! center h
    · filter_upwards [hξ, hz (c/2) (by positivity)] with i hξ hz
      have h : Continuous (fun t : V 3 => ‖ξ + brk ξ • t‖) := by fun_prop
      filter_upwards [h.continuousAt.eventually (le_mem_nhds
        (show c/2 < ‖ξ + brk ξ • (0 : V 3)‖ by simpa using (half_lt_self hc).trans_le hξ))]
        with t ht q he
      exact hz q he _ ht

theorem factor [LocalGeoAPI] {f : Hy (Bool → SpatialSym I J)}
    (hk : k = 1 ∨ k = 2) (hf : ∀ s : Bool, SpatialSymbol b A m (f s)) (hm : Match k f) :
    ∃ g : Hy (SpatialSym I J), SpatialSymbol b A m g ∧
      ∀ c : ℝ, 0 < c → Ev (∀ q ξ, c ≤ ‖ξ‖ →
        (ESU.z q ^ k) • g q ξ = f true q ξ - f false q ξ) := by
  let a : Hy (SpatialSym I J) := f true - f false
  have ha := symbol_sub (hf true) (hf false)
  have hz : Vanish a := fun c hc =>
    (hm.val c hc).mono fun h q he ξ hξ => sub_eq_zero.mpr (h q he ξ hξ)
  have hs := symbol_strip ha hz
  rcases hk with rfl | rfl
  · refine ⟨_, hs, fun c hc => ?_⟩
    filter_upwards [hz c hc] with i hz q ξ hξ
    rw [pow_one]
    exact smul_wallDiv (fun he => hz q he ξ hξ)
  have hz' : Vanish (strip a) := by
    intro c hc
    filter_upwards [hz c hc, hm.der le_rfl c hc, symbol_cm (hf true) c hc,
      symbol_cm (hf false) c hc] with i hz hd ht hf q he ξ hξ
    refine wallDiv_eq_zero ((ht ξ hξ).sub (hf ξ hξ)) (fun q he => hz q he ξ hξ) he ?_
    intro i
    exact (frD_sub _ (ht ξ hξ q) (hf ξ hξ q) i).trans (sub_eq_zero.mpr (hd q he ξ hξ i))
  refine ⟨_, symbol_strip hs hz', fun c hc => ?_⟩
  filter_upwards [hz c hc, hz' c hc] with i hz hz' q ξ hξ
  rw [pow_two, mul_smul]
  calc
    _ = ESU.z q • strip a q ξ := congrArg _ (smul_wallDiv fun he => hz' q he ξ hξ)
    _ = _ := smul_wallDiv (fun he => hz q he ξ hξ)

end

/-! ## Superposition -/

def Seed [HPeriod] (b : Budget) (A : Hy ℝ) (m : ℝ) (k : ℕ) (ε R : ℝ)
    (f : Hy (Bool → SpatialSym I J)) : Prop :=
  ∃ X Y, DoubleShot b A m k ε R X Y f

theorem both_rad {ζ : V 4} (hζ : 1 < ‖ζ‖) (hb : both (ζ 0) (rad (space ζ))) :
    1 / 1000 ≤ rad (space ζ) := by
  by_contra! h
  apply hζ.not_ge
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
  intro i
  cases i using Fin.cases with
  | zero => exact hb.2.trans (by linarith)
  | succ i => exact (norm_le_pi_norm (space ζ) i).trans ((norm_le_rad _).trans (by linarith))

section
variable [HPeriod] [SnapAPI] {ε R : ℝ} {X X' : Hy (COp I J)}
variable {a d : Hy (SpatialSym I J)} {f g : Hy (Bool → SpatialSym I J)}

theorem shot_congr (h : Shot b A m k ε R X a)
    (he : ∀ c : ℝ, 0 < c → Ev (∀ q ξ, c ≤ rad ξ → a q ξ = d q ξ)) :
    Shot b A m k ε R X d :=
  ⟨h.localTime, fun t => congr (h.roll t) (.of_forall rfl) fun c hc =>
    (he c hc).mono fun e x => e (t, x), h.narrow, h.shift⟩

variable [SymbolAPI]

def bulk (f : Bool → SpatialSym I J) : SpatialSym I J :=
  fun q => f (decide (0 ≤ ESU.z q)) q

omit [SnapAPI] in
theorem Seed.vary (h : Seed b A m k ε R f)
    (he : Ev (∀ s q ξ, 1/1000 ≤ rad ξ → f s q ξ = g s q ξ))
    (hm : ∀ X, Shot b A m k ε R X (bulk f) → Shot b A m k ε R X (bulk g))
    (hs : ∀ (s : Bool) Y, Shot b A m k ε R Y (f s) → Shot b A m k ε R Y (g s)) :
    Seed b A m k ε R g := by
  obtain ⟨X, Y, h⟩ := h
  refine ⟨X, Y, hm _ h.main, fun s => hs _ _ (h.side s), ?_⟩
  intro L N _ _ Z W l r hl hr hZ hW hl' hr'
  obtain ⟨hs, hp⟩ := h.paired hl hr hZ hW hl' hr'
  refine ⟨hs, fun s => (hp s).congr (.of_forall rfl) ?_⟩
  filter_upwards [he, hl'] with i e el q ζ hζ
  by_cases z : l q ζ = 0
  · simp [z]
  rw [e s q _ (both_rad hζ (el q ζ hζ z))]

theorem Seed.congr (h : Seed b A m k ε R f)
    (he : ∀ c : ℝ, 0 < c → Ev (∀ s q ξ, c ≤ rad ξ → f s q ξ = g s q ξ)) :
    Seed b A m k ε R g := by
  refine h.vary (he _ (by norm_num)) (fun _ h => ?_) (fun s _ h => ?_)
  · exact shot_congr h fun c hc => (he c hc).mono fun e q => e _ q
  · exact shot_congr h fun c hc => (he c hc).mono fun e => e s

variable [TimeAPI] [RoughAPI]

omit [SymbolAPI] in
theorem shot_add (h : Shot b A m k ε R X a) (g : Shot b A m k ε R X' d) :
    Shot b A m k ε R (X+X') (a+d) where
  localTime := by
    filter_upwards [h.localTime, g.localTime] with i h g
    rw [(h.add g).read]; exact h.add g
  roll t := by
    refine congr (add (h.roll t) (g.roll t)) ?_ (fun _ _ => .of_forall fun _ _ _ => rfl)
    filter_upwards [h.localTime, g.localTime] with i h g
    exact congrFun (h.add g).read.symm t
  narrow := by
    filter_upwards [h.narrow, g.narrow] with u h g j i ne
    by_cases z : X.get j i = 0
    · exact g j i (by simpa [MatOp.add_get, z] using ne)
    exact h j i z
  shift hm := (h.shift hm).add (g.shift hm)

variable [SeamAPI]

theorem Seed.add (h : Seed b A m k ε R f) (h' : Seed b A m k ε R g) :
    Seed b A m k ε R (f + g) := by
  obtain ⟨X, Y, h⟩ := h
  obtain ⟨X', Y', h'⟩ := h'
  refine ⟨X+X', Y+Y', shot_add h.main h'.main, fun s => shot_add (h.side s) (h'.side s), ?_⟩
  intro L N _ _ Z W l r hl hr hZ hW hl' hr'
  obtain ⟨hs, hp⟩ := h.paired hl hr hZ hW hl' hr'
  obtain ⟨hs', hp'⟩ := h'.paired hl hr hZ hW hl' hr'
  simp only [Pi.add_apply, MatOp.mul_add, MatOp.add_mul, Matrix.mul_add, Matrix.add_mul]
  exact ⟨hs.add hs', fun s => (hp s).add (hp' s)⟩

/-- Reduce matching symbols to a single smooth symbol times a mask. -/
theorem reduce [DivisionAPI] [LocalGeoAPI]
    (hk : k = 1 ∨ k = 2) (hf : ∀ s : Bool, SpatialSymbol b A m (f s)) (hm : Match k f)
    (step : ∀ {M : Option Bool → S3 → ℂ}, Mask k M →
      ∀ {a : Hy (SpatialSym I J)}, SpatialSymbol b A m a →
      Seed b A m k ε R (fun s => paint (M (some s)) a)) :
    Seed b A m k ε R f := by
  obtain ⟨a, ha, he⟩ := factor hk hf hm
  refine ((step (mask_upper hk) ha).add (step mask_one (hf false))).congr fun c hc => ?_
  filter_upwards [he (c/2) (by positivity)] with i he s q ξ hξ
  cases s
  · simp [upper, paint]
  · simp only [Pi.add_apply, upper, paint, one_smul, Complex.coe_smul]
    exact (eq_sub_iff_add_eq).mp (he q ξ (by linarith only [radJ ξ, hξ]))

end

/-! ## Slice estimates -/

section
variable [HPeriod] [SnapAPI] {a : Hy (SpatialSym I J)}

theorem Packet.profile (ha : Packet b A a) (t : Hy ℝ) :
    Profile .space b A 1 n k (fun x => a (t, x)) := by
  obtain ⟨L, hL, supp⟩ := ha.supp
  refine Profile.of_jet (.of_forall trivial) ?_
  intro (s : Hy SPatch) (x : Hy (V 3)) hx (ξ : Hy (V 3))
  by_cases hξ : Ev (‖ξ‖ ≤ L)
  swap
  · apply JetAt.zero.congr
    filter_upwards [ev_not.mpr hξ, supp] with i hξ h
    filter_upwards [continuousAt_snd.norm.eventually (lt_mem_nhds (lt_of_not_ge hξ))] with z hz
    exact not_ne_iff.mp fun he => hz.not_ge (h _ _ he).2
  have hxL : Ev (‖x‖ ≤ L) := hx.mono fun h => h.trans (by linarith only [hL])
  have hid := AllJetAt.id (b := b) (x := (x, ξ))
    (.trans (.of_le (.of_forall (norm_nonneg _))
      ((hxL.and hξ).mono fun h => max_le h.1 h.2)) (.const _))
  have hl : AllJetAt b 1 (fun z : V 3 × V 3 => vecT 0 z.1) (x, ξ) := by
    apply AllJetAt.pi
    intro i
    cases i using Fin.cases with
    | zero => exact .zero
    | succ i => simpa only [vecT_succ] using hid.fst.apply i
  have hx' : Ev (‖vecT 0 x‖ ≤ 1/4) := hx.mono fun h => by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_
    intro i
    cases i using Fin.cases with
    | zero => rw [vecT_zero]; norm_num
    | succ i => rw [vecT_succ]; exact (norm_le_pi_norm x i).trans (h.trans (by norm_num))
  have h := (hl.prodMk hid.snd).comp_left (ha.direct ⟨s, t⟩ (vecT 0 x) hx' ξ)
  simp only [Patch.pt, space_vecT, vecT_zero, mul_zero, add_zero] at h
  refine (h _).mono ?_
  refine Budget.Bound.trans (.of_abs_le ?_) ((Budget.Bound.const ((1+L)^n)).mul_left .rfl)
  filter_upwards [hξ] with i hξ
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1+L)^n), abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (1+‖ξ‖)^n), ← mul_div_assoc,
    le_div_iff₀ (by positivity), mul_comm _ |A|]
  gcongr

variable [LocalGeoAPI] [BaseAPI] [TimeAPI] [StarFacts.Kernel]

theorem Packet.snap {δ : ℝ} (ha : Packet b A a)
    (hp : Ev (1 ≤ p)) (hδ : 0 < δ) (Q : ℝ) {μ : S3 → ℂ} (hμ : Tint k μ) (t : Hy ℝ) :
    Snap .space b A p 1 n k (sliceQuant (paint μ (expand p (clipLow δ Q p a))) t)
      (fun x => paint μ a (t, x)) := by
  with_unfolding_all
    change Snap .space b A p 1 n k
      (snapQuant .space p (fun x ξ => μ x • clipLow δ Q p a (t, x) ξ)) _
  refine (Snap.quant (hμ.apply ((ha.clip hp hδ Q).profile t)) (basic_range hp)).revise ?_
    (basic_range hp)
  simp only [one_div]
  refine (hμ.apply ((ha.clipError hp hδ Q).neg.profile t)).congr (.of_forall ?_)
  intro
  funext x ξ
  simp [paint, smul_sub]

end

/-! ## Narrow support, automatic full-weight bounds -/

def small (ε : ℝ) : ℝ := min ε (1/2)

def Tight [Period] (ε R : ℝ) (X : COp I J) : Prop :=
  ∀ j i, X.get j i ≠ 0 →
    R < slam i.1.2 ∧ |slam j.1.2 - slam i.1.2| ≤ small ε * slam i.1.2 ∧
    |tau j.1.1 - tau i.1.1| ≤ small ε * slam i.1.2

variable {ε R : ℝ}

section

variable [Period] {X : COp I J}

theorem lam_bound (i : CIdx) : lam i ≤ |tau i.1| + slam i.2 := by
  have := slam_pos i.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [lam_sq, add_sq, sq_abs]
  have : 0 ≤ 2 * |tau i.1| * slam i.2 := by positivity
  linarith

omit [Fintype I] [Fintype J] in
theorem Tight.near (h : Tight ε R X) {j i} (he : X.get j i ≠ 0) :
    Near 4 (lam j.1) (lam i.1) := by
  have ti := (abs_tau_le i.1.1).trans (tlam_le_lam i.1)
  have tj := (abs_tau_le j.1.1).trans (tlam_le_lam j.1)
  have si := slam_le_lam i.1
  have sj := slam_le_lam j.1
  have pos := slam_pos i.1.2
  obtain ⟨-, hs, ht⟩ := h j i he
  have e := mul_le_mul_of_nonneg_right (show small ε ≤ 1/2 from min_le_right ..) pos.le
  obtain ⟨_, _⟩ := abs_le.mp hs
  obtain ⟨_, _⟩ := abs_le.mp ((abs_abs_sub_abs_le_abs_sub ..).trans ht)
  constructor
  · apply (lam_bound _).trans; linarith
  · apply (lam_bound _).trans; linarith

variable [BaseAPI]

omit [Fintype J] in
theorem Tight.rowFin (h : Tight ε R X) : X.RowFin :=
  fun j => (finite_full_le _).subset fun i hi => (h.near (show X.get j i ≠ 0 from
    fun e => hi (show conj (X.get j i) = 0 by rw [e, map_zero]))).1

omit [Fintype I] in
theorem Tight.colFin (h : Tight ε R X) : X.ColFin :=
  fun _ => (finite_full_le _).subset (fun _ hj => (h.near hj).2)

end

section
variable [HPeriod] [KernelAPI] [TimeAPI] [SnapAPI]

theorem make_shot
    {X : Hy (COp I J)} {S : Hy (ℝ → SOp I J)} {a : Hy (SpatialSym I J)}
    (hl : Ev (LocalTime X S))
    (hr : ∀ t : Hy ℝ, Roll b A m k (S t) (fun q => a (t, q)))
    (ht : Ev (Tight ε R X)) :
    Shot b A m k ε R X a where
  localTime := hl.mono fun h => by rwa [h.read]
  roll t := congr (hr t) (hl.mono fun h => by rw [h.read]) (fun _ _ => .of_forall fun _ _ _ => rfl)
  narrow := ht.mono fun h j i e => by
    have le := mul_le_mul_of_nonneg_right (show small ε ≤ ε from min_le_left ..)
      (slam_pos i.1.2).le
    obtain ⟨hR, hs, ht⟩ := h j i e
    exact ⟨hR, hs.trans le, ht.trans le⟩
  shift hm := ⟨fun s => by
    obtain ⟨d, hd, -, hs⟩ := (opGauge_evValid _ _).uniform_const (fun _ => True) (fun t => (S t).run)
      A (fun t _ => omb (hr t) 0)
    have hX : OMB b (cspat (0 + m)) (cspat 0) X A := by
      refine (RMB.of_mbd ?_).trans hd
      filter_upwards [hs, hl] with i hs hl
      exact (hl.mbd_spat_iff ..).mpr fun t => hs t trivial
    simp only [zero_add, SobWt.zero] at hX
    have hy := hX.wmono_ev (.of_forall (cspat_le_full hm)) (.of_forall le_rfl)
    change OMB b (full (s + m)) (full s) X A
    refine (RMB.change (d := 1) hy ?_).trans (by simp; exact .rfl)
    intro j i he
    simp only [full_apply, one_mul, Wt.one_apply, div_one, ← Real.rpow_sub, lam_pos,
      add_sub_cancel_right]
    exact near_power (by norm_num : (1:ℝ) ≤ 4) ((ht.and he).mono fun h => h.1.near h.2)
      (.of_forall (lam_pos _)) s⟩

end

/-! ## Cone proxies

To prove Sewn for the conical sandwich, it suffices to have
an auxiliary (not necessarily spatial) sewn operator and principal
symbols of its completions, all agreeing exactly where needed.
-/

def On [Period] (j : CIdx) := both (tau j.1) (slam j.2)

def OnSym (ζ : V 4) := 1 < ‖ζ‖ ∧ both (ζ 0) (rad (space ζ))

theorem On.bound [Period] {j} (h : On j) : lam j ≤ 1001 * tlam j.1 := by
  apply (lam_bound _).trans
  linarith only [abs_tau_le j.1, h.1]

omit [Fintype I] [Fintype J] in
theorem proxy [Period] {L N : Type} {Z : COp J N} {W : COp L I} {C X : COp I J}
    (hZ : ∀ j i, Z.get j i ≠ 0 → On i.1)
    (hW : ∀ j i, W.get j i ≠ 0 → On j.1)
    (h : ∀ j i, On j.1 → On i.1 → C.get j i = X.get j i) :
    Z ⊚ C ⊚ W = Z ⊚ X ⊚ W := by
  rw [← sub_eq_zero, ← MatOp.mul_sub, ← MatOp.sub_mul]
  refine MatOp.ext fun j i => ?_
  by_contra ne
  obtain ⟨p, hp, hi⟩ := chain ne
  obtain ⟨r, hr, hw⟩ := chain hi
  exact hr (sub_eq_zero.mpr (h p r (hZ _ _ hp) (hW _ _ hw)))

section
variable [HPeriod]

structure Stack (b : Budget) (A : Hy ℝ) (m : ℝ) (k : ℕ)
    (C : Hy (Option Bool → COp I J)) (g : Hy (Bool → FSym I J)) : Prop where
  sew : Sewn b A m .T .T k (C none) (fun s => C (some s))
  pri (s : Bool) : Principal b A m (C (some s)) (g s)

variable {C : Hy (Option Bool → COp I J)} {g : Hy (Bool → FSym I J)}
variable {M : Option Bool → S3 → ℂ}

theorem Mask.stack [DecidableEq I] (h : Mask k M) :
    Stack (I := I) b 1 0 k (fun o => dye (M o)) (fun s q _ => M (some s) q.2 • 1) :=
  ⟨h.sewn, h.principal⟩

variable [SeamAPI]

theorem stack_of_smooth [RoughAPI] [SpectralAPI]
    {X : Hy (COp I J)} {σ : Hy (FSym I J)} (h : Principal b A m X σ)
    (hs : ∃ D : ℝ, Ev (∀ j i, X.get j i ≠ 0 → lam i.1 ≤ D * tlam i.1.1)) :
    Stack b A m k (fun _ => X) (fun _ => σ) :=
  ⟨Sewn.same (h.smooth.rough.of_full_source hs |>.target) h.smooth, fun _ => h⟩

variable [SymbolAPI]

theorem Stack.left {L : Type} [Fintype L] {D : Hy (Option Bool → COp J L)}
    {f : Hy (Bool → FSym J L)} (h : Stack b A m k C g) (d : Stack b 1 0 k D f) :
    Stack b A m k (fun o => D o ⊚ C o) (fun s q ζ => f s q ζ * g s q ζ) where
  sew := by simpa only [one_mul, zero_add] using d.sew.mul h.sew
  pri s := by simpa only [one_mul, zero_add] using (d.pri s).mul (h.pri s)

variable [RoughAPI] [SpectralAPI]

theorem Mask.seed {a : Hy (SpatialSym I J)} (hm : Mask k M)
    {X : Hy (Option Bool → COp I J)}
    (hx : ∀ o : Option Bool, Shot b A m k ε R (X o) (paint (M o) a))
    (hc : Stack b A m k C g)
    (he : Ev (∀ o j i, On j.1 → On i.1 → (C o).get j i = (X o).get j i))
    (hg : Ev (∀ s q ζ, OnSym ζ → g s q ζ = paint (M (some s)) a q (space ζ))) :
    Seed b A m k ε R (fun s => paint (M (some s)) a) := by
  refine ⟨X none, fun s => X (some s), ?_, fun s => hx _, ?_⟩
  · unfold paint
    simp only [← hm.glue]
    exact hx none
  intro L N _ _ Z W l r hl hr hZ hW hl' _
  have hop : Ev (∀ o, Z ⊚ C o ⊚ W = Z ⊚ X o ⊚ W) := by
    filter_upwards [hZ, hW, he] with i hZ hW he o
    exact proxy hZ hW (he o)
  constructor
  · have sl := Sewn.same (k := k) (hl.smooth.rough.of_full_source
      ⟨_, hZ.mono fun h _ _ e => On.bound (h _ _ e)⟩) hl.smooth
    have sr := Sewn.same (k := k) (hr.smooth.rough.of_full_target
      ⟨_, hW.mono fun h _ _ e => On.bound (h _ _ e)⟩) hr.smooth
    have h := sl.mul (hc.sew.mul sr)
    simp only [add_zero, zero_add, mul_one, one_mul] at h
    exact h.congr (hop.mono fun e => e none) (hop.mono fun e => funext fun s => e (some s))
  · intro s
    have h := hl.mul ((hc.pri s).mul hr)
    simp only [add_zero, zero_add, mul_one, one_mul] at h
    refine h.congr (hop.mono fun e => e (some s)) ?_
    filter_upwards [hl', hg] with i hl hg q ζ hζ
    by_cases z : l q ζ = 0
    · simp [z]
    rw [hg s q ζ ⟨hζ, hl q ζ hζ z⟩, Matrix.mul_assoc]

end

/-! ## Filling the low end -/

variable {a d : Hy (SpatialSym I J)} {M : Option Bool → S3 → ℂ}

section
variable [HPeriod] [SnapAPI]

private theorem fill_low
    (ha : SpatialSymbol b A m a)
    (e : Ev (∀ q ξ, 1 / 1000 ≤ rad ξ → d q ξ = a q ξ))
    {μ : S3 → ℂ} (hμ : Tint k μ)
    {X : Hy (COp I J)} (h : Shot b A m k ε R X (paint μ d)) :
    Shot b A m k ε R X (paint μ a) := by
  refine ⟨h.localTime, fun t => ⟨(h.roll t).supp, ?_⟩, h.narrow, h.shift⟩
  intro χ hχ p hp n
  obtain ⟨L, hL, supp⟩ := hχ.supp
  have H := (h.roll t).left hχ hp
  by_cases large : Ev (L ≤ p)
  · refine (H n).congr (.of_forall rfl) ?_
    filter_upwards [e, hp, large] with i e hp hp'
    funext x ξ
    dsimp only [ringSym, paint]
    by_cases z : χ (rad ξ) = 0
    · simp [z]
    rw [e]
    rw [rad_smul, abs_of_pos (by positivity)]
    calc
      _ ≤ L * L⁻¹ := by rw [mul_inv_cancel₀ (by positivity)]; norm_num
      _ ≤ _ := mul_le_mul hp' (supp _ z).1 (by positivity) (by positivity)
  have prof := hμ.apply ((packet_ring ha hp hχ).profile (n := n+32) t)
  refine (H (n+32)).revise ((Profile.sub (prof.congr ?_) (H (n+32)).profile).mono ?_)
    (basic_range hp)
  · apply Ev.of_forall
    intro
    funext x ξ
    exact smul_comm _ _ _
  · refine Budget.Bound.trans (.of_abs_le ?_) ((Budget.Bound.const L).mul_left .rfl)
    filter_upwards [hp, ev_not.mpr large] with i hp hp'
    rw [mul_one_div, ← mul_div_assoc, abs_div, abs_of_pos (by positivity : 0 < p),
      le_div_iff₀ (by positivity), abs_mul L, mul_comm |L|]
    exact mul_le_mul_of_nonneg_left ((le_of_not_ge hp').trans (le_abs_self _)) (abs_nonneg _)

theorem Mask.fill [SymbolAPI] (hm : Mask k M)
    (ha : SpatialSymbol b A m a) (e : Ev (∀ q ξ, 1 / 1000 ≤ rad ξ → d q ξ = a q ξ))
    (h : Seed b A m k ε R (fun s => paint (M (some s)) d)) :
    Seed b A m k ε R (fun s => paint (M (some s)) a) := by
  refine h.vary (e.mono fun he s q ξ hξ => by simp only [paint, he q ξ hξ]) ?_
    (fun s _ => fill_low ha e (hm.tint _))
  intro X
  unfold bulk paint
  simp only [← hm.glue]
  exact fill_low ha e (hm.tint none)

end

/-! ## Induction over cutoff width -/

variable {χ ψ : ℝ → ℝ}

def Over (l u : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ x, χ x ≠ 0 → x ∈ Icc l u

/-- Cutoff supported in a short annulus of specified relative width. -/
def Thin (s : ℝ) (χ : ℝ → ℝ) : Prop := ∃ l > 0, Over l (s*l) χ

theorem cut_induction {P : (ℝ → ℝ) → Prop} {s : ℝ} (hs : 1 < s)
    (thin : ∀ χ, RingCut χ → Thin s χ → P χ)
    (sum : ∀ χ ψ, RingCut χ → RingCut ψ → P χ → P ψ → P (χ + ψ))
    (h : RingCut χ) : P χ := by
  obtain ⟨L, hL, hχ⟩ := h.supp
  let d := ((s-1)*L⁻¹)/2
  have hd : 0 < d := by unfold d; positivity
  suffices step : ∀ (n : ℕ) (l : ℝ), L⁻¹ ≤ l → L ≤ l + n*d → ∀ f,
      RingCut f → Over l L f → P f by
    obtain ⟨n, hn⟩ := exists_nat_gt ((L-L⁻¹)/d)
    exact step n _ le_rfl (by linarith only [(div_lt_iff₀ hd).mp hn]) _ h hχ
  intro n
  induction n with
  | zero =>
    intro l hlo hhi f hf hover
    have hl : 0 < l := lt_of_lt_of_le (by positivity) hlo
    refine thin f hf ⟨l, hl, fun x e => ?_⟩
    have := hover x e
    refine ⟨this.1, this.2.trans ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
    exact hhi.trans (le_mul_of_one_le_left hl.le hs.le)
  | succ n ih =>
    intro l hlo hhi f hf hover
    have hl : 0 < l := lt_of_lt_of_le (by positivity) hlo
    have lt : l + d < s*l := by
      have : 2*d ≤ (s-1)*l := by
        unfold d
        rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
        gcongr
      linarith
    let g := rise (l+d) (s*l)
    have hg := rise_smooth (l+d) (s*l)
    have h₁ : Over l (s*l) (f*(1-g)) := by
      intro x e
      obtain ⟨e1, e2⟩ := mul_ne_zero_iff.mp e
      exact ⟨(hover x e1).1, le_of_not_ge fun hx => e2 (sub_eq_zero.mpr (rise_one lt hx).symm)⟩
    have h₂ : Over (l+d) L (f*g) := by
      intro x e
      obtain ⟨e1, e2⟩ := mul_ne_zero_iff.mp e
      exact ⟨le_of_not_ge (fun hx => e2 (rise_zero lt hx)), (hover x e1).2⟩
    have r₁ := mk_cut (hf.smooth.mul (contDiff_const.sub hg)) hl h₁
    have r₂ := mk_cut (hf.smooth.mul hg) (add_pos hl hd) h₂
    rw [show f = f * (1-g) + f*g by ring]
    refine sum _ _ r₁ r₂ (thin _ r₁ ⟨l, hl, h₁⟩) (ih _ (by linarith) ?_ _ r₂ h₂)
    push_cast at hhi
    linarith

theorem snap_left [HPeriod] [SnapAPI] {X : Hy (SOp I J)} {f : Hy (Page.space.Sym I J)}
    (hn : 5 ≤ n) (thin : ∀ ψ, RingCut ψ → Thin 2 ψ →
      Snap .space b A p 1 n k (ringOp ψ p ⊚ X) (ringSym ψ p f))
    (h : RingCut χ) :
    Snap .space b A p 1 n k (ringOp χ p ⊚ X) (ringSym χ p f) := by
  refine cut_induction (by norm_num) thin ?_ h
  intro c d _ _ hc hd
  refine (hc.add hd hn).congr (.of_forall ?_) (.of_forall ?_)
  · intro
    refine MatOp.ext fun j i => ?_
    simp only [ringOp, MatOp.add_get, MatOp.diag_mul_get, Pi.add_apply, Complex.ofReal_add, add_mul]
  · intro
    funext x ξ
    exact (add_smul _ _ _).symm

/-! ## Sparse geometric scale decomposition -/

def gap : ℝ := 10^10

def size (j : ℕ) := gap ^ j

def comb (χ : ℝ → ℝ) (x : ℝ) := ∑' j, χ (x / size j)

def stripe (χ : ℝ → ℝ) (a : SpatialSym I J) : SpatialSym I J :=
  fun q ξ => comb χ (rad ξ) • a q ξ

theorem gap_gt : 1 < gap := by norm_num [gap]
theorem gap_pos : 0 < gap := zero_lt_one.trans gap_gt
theorem size_one (j) : 1 ≤ size j := one_le_pow₀ gap_gt.le
theorem size_pos (j) : 0 < size j := zero_lt_one.trans_le (size_one j)

theorem size_succ (j) : size (j+1) = size j * gap := pow_succ ..

theorem size_sep {j i} (h : j < i) : size j * gap ≤ size i := by
  rw [← size_succ]
  exact pow_le_pow_right₀ gap_gt.le h

theorem size_top : Tendsto size atTop atTop := tendsto_pow_atTop_atTop_of_one_lt gap_gt

theorem tooth_summable (hχ : RingCut χ) (x : ℝ) : Summable (fun j => χ (x / size j)) := by
  obtain ⟨L, hL, supp⟩ := hχ.supp
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((tendsto_const_nhds.div_atTop (a := x) size_top).eventually
      (gt_mem_nhds (show 0 < L⁻¹ by positivity)))
  exact summable_of_ne_finset_zero (s := Finset.range n) fun j hj => not_ne_iff.mp fun e =>
    (hn j (by simpa using hj)).not_ge (supp _ e).1

theorem comb_add (hχ : RingCut χ) (hψ : RingCut ψ) (x : ℝ) :
    comb (χ + ψ) x = comb χ x + comb ψ x :=
  (tooth_summable hχ x).tsum_add (tooth_summable hψ x)

theorem full_comb : ∃ χ, RingCut χ ∧ ∀ x : ℝ, 1/1000 ≤ x → comb χ x = 1 := by
  let f := rise (1/2000) (1/1000)
  have sm : ContDiff ℝ ∞ f := rise_smooth _ _
  have a {x : ℝ} (h : x ≤ 1/2000) : f x = 0 := rise_zero (by norm_num) h
  have b {x : ℝ} (h : 1/1000 ≤ x) : f x = 1 := rise_one (by norm_num) h
  let χ := fun x => f x - f (x/gap)
  have hχ : RingCut χ := by
    refine mk_cut (sm.sub (sm.comp (contDiff_id.div_const _)))
      (by norm_num : (0:ℝ) < 1/2000) (u := gap) ?_
    intro x he
    change f x - f (x/gap) ≠ 0 at he
    constructor
    · exact le_of_not_ge fun h => he (by rw [a h, a ((div_le_iff₀ gap_pos).mpr
        (by linarith only [h, gap_gt])), sub_self])
    · exact le_of_not_ge fun h => he (by rw [b (by linarith only [h, gap_gt]),
        b ((le_div_iff₀ gap_pos).mpr (by linarith only [h, gap_gt])), sub_self])
  refine ⟨χ, hχ, fun x hx => ?_⟩
  refine tendsto_nhds_unique (tooth_summable hχ x).hasSum.tendsto_sum_nat ?_
  have p (n : ℕ) : ∑ j ∈ Finset.range n, χ (x / size j) = 1 - f (x / size n) := by
    induction n with
    | zero => simp [size, b hx]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, size_succ]
      dsimp [χ]
      rw [div_div]
      ring
  simp only [p]
  have h := sm.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop (a := x) size_top)
  simpa [a, Function.comp_def] using (tendsto_const_nhds (x := 1)).sub h

theorem sparse [HPeriod] [TimeAPI] [SnapAPI] [SymbolAPI] [RoughAPI] [SeamAPI]
    (hm : Mask k M) (ha : SpatialSymbol b A m a) {s : ℝ} (hs : 1 < s)
    (thin : ∀ χ, RingCut χ → Thin s χ →
      Seed b A m k ε R (fun o => paint (M (some o)) (stripe χ a))) :
    Seed b A m k ε R (fun o => paint (M (some o)) a) := by
  obtain ⟨χ, hχ, he⟩ := full_comb
  refine hm.fill ha ?_ (cut_induction hs thin ?_ hχ)
  · exact .of_forall fun q ξ hξ => by rw [stripe, he _ hξ, one_smul]
  · intro l r hl hr h₁ h₂
    refine (h₁.add h₂).congr fun _ _ => .of_forall fun o q ξ _ => ?_
    simp [paint, stripe, comb_add hl hr, add_smul, smul_add]

/-! ## Parameters and geometry for a single sparse decomposition -/

theorem small_le (ε) : small ε ≤ 1/2 := min_le_right _ _

def width (ε : ℝ) := 1 + small ε / 4

theorem small_pos (h : 0 < ε) : 0 < small ε := lt_min h (by norm_num)

theorem width_gt (h : 0 < ε) : 1 < width ε := by
  unfold width; linarith only [small_pos h]

structure Grid (ε : ℝ) where
  χ : ℝ → ℝ
  η : ℝ → ℝ
  θ : ℝ → ℂ
  L : ℝ
  hε : 0 < ε
  L_pos : 0 < L
  input : RingCut χ
  output : RingCut η
  time : TCut θ
  support : Over L ((1 + small ε) * L) η
  plateau (x) : χ x ≠ 0 → η x = 1
  visor (x) : |x| ∈ Icc (L/1000) (2000*L) → θ x = 1
  excludes (x) : θ x ≠ 0 → L/2000 ≤ |x|

theorem visor_exists {L : ℝ} (h : 0 < L) :
    ∃ θ, TCut θ ∧ (∀ x, |x| ∈ Icc (L/1000) (2000*L) → θ x = 1) ∧
      ∀ x, θ x ≠ 0 → L/2000 ≤ |x| := by
  obtain ⟨f, hf, ho, hs⟩ := plateau_between (show 0 < L/2000 by positivity)
    (show L/2000 < L/1000 by linarith)
    (show 2000*L < 3000*L by linarith)
  have z (x : ℝ) (h : x ≤ 0) : f x = 0 := not_ne_iff.mp fun e =>
    (by linarith [ (hs _ e).1 ])
  have eq (x : ℝ) : f x + f (-x) = f |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h, z _ (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, z _ h, zero_add]
  refine ⟨fun x => (f |x| : ℂ), ⟨?_, ?_⟩, fun x hx => by simp [ho _ hx], ?_⟩
  · simp only [← eq]
    exact Complex.ofRealCLM.contDiff.comp (hf.smooth.add (hf.smooth.comp contDiff_id.neg))
  · refine ⟨3000*L+8, by linarith, fun x hx => ?_⟩
    exact (hs _ (by exact_mod_cast hx)).2.trans_lt (by linarith)
  · exact fun x hx => (hs _ (by simpa using hx)).1

theorem grid_exists (hε : 0 < ε) (h : RingCut χ) (hthin : Thin (width ε) χ) :
    ∃ G : Grid ε, G.χ = χ := by
  obtain ⟨l, hl, hs⟩ := hthin
  obtain ⟨L, Lo, Hi⟩ := exists_between (show width ε * l / (1 + small ε) < l by
    have := small_pos hε
    rw [div_lt_iff₀ (by positivity), mul_comm l]
    unfold width
    gcongr; linarith)
  have := small_pos hε
  have := width_gt hε
  have Lpos : 0 < L := lt_trans (by positivity) Lo
  rw [div_lt_iff₀ (by positivity), mul_comm L] at Lo
  obtain ⟨η, he, ho, hη⟩ := plateau_between Lpos Hi Lo
  obtain ⟨θ, ht, hv, hx⟩ := visor_exists Lpos
  exact ⟨⟨χ, η, θ, L, hε, Lpos, h, he, ht, hη, fun x e => ho x (hs _ e), hv, hx⟩, rfl⟩

namespace Grid

variable (G : Grid ε)

include G in
theorem epos : 0 < small ε := small_pos G.hε

def Q (R : ℝ) := R / G.L

def δ := small ε * G.L / 2000

theorem δpos : 0 < G.δ := div_pos (mul_pos G.epos G.L_pos) (by norm_num)

def tick (j : ℕ) := G.L * size j

theorem tick_pos (j) : 0 < G.tick j := mul_pos G.L_pos (size_pos j)

/-- Spatial support condition at index j. -/
def Hit (j : ℕ) (x : ℝ) : Prop :=
  x ∈ Icc (G.tick j) ((1 + small ε) * G.tick j)

/-- The index j is enough to compute at frequency x. -/
def Pins (j : ℕ) (x : ℝ) : Prop := ∀ i, G.Hit i x → i = j

def Allowed (χ : ℝ → ℝ) := χ = G.χ ∨ χ = G.η

theorem in_ok : G.Allowed G.χ := Or.inl rfl
theorem out_ok : G.Allowed G.η := Or.inr rfl

theorem tick_eq {i j} (hi : G.tick i ≤ 10^8 * G.tick j) (hj : G.tick j ≤ 10^8 * G.tick i) :
    i = j := by
  have aux {i j} (h : j < i) : 10^8 * G.tick j < G.tick i := by
    rw [tick, tick, mul_comm _ (_ * _), mul_assoc]
    exact mul_lt_mul_of_pos_left
      ((mul_lt_mul_of_pos_left (by norm_num [gap]) (size_pos _)).trans_le (size_sep h)) G.L_pos
  exact le_antisymm (le_of_not_gt fun h => hi.not_gt (aux h))
    (le_of_not_gt fun h => hj.not_gt (aux h))

variable {G} {i j : ℕ} {x y : ℝ}

theorem Hit.lo (h : G.Hit j x) : G.tick j ≤ x := h.1

theorem Hit.hi (h : G.Hit j x) : x ≤ 2 * G.tick j :=
  h.2.trans (mul_le_mul_of_nonneg_right (by linarith only [small_le ε]) (G.tick_pos j).le)

theorem Hit.pins (h : G.Hit j x) : G.Pins j x := by
  intro i hi
  exact G.tick_eq (by linarith only [G.tick_pos j, h.hi, hi.lo])
    (by linarith only [G.tick_pos i, hi.hi, h.lo])

theorem Allowed.cut (hχ : G.Allowed χ) : RingCut χ := by
  rcases hχ with rfl | rfl
  · exact G.input
  · exact G.output

theorem Allowed.hit (hχ : G.Allowed χ) (h : χ (x / size j) ≠ 0) : G.Hit j x := by
  have hy : G.η (x / size j) ≠ 0 := by
    rcases hχ with rfl | rfl
    · rw [G.plateau _ h]; exact one_ne_zero
    · assumption
  obtain ⟨lo, hi⟩ := G.support _ hy
  rw [le_div_iff₀ (size_pos _)] at lo
  rw [div_le_iff₀ (size_pos _), mul_assoc] at hi
  exact ⟨lo, hi⟩

theorem Pins.zero (h : G.Pins j x) (hχ : G.Allowed χ) (ne : i ≠ j) :
    χ (x / size i) = 0 :=
  not_ne_iff.mp (fun he => ne (h i (hχ.hit he)))

theorem Pins.read (h : G.Pins j x) :
    comb G.χ x = G.χ (x / size j) :=
  tsum_eq_single j (fun _ => h.zero G.in_ok)

variable (G)

theorem cross (r : ℝ) : ∃ j, r ≤ 2 * G.tick j :=
  (((size_top.const_mul_atTop G.L_pos).const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (eventually_ge_atTop r)).exists

def slot (r : ℝ) := Nat.find (G.cross r)

theorem slot_spec (r) : r ≤ 2 * G.tick (G.slot r) := Nat.find_spec (G.cross r)

theorem slot_pins {r x} (lo : r ≤ x) (hi : x ≤ 2*r) : G.Pins (G.slot r) x := by
  intro i h
  refine le_antisymm (le_of_not_gt fun gt => ?_) (Nat.find_min' (G.cross r) (lo.trans h.hi))
  have sep := mul_le_mul_of_nonneg_left (size_sep gt) G.L_pos.le
  rw [← mul_assoc] at sep
  change G.tick (G.slot r) * 10^10 ≤ G.tick i at sep
  linarith only [sep, h.lo, hi, G.slot_spec r, G.tick_pos (G.slot r)]

theorem pin (x) : G.Pins (G.slot x) x := by
  intro i h
  exact G.slot_pins le_rfl (by linarith only [h.lo, G.tick_pos i]) i h

theorem slot_near {l : ℝ} (hl : 0 < l) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ r : ℝ, 1 ≤ r → Near D (size (G.slot (l*r))) r := by
  let a := 2 * G.L
  have ha := mul_pos (by norm_num : (0:ℝ) < 2) G.L_pos
  refine ⟨max (max 1 (a / l)) (l / a * gap), le_max_of_le_left (le_max_left ..), fun r hr => ?_⟩
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_right ..)) (size_pos _).le)
    rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_comm r, show a = 2 * G.L from rfl, mul_assoc]
    exact G.slot_spec _
  · cases e : G.slot (l*r) with
    | zero =>
      rw [size, pow_zero]
      exact one_le_mul_of_one_le_of_one_le (le_max_of_le_left (le_max_left ..)) hr
    | succ j =>
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      have bound : 2 * G.tick j ≤ l*r := le_of_not_ge (Nat.find_min (G.cross (l*r))
        (show j < G.slot (l*r) by omega))
      rw [size_succ, mul_right_comm _ gap r]
      refine mul_le_mul_of_nonneg_right ?_ gap_pos.le
      rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm, mul_assoc]
      exact bound

variable {G} {t u : ℝ}

theorem Hit.near (h : G.Hit j x) (g : G.Hit j y) : Near 2 x y :=
  ⟨by linarith only [h.lo, g.hi], by linarith only [g.lo, h.hi]⟩

theorem Hit.tight (h : G.Hit j x) (g : G.Hit j y) (hq : G.Q R < size j)
    (ht : |u - t| ≤ G.δ * size j) :
    R < x ∧ |y - x| ≤ small ε * x ∧ |u - t| ≤ small ε * x := by
  have e := mul_le_mul_of_nonneg_left h.lo G.epos.le
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩, ht.trans (le_trans ?_ e)⟩
  · exact lt_of_lt_of_le (by simpa [tick, mul_comm] using
      (div_lt_iff₀ G.L_pos).mp hq) h.lo
  · linarith only [g.lo, h.2, e]
  · linarith only [h.lo, g.2, e]
  · rw [δ, div_mul_eq_mul_div, mul_assoc]
    exact div_le_self (mul_nonneg G.epos.le (G.tick_pos j).le) (by norm_num)

theorem Hit.pins_cone (h : G.Hit j x) (hx : both t x) (hy : both u y)
    (ht : |u - t| ≤ G.δ * size j) : G.Pins j y := by
  have he : G.δ * size j ≤ 1/2000 * G.tick j := by
    rw [δ, div_mul_eq_mul_div, mul_assoc, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (G.tick_pos j).le (by linarith only [small_le ε])) (by norm_num)
  obtain ⟨lo, hi⟩ := abs_le.mp ((abs_abs_sub_abs_le_abs_sub u t).trans (ht.trans he))
  intro i g
  apply G.tick_eq
  · linarith only [g.lo, hy.1, hi, hx.2, h.hi, G.tick_pos j]
  · linarith only [g.hi, hy.2, lo, hx.1, h.lo, G.tick_pos i]

theorem Allowed.open_gate (hχ : G.Allowed χ) (hx : both t x) (j) :
    gate χ G.θ (size j) t x = χ (x / size j) := by
  by_cases z : χ (x / size j) = 0
  · simp [gate, z]
  rw [gate, G.visor, one_mul]
  have h := hχ.hit z
  rw [abs_div, abs_of_pos (size_pos _)]
  constructor
  · rw [le_div_iff₀ (size_pos _), div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right h.lo (by norm_num)).trans hx.1
  · rw [div_le_iff₀ (size_pos _), mul_assoc]
    change |t| ≤ 2000 * G.tick j
    linarith only [h.hi, hx.2]

theorem Allowed.hit_gate (hχ : G.Allowed χ) (ne : gate χ G.θ (size j) t x ≠ 0) : G.Hit j x :=
  hχ.hit (by intro e; apply ne; simp [gate, e])

theorem Allowed.cone_gate (hχ : G.Allowed χ) (ne : gate χ G.θ (size j) t x ≠ 0) :
    x ≤ 4000 * |t| := by
  have e := G.excludes _ (left_ne_zero_of_mul ne)
  rw [abs_div, abs_of_pos (size_pos _), le_div_iff₀ (size_pos _),
    div_mul_eq_mul_div] at e
  change G.tick j / 2000 ≤ _ at e
  linarith only [(hχ.hit_gate ne).hi, e]

end Grid

end

variable {I J : Type} [Fintype I] [Fintype J] {ε : ℝ}

namespace Grid

/-! ## The construction -/

variable (G : Grid ε)

section
variable [Period] (R : ℝ) (a : SpatialSym I J) (μ : S3 → ℂ)

/-- Symbol localized to one scale and low-passed in time. -/
def raw (j : ℕ) : SpatialSym I J :=
  expand (size j) (clipLow G.δ (G.Q R) (size j) (ringA G.η (size j) a))

def inner (j : ℕ) : ℝ → SOp I J := sliceQuant (paint μ (G.raw R a j))

def single (j : ℕ) (t : ℝ) : SOp I J :=
  ringOp G.η (size j) ⊚ G.inner R a μ j t ⊚ ringOp G.χ (size j)

/-- Spatial operator: "sum" of singles. We select the only scale
which may contribute for the given input. -/
def total (t : ℝ) : SOp I J :=
  ⟨fun q r => (G.single R a μ (G.slot (slam r.1)) t).get q r⟩

/-- As a spacetime matrix. -/
def finalOp : COp I J := instantOp (G.total R a μ)

theorem total_slot (t q r) : (G.total R a μ t).get q r =
    (G.single R a μ (G.slot (slam r.1)) t).get q r := rfl

theorem single_get (j t q r) :
    (G.single R a μ j t).get q r = G.η (slam q.1 / size j) *
      ((G.inner R a μ j t).get q r * G.χ (slam r.1 / size j)) := by
  simp only [single, ringOp, MatOp.diag_mul_get, MatOp.mul_diag_get]

theorem single_supp {j t q r} (h : (G.single R a μ j t).get q r ≠ 0) :
    G.Hit j (slam q.1) ∧ G.Hit j (slam r.1) := by
  rw [single_get, mul_ne_zero_iff, mul_ne_zero_iff] at h
  exact ⟨G.out_ok.hit (by simpa using h.1), G.in_ok.hit (by simpa using h.2.2)⟩

theorem total_left (t q r) {j} (h : G.Pins j (slam q.1)) :
    (G.total R a μ t).get q r = (G.single R a μ j t).get q r := by
  rw [total_slot]
  by_cases e : G.slot (slam r.1) = j
  · rw [e]
  exact (not_ne_iff.mp (fun he => e (h _ (G.single_supp R a μ he).1))).trans
    (not_ne_iff.mp (fun he => e (G.pin _ _ (G.single_supp R a μ he).2).symm)).symm

theorem total_band (t) : Band 2 (G.total R a μ t) := by
  intro q r h
  obtain ⟨h1, h2⟩ := G.single_supp R a μ h
  exact h1.near h2

theorem final_get (q r) :
    (G.finalOp R a μ).get q r =
      let j := G.slot (slam r.1.2)
      G.η (slam q.1.2 / size j) *
        ((instantOp (G.inner R a μ j)).get q r * G.χ (slam r.1.2 / size j)) := by
  rw [finalOp, instantOp_get]
  simp only [total_slot, single_get, instantOp_get]
  generalize (G.χ _ : ℂ) = c
  generalize (G.η _ : ℂ) = d
  have h (f : Arr ℝ) : tcoeff (fun t => d * (f t * c)) = (d*c) • tcoeff f := by
    rw [← map_smul]
    exact congrArg tcoeff (funext fun _ => by rw [Pi.smul_apply, smul_eq_mul]; ac_rfl)
  rw [h, Pi.smul_apply, smul_eq_mul]
  ac_rfl

theorem live {j q r} (h : (instantOp (G.inner R a μ j)).get q r ≠ 0) :
    G.Q R < size j := by
  by_contra e
  have zero t : G.inner R a μ j t = 0 := by
    rw [inner, raw, clipLow, ite_eq_right e, sliceQuant]
    unfold paint expand
    simp only [Pi.zero_apply, smul_zero]
    exact map_zero sleftRaw
  apply h
  rw [instantOp_get]
  simp_rw [zero]
  change _ * tcoeff 0 _ = 0
  simp

theorem tight (h : ∀ j, Slim (G.δ * size j) (G.inner R a μ j)) :
    Tight ε R (G.finalOp R a μ) := by
  intro q r e
  rw [final_get] at e
  simp only [ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or] at e
  exact (G.in_ok.hit e.2.2).tight (G.out_ok.hit e.1) (G.live R a μ e.2.1)
    ((h _).band q r e.2.1)

theorem localTime [BaseAPI] (h : ∀ j, Slim (G.δ * size j) (G.inner R a μ j)) :
    LocalTime (G.finalOp R a μ) (G.total R a μ) where
  periodic t := MatOp.ext fun q r => by
    rw [total_slot, total_slot, single_get, single_get, (h _).per t]
  cont q r := by
    simp only [total_slot, single_get]
    exact continuous_const.mul (((h _).cont q r).mul continuous_const)
  eq := rfl
  rowFin := (G.tight R a μ h).rowFin
  colFin := (G.tight R a μ h).colFin

end

/-! ## Slice estimate -/

variable {b : Budget} {A p : Hy ℝ} {m : ℝ} {k n : ℕ} {R : ℝ}
variable {a : Hy (SpatialSym I J)} {μ : S3 → ℂ} {χ ψ : ℝ → ℝ}

theorem ev_one (j : Hy ℕ) : Ev (1 ≤ size j) := .of_forall (size_one _)

section
variable [HPeriod] [BaseAPI] [TimeAPI] [LocalGeoAPI]

theorem slim (ha : SpatialSymbol b A m a) (μ : S3 → ℂ) (R) :
    Ev (∀ j, Slim (G.δ * size j) (G.inner R a μ j)) := by
  refine ev_forall.mpr fun j => ?_
  have h := packet_ring ha (ev_one j) G.output
  filter_upwards [h.continuous, h.per] with i cont per
  exact slim_clip G.δpos (size_pos _) cont per μ _

variable [SnapAPI] [StarFacts.Kernel] [RollOps]

theorem snap_single (ha : SpatialSymbol b A m a) (hμ : Tint k μ)
    (R) (t : Hy ℝ) (j : Hy ℕ) :
    Snap .space b (A * size j ^ m) (size j) 1 n k (G.single R a μ j t)
      (fun x => paint μ (ringA G.χ (size j) a) (t, x)) := by
  classical
  have hp := ev_one j
  have s := basic_range (b := b) hp
  have h := (G.output.snap hp _).mul
    (((packet_ring ha hp G.output).snap hp G.δpos (G.Q R) hμ t).mul
      (G.input.snap hp _) s) (n := n) s
  simp only [mul_one, one_mul] at h
  refine h.congr (.of_forall rfl) (.of_forall ?_)
  intro
  funext x ξ
  simp only [paint, ringA, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  by_cases z : G.χ (rad ξ) = 0
  · simp [z]
  rw [G.plateau _ z]
  simp only [one_smul]
  exact smul_comm _ _ _

/-- For a thin annular test, only one stripe can contribute. -/
theorem snap_test (ha : SpatialSymbol b A m a) (hμ : Tint k μ)
    (R) (t : Hy ℝ) (hp : Ev (1 ≤ p)) (hψ : RingCut ψ) (ht : Thin 2 ψ) :
    Snap .space b (A * p ^ m) p 1 n k (ringOp ψ p ⊚ G.total R a μ t)
      (ringSym ψ p (fun x => paint μ (stripe G.χ a) (t, x))) := by
  classical
  obtain ⟨l, hl, hs⟩ := ht
  let j : Hy ℕ := G.slot (l*p)
  have pins : Ev (∀ x, ψ (x/p) ≠ 0 → G.Pins j x) := hp.mono fun hp x h => by
    have : 0 < p := by positivity
    exact G.slot_pins ((le_div_iff₀ this).mp (hs _ h).1)
      (by simpa only [mul_assoc] using (div_le_iff₀ this).mp (hs _ h).2)
  obtain ⟨D, hD, near⟩ := G.slot_near hl
  have hn : Ev (Near D (size j) p) := hp.mono fun hp => near _ hp
  have bound (s : ℝ) : size j ^ s ≲[b] p ^ s :=
    near_power hD hn (hp.mono fun h => by positivity) _
  have comp : size j ≐[b] p := by
    constructor
    · simpa only [Real.rpow_one] using bound 1
    · simpa only [Real.rpow_one] using near_power (b := b) hD (hn.mono fun h => h.symm)
        (.of_forall (size_pos _)) 1
  have h := (hψ.snap hp _).mul
    ((G.snap_single ha hμ R t j).rescale (ev_one j) hp comp (by omega))
    (basic_range hp) (n := n)
  simp only [one_mul] at h
  refine (h.mono (.mul .rfl (bound m))).congr ?_ ?_
  · filter_upwards [pins] with i pins
    refine MatOp.ext fun q r => ?_
    simp only [ringOp, MatOp.diag_mul_get]
    by_cases z : ψ (slam q.1 / p) = 0
    · simp [z]
    rw [G.total_left _ _ _ _ _ _ (pins _ z)]
  · filter_upwards [pins, hp] with i pins hp
    have pos := size_pos j
    have pos' : 0 < p := by positivity
    funext x ξ
    simp only [ringSym, paint, ringA, stripe, Matrix.smul_mul, Matrix.one_mul]
    by_cases z : ψ (rad ξ) = 0
    · rw [z, zero_smul, zero_smul]
    rw [(pins (rad (p • ξ)) (by
      rwa [rad_smul, abs_of_pos pos', mul_div_cancel_left₀ _ pos'.ne'])).read]
    rw [rad_smul, abs_of_pos (by positivity), rad_smul, abs_of_pos pos', div_mul_eq_mul_div,
      smul_smul, mul_div_cancel₀ _ pos.ne']

theorem roll (ha : SpatialSymbol b A m a) (hμ : Tint k μ)
    (R) (t : Hy ℝ) :
    Roll b A m k (G.total R a μ t) (fun x => paint μ (stripe G.χ a) (t, x)) where
  supp := ⟨2, .of_forall (G.total_band R a μ t)⟩
  left hψ _ hp n :=
    (snap_left (n := n+5) (by omega) (fun _ => G.snap_test ha hμ R t hp) hψ).lower hp (by omega)

theorem shot [KernelAPI] (ha : SpatialSymbol b A m a) (hμ : Tint k μ)
    (R) : Shot b A m k ε R (G.finalOp R a μ) (paint μ (stripe G.χ a)) :=
  make_shot
    ((G.slim ha μ R).mono fun h => G.localTime R a μ h)
    (G.roll ha hμ R)
    ((G.slim ha μ R).mono fun h => G.tight R a μ h)

end

/-! ## Sparse gated sums -/

/-- Gate factor at the selected scale. -/
def door (β : ℝ → ℝ) (t x : ℝ) := gate β G.θ (size (G.slot x)) t x

def doorCoeff [Period] (β : ℝ → ℝ) (r : CIdx) :=
  G.door β (-tau r.1) (slam r.2)

def doorSym (β : ℝ → ℝ) (σ : FSym I J) : FSym I J :=
  fun q ζ => G.door β (ζ 0) (rad (space ζ)) • σ q ζ

/-- Spacetime operator with the gate on the input side. -/
def prism [Period] (β : ℝ → ℝ) (T : ℕ → COp I J) : COp I J :=
  ⟨fun q r => (T (G.slot (slam r.1.2))).get q r * G.doorCoeff β r.1⟩

section
variable {G}

omit [Fintype I] [Fintype J] in
theorem tsum_prism [Period] (hχ : G.Allowed χ) (T : ℕ → COp I J) :
    (∑' j, T j ⊚ gateOp χ G.θ (size j)) = G.prism χ T := by
  refine HasSum.tsum_eq (MatOp.hasSum_iff.mpr fun q r => ?_)
  simp only [gateOp, MatOp.mul_diag_get]
  exact hasSum_single (G.slot (slam r.1.2)) fun j ne => by
    rw [gate, (G.pin _).zero hχ ne]
    simp

omit [Fintype I] [Fintype J] in
theorem clears (hχ : G.Allowed χ) (σ : FSym I J) :
    Dyad.Clears (fun j q ζ => gateSym χ G.θ (size j) ζ • σ q ζ) := by
  have cont : Continuous (fun ζ : V 4 => rad (space ζ)) :=
    continuous_rad.comp (continuous_pi fun _ => continuous_apply _)
  intro ξ _
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((size_top.const_mul_atTop G.L_pos).eventually
    (eventually_ge_atTop (rad (space ξ) + 1)))
  refine ⟨n, (cont.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).mono ?_⟩
  intro ζ hz j hj q
  exact smul_eq_zero_of_left (not_ne_iff.mp fun e =>
    hz.not_ge ((hn j hj).trans (hχ.hit_gate e).lo)) _

variable [HPeriod] [RoughAPI] [SeamAPI] [BealsAPI] [LocalGeoAPI] [SymbolAPI] [SpectralAPI]

theorem prism_stack (hχ : G.Allowed χ)
    {T : Hy (ℕ → COp I J)} {σ : Hy (FSym I J)}
    (h : ∀ (j : Hy ℕ) (r : ℝ), Principal b (A * size j ^ (m-r)) r
      (T j ⊚ gateOp χ G.θ (size j)) (fun q ζ => gateSym χ G.θ (size j) ζ • σ q ζ)) :
    Stack b A m k (fun _ => G.prism χ T) (fun _ => G.doorSym χ σ) := by
  apply stack_of_smooth
  · have ht := Principal.dyad (A := A) (m := m)
      (S := fun j => T j ⊚ gateOp χ G.θ (size j)) gap_gt h (.of_forall (clears hχ σ))
    refine ht.congr (.of_forall (tsum_prism hχ T)) (.of_forall fun q ζ _ => ?_)
    exact tsum_eq_single (G.slot (rad (space ζ))) fun j ne => by
      rw [gateSym, gate, (G.pin _).zero hχ ne]
      simp
  · refine ⟨4001, .of_forall fun q r e => ?_⟩
    have hx := hχ.cone_gate (right_ne_zero_of_mul e)
    rw [abs_neg] at hx
    apply (lam_bound _).trans
    linarith only [hx, abs_tau_le r.1.1]

end

/-! ## The proxy -/

def shield [Period] (R : ℝ) (a : SpatialSym I J) (μ : S3 → ℂ) : COp I J :=
  G.prism G.η (fun _ => 1) ⊚ dye μ ⊚ G.prism G.χ (fun j => fiberQuant (G.raw R a j))

def extend (a : SpatialSym I J) : FSym I J :=
  fun q ζ => a q (space ζ)

def shieldSym [DecidableEq J] (a : SpatialSym I J) (μ : S3 → ℂ) : FSym I J :=
  fun q ζ =>
    (G.doorSym G.η (I := J) (fun _ _ => 1) q ζ) *
    (((μ q.2 • 1) : Matrix J J ℂ) * G.doorSym G.χ (extend a) q ζ)

section
variable [Period]

omit [Fintype I] in
theorem prism_one (χ : ℝ → ℝ) :
    G.prism (I := I) χ (fun _ => 1) = MatOp.diag (fun q => G.doorCoeff χ q.1) := by
  rw [← MatOp.one_mul (MatOp.diag _)]
  exact MatOp.ext fun q r => by rw [MatOp.mul_diag_get]; rfl

omit [Fintype I] [Fintype J] in
theorem mul_prism_get (χ : ℝ → ℝ) (L : COp J J) (T : ℕ → COp I J) (q r) :
    (L ⊚ G.prism χ T).get q r =
      (L ⊚ T (G.slot (slam r.1.2))).get q r * G.doorCoeff χ r.1 := by
  have hc : (G.prism χ T).col r =
      G.doorCoeff χ r.1 • (T (G.slot (slam r.1.2))).col r := funext fun _ => mul_comm ..
  rw [MatOp.mul_get, hc, map_smul, Pi.smul_apply, MatOp.mul_get]
  exact mul_comm ..

variable {G}

theorem coeff_on (hχ : G.Allowed χ) {r} (h : On r) {j}
    (hp : G.Pins j (slam r.2)) :
    G.doorCoeff χ r = χ (slam r.2 / size j) := by
  unfold doorCoeff door
  rw [hχ.open_gate (by simpa [On,both] using h)]
  by_cases e : j = G.slot (slam r.2)
  · rw [e]
  rw [hp.zero hχ (Ne.symm e), (G.pin _).zero hχ e]

variable (G)
variable [BaseAPI] [TimeAPI] [KernelAPI] [LocalGeoAPI] [PaneAPI]

theorem same_operator {R : ℝ} {f : SpatialSym I J}
    (hf : ∀ j, FiberSymbol (G.raw R f j)) (hμ : Continuous μ)
    (hs : ∀ j, Slim (G.δ * size j) (G.inner R f μ j))
    {q r} (hq : On q.1) (hr : On r.1) :
    (G.shield R f μ).get q r = (G.finalOp R f μ).get q r := by
  have left j : dye μ ⊚ fiberQuant (G.raw R f j) = instantOp (G.inner R f μ j) :=
    (hf j).left (fun _ => rfl) (hμ.comp continuous_snd)
  rw [shield, prism_one, MatOp.diag_mul_get, G.mul_prism_get, left, final_get,
    coeff_on G.in_ok hr (G.pin _)]
  apply mul_eq_mul_right_iff.mpr
  refine or_iff_not_imp_right.mpr fun ne => ?_
  obtain ⟨e, eχ⟩ := mul_ne_zero_iff.mp ne
  exact coeff_on G.out_ok hq
    ((G.in_ok.hit (by simpa using eχ)).pins_cone hr hq ((hs _).band q r e))

end

omit [Fintype I] in
theorem same_symbol [DecidableEq J] (f : SpatialSym I J) (μ : S3 → ℂ) (q : ESU)
    {ζ} (h : OnSym ζ) :
    G.shieldSym f μ q ζ = paint μ (stripe G.χ f) q (space ζ) := by
  simp only [shieldSym, doorSym, extend, door, G.in_ok.open_gate h.2, G.out_ok.open_gate h.2,
    Matrix.smul_mul, Matrix.one_mul, paint, stripe, (G.pin _).read, Complex.coe_smul]
  by_cases z : G.χ (rad (space ζ) / size (G.slot (rad (space ζ)))) = 0
  · simp [z]
  rw [G.plateau _ z, one_smul]

omit [Fintype I] [Fintype J] in
theorem ring_expand (f : SpatialSym I J) (j : ℕ) (q : ESU) (ζ : V 4) :
    gateSym G.χ G.θ (size j) ζ •
      expand (size j) (ringA G.η (size j) f) q (space ζ) =
    gateSym G.χ G.θ (size j) ζ • f q (space ζ) := by
  by_cases z : G.χ (rad (space ζ) / size j) = 0
  · simp [gateSym, gate, z]
  rw [expand, ringA, rad_smul, abs_of_pos (inv_pos.mpr (size_pos _)), ← div_eq_inv_mul,
    G.plateau _ z, one_smul, smul_inv_smul₀ (size_pos _).ne']

variable [HPeriod] [BaseAPI] [TimeAPI] [LocalGeoAPI] [StarFacts.Kernel]

theorem raw_ok (ha : SpatialSymbol b A m a) (R) :
    Ev (∀ j, FiberSymbol (G.raw R a j)) := by
  refine ev_forall.mpr fun j => ?_
  have hp := ev_one j
  exact ((packet_ring ha hp G.output).clip hp G.δpos (G.Q R)).fiber (.of_forall (size_pos _))

variable [KernelAPI] [PaneAPI] [RoughAPI] [SeamAPI]
variable [BealsAPI] [SymbolAPI] [SpectralAPI]

theorem stack_raw (ha : SpatialSymbol b A m a) (R) :
    Stack b A m k
      (fun _ => G.prism G.χ (fun j => fiberQuant (G.raw R a j)))
      (fun _ => G.doorSym G.χ (extend a)) := by
  refine prism_stack G.in_ok (fun j r => ?_)
  have hp := ev_one j
  have packet := packet_ring ha hp G.output
  have h := (packet.clip hp G.δpos (G.Q R)).gate hp
    (packet.clipError hp G.δpos _) G.input G.time r
  simp only [sub_eq_add_neg, Real.rpow_add, size_pos]
  simpa only [mul_assoc, G.ring_expand] using! h

variable {M : Option Bool → S3 → ℂ}

theorem stack_shield [DecidableEq J] (ha : SpatialSymbol b A m a) (hm : Mask k M) (R) :
    Stack b A m k
      (fun o => G.shield R a (M o))
      (fun s => G.shieldSym a (M (some s))) := by
  have h : Stack (I := J) (J := J) b 1 0 k
      (fun _ => G.prism G.η (fun _ => 1))
      (fun _ => G.doorSym G.η (fun _ _ => 1)) := by
    refine prism_stack G.out_ok (fun j r => ?_)
    simp only [one_mul, MatOp.one_mul, zero_sub]
    exact principal_gate G.output G.time (ev_one j) r
  exact ((G.stack_raw ha R).left hm.stack).left h

theorem solution [SnapAPI] [RollOps] (ha : SpatialSymbol b A m a) (hm : Mask k M) (R) :
    Seed b A m k ε R (fun s => paint (M (some s)) (stripe G.χ a)) := by
  classical
  refine hm.seed (X := fun o => G.finalOp R a (M o))
    (fun o => G.shot ha (hm.tint o) R) (G.stack_shield ha hm R) ?_ ?_
  · refine eventually_all.mpr fun o => ?_
    filter_upwards [G.raw_ok ha R, G.slim ha (M o) R] with i hf hs
    exact fun _ _ => G.same_operator hf (hm.tint o).cont hs
  · exact .of_forall (fun _ _ _ => G.same_symbol _ _ _)

end Grid

/-! ## The spatial calculus contract -/

public theorem contract [BaseAPI] [TimeAPI] [LocalGeoAPI] [GalaxyAPI]
    [KernelAPI] [PaneAPI] [RoughAPI] [SeamAPI] [BealsAPI] [SymbolAPI] [SpectralAPI]
    [SnapAPI] [DivisionAPI] [JointAPI] [GlideAPI] : SpatAPI where
  rollOps := rollOps
  waveOps := waveOps
  shoot hk hf match_ ε R hε := by
    let : RollOps := rollOps
    refine reduce hk hf match_ (fun hm _ ha => ?_)
    refine sparse hm ha (width_gt hε) ?_
    intro χ hχ ht
    obtain ⟨G, rfl⟩ := grid_exists hε hχ ht
    exact G.solution ha hm R

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.SpatBuild.contract

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SpatBuild
