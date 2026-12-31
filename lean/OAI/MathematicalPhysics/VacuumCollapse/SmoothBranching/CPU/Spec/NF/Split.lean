module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.NF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Spool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Splitting a passage symbol

Exact preliminaries for Cn4–5.

We do this in two stages:
* Taylor in the spatial variables (label at output included), with
  remainder still in kernel form. On the polynomial we reduce to spatial
  moments of the input.
* After matching the moments with the compiler, Taylor in projected
  frequency, so we need only control these Taylor errors on model spectra.

`Split.coil` is what we feed to the compiler. The two main results are about
projection from spatial moments:
* `fire_split`: Taylor formula for the output with explicit remainder;
* a representation for the output state of the compiler.

Through the splitting our inputs (gate or lens) are interchangeable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.Split

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open EAlg hiding pack
open Pass MeasureTheory
open Micro (hintegral cis)
open scoped _root_.ContDiff

abbrev Vec := V 3
abbrev Symbol := (Arg → ℝ) → ℂ

def mon (x : Mono) (X : Vec) : ℂ := Taylor.powMon x X

def rows (N : ℕ) := Taylor.through (Fin 3) N

/-- Spatial derivative multi-index. -/
def slot (x b : Mono) (l : ℕ) : Multiset Arg :=
  x.map .src + b.map .dst + Multiset.replicate l .v

/-- Append frequency. -/
def key (x b : Mono) (l j : ℕ) : Multiset Arg :=
  slot x b l + Multiset.replicate j .q

def center (q : ℝ) : Arg → ℝ := pack q 0 0 0

/-- Taylor coefficient for the spatial variables. -/
def slice (N : ℕ) (K : Symbol) (x b : Mono) (l : ℕ) : Spec1 :=
  let s := slot x b l
  if s.card ≤ N then fun q => (Taylor.fact s : ℂ)⁻¹ * pds s.toList K (center q) else 0

def partialSum (N : ℕ) (K : Symbol) (v : ℝ) (X Y : Vec) : Spec1 :=
  ∑ b ∈ rows N, ∑ x ∈ rows N, ∑ l ∈ Finset.range (N+1),
    (mon b Y * mon x X * (v : ℂ)^l) • slice N K x b l

def line (K : Symbol) (v : ℝ) (X Y : Vec) : Spec1 := fun q => K (pack q v X Y)

def rest (N : ℕ) (K : Symbol) (v : ℝ) (X Y : Vec) : Spec1 :=
  line K v X Y - partialSum N K v X Y

/-- Taylor coefficient including frequency derivatives. -/
def coeff (N : ℕ) (f : Multiset Arg → ℂ) (x b : Mono) (l j : ℕ) : ℂ :=
  let s := slot x b l
  if s.card ≤ N then
    (Taylor.fact s : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹ * f (key x b l j)
  else 0

def full (N : ℕ) (f : Multiset Arg → ℂ) (x b : Mono) (l : ℕ) : Spec1 :=
  ∑ j ∈ Finset.range (N+1), coeff N f x b l j • ((arg - 1)^j)

def jets (K : Symbol) (s : Multiset Arg) : ℂ := pds s.toList K mark

/-! ## Taylor formulas -/

theorem card_slot (x b l) : (slot x b l).card = x.card + b.card + l := by simp [slot]

private theorem slot_inj {x b x' b' : Mono} {l l' : ℕ}
    (e : slot x b l = slot x' b' l') : x = x' ∧ b = b' ∧ l = l' := by
  have he := Multiset.ext.mp e
  simp only [slot, Multiset.count_add, Multiset.count_replicate] at he
  have es : x = x' := by
    refine Multiset.ext.mpr fun i => ?_
    have cross (b : Mono) : (b.map Arg.dst).count (.src i) = 0 := by simp
    simpa [Multiset.count_map_eq_count' _ _ (@Arg.src.inj), cross] using he (.src i)
  have ed : b = b' := by
    refine Multiset.ext.mpr fun i => ?_
    simpa [es, Multiset.count_map_eq_count' _ _ (@Arg.dst.inj)] using he (.dst i)
  exact ⟨es, ed, by simpa [card_slot, es, ed] using congrArg Multiset.card e⟩

private theorem slot_surj (s : Multiset Arg) (h : Arg.q ∉ s) :
    ∃ x b l, slot x b l = s := by
  induction s using Multiset.induction with
  | empty => exact ⟨0,0,0,by simp [slot]⟩
  | cons a s ih =>
    simp at h
    obtain ⟨x,b,l,rfl⟩ := ih h.2
    cases a with
    | q => exact absurd rfl h.1
    | src i => exact ⟨i ::ₘ x,b,l,by simp [slot]⟩
    | dst i => exact ⟨x,i ::ₘ b,l,by simp [slot]⟩
    | v => exact ⟨x,b,l+1,by simp [slot,Multiset.replicate_succ]⟩

private theorem slot_sum (N : ℕ) (f : Multiset Arg → ℂ) (hf : ∀ s, Arg.q ∈ s → f s = 0) :
    (∑ b ∈ rows N, ∑ x ∈ rows N, ∑ l ∈ Finset.range (N+1),
      if (slot x b l).card ≤ N then f (slot x b l) else 0) =
    ∑ s ∈ Taylor.through Arg N, f s := by
  let domain := rows N ×ˢ (rows N ×ˢ Finset.range (N+1))
  let g (a : Mono × Mono × ℕ) := slot a.2.1 a.1 a.2.2
  calc
    _ = ∑ a ∈ domain with (g a).card ≤ N, f (g a) := by
      simp only [domain, g, Finset.sum_filter, Finset.sum_product]
    _ = ∑ s ∈ Taylor.through Arg N with Arg.q ∉ s, f s := by
      refine Finset.sum_bij (fun a _ => g a) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        exact Finset.mem_filter.mpr
          ⟨Taylor.mem_through.mpr (Finset.mem_filter.mp ha).2, by simp [g, slot, Multiset.mem_replicate]⟩
      · intro a₁ _ a₂ _ he
        obtain ⟨e,h,k⟩ := slot_inj he
        exact Prod.ext h (Prod.ext e k)
      · intro s hs
        simp at hs
        obtain ⟨x,b,l,rfl⟩ := slot_surj s hs.2
        rw [card_slot] at hs
        exact ⟨(b,x,l), by simp [domain,g,rows,card_slot]; omega, rfl⟩
    _ = _ := Finset.sum_filter_of_ne fun s _ h hs => h (hf s hs)

set_option backward.isDefEq.respectTransparency.types false in
theorem spatial (N : ℕ) (K : Symbol) (v : ℝ) (X Y : Vec) (q : ℝ) :
    partialSum N K v X Y q =
      Taylor.cut N (fun z => K (center q + z)) (pack 0 v X Y) := by
  simp only [partialSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold Taylor.cut Taylor.part Taylor.poly
  rw [← slot_sum]
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun l _ => ?_
    have fac :
        Taylor.powMon (slot x b l) (pack 0 v X Y) =
        Taylor.powMon x X * Taylor.powMon b Y * v^l := by
      simp [slot, Taylor.powMon, pack]
    simp only [slice, mon, Taylor.mon, fac, Taylor.coeff_translate]
    split_ifs
    · rw [Complex.real_smul]
      push_cast
      ring
    · exact mul_zero _
  · intro s hs
    have : Taylor.powMon s (pack 0 v X Y) = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨.q, hs, rfl⟩)
    rw [Taylor.mon, this, mul_zero, zero_smul]

theorem pack_add (q v X Y) : center q + pack 0 v X Y = pack q v X Y := by
  funext i; cases i <;> simp [center,pack]

theorem smooth_pack (v X Y) : ContDiff ℝ ∞ (fun q => pack q v X Y) := by
  refine contDiff_pi.mpr fun i => ?_
  cases i <;> simp only [pack] <;> fun_prop

theorem derivative (v X Y q) :
    HasDerivAt (fun q => pack q v X Y) (Pi.single Arg.q 1) q := by
  rw [show (fun q => pack q v X Y) = fun q => q • Pi.single Arg.q (1:ℝ) + pack 0 v X Y by
        funext q i; cases i <;> simp [pack]]
  simpa using ((hasDerivAt_id' q).smul_const (Pi.single Arg.q (1:ℝ))).add_const (pack 0 v X Y)

variable {K : Symbol}

theorem smooth_pds (h : ContDiff ℝ ∞ K) (xs : List Arg) :
    ContDiff ℝ ∞ (pds xs K) :=
  h.pds _ (by exact_mod_cast (le_top : (⊤ : ℕ∞) + xs.length ≤ ⊤))

theorem line_deriv (h : ContDiff ℝ ∞ K) (v X Y j) :
    iteratedDeriv j (line K v X Y) =
      line (pds (List.replicate j .q) K) v X Y := by
  induction j with
  | zero => simp
  | succ j ih =>
    funext q
    rw [iteratedDeriv_succ, ih, List.replicate_succ, pds_cons]
    exact ((smooth_pds h _ |>.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      (derivative v X Y q)).deriv

theorem smooth_center_pds (h : ContDiff ℝ ∞ K) (xs) :
    ContDiff ℝ ∞ (fun q => pds xs K (center q)) :=
  (smooth_pds h xs).comp (smooth_pack _ _ _)

theorem smooth_slice (h : ContDiff ℝ ∞ K) (N x b l) :
    ContDiff ℝ ∞ (slice N K x b l) := by
  simp only [slice]
  split
  · exact contDiff_const.mul (smooth_center_pds h _)
  · exact contDiff_const

private theorem order_ok (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)

theorem slice_deriv (h : ContDiff ℝ ∞ K) (N x b l j q) :
    iteratedDeriv j (slice N K x b l) q =
      if (slot x b l).card ≤ N then
        (Taylor.fact (slot x b l) : ℂ)⁻¹ * pds (key x b l j).toList K (center q)
      else 0 := by
  simp only [slice]
  split
  · rw [iteratedDeriv_const_mul _ ((smooth_center_pds h _).of_le (order_ok j)).contDiffAt]
    congr 1
    change iteratedDeriv j (line (pds (slot x b l).toList K) 0 0 0) q = _
    rw [line_deriv (smooth_pds h _), ← pds_append]
    apply pds_perm _ ((h.of_le (order_ok _)).contDiffAt)
    rw [← Multiset.coe_eq_coe]
    simp [key, add_comm]
    rw [← Multiset.coe_add, Multiset.coe_toList]; rfl
  · simp

theorem freq (h : ContDiff ℝ ∞ K) (N x b l q) :
    full N (jets K) x b l q =
    ∑ j ∈ Finset.range (N+1), ((q-1)^j / (j.factorial : ℝ)) •
      iteratedDeriv j (slice N K x b l) 1 := by
  rw [full, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slice_deriv h, show center 1 = mark from rfl]
  simp [coeff, jets, arg, Complex.real_smul]
  split <;> ring

/-! ## Projection identity -/

def norming (h : ℝ) : ℂ := (2 * (Real.pi : ℂ) * h)⁻¹

variable {Z : Type} [MeasureSpace Z]

/-- Generalized Fourier measurement. -/
def observe (h : ℝ) (u : Z → ℝ) (f : Z → ℂ) : Spec1 :=
  fun q => norming h * hintegral volume (fun z => cis (-(q*u z/h)) * f z)

theorem observe_id (h : ℝ) (f : Spec1) : observe h id f = proj h f := by
  unfold proj
  rfl

variable [MetricSpace Z] [ProperSpace Z] [BorelSpace Z] [IsLocallyFiniteMeasure (volume : Measure Z)]

theorem continuous_hintegral {D : Type} [MetricSpace D] [ProperSpace D] {f : D → Z → ℂ}
    (hf : Continuous (Function.uncurry f)) {s : Set Z} (hs : IsCompact s)
    (supp : ∀ x z, z ∉ s → f x z = 0) :
    Continuous (fun x => hintegral volume (f x)) := by
  convert continuous_parametric_integral_of_continuous (μ := volume) hf hs using 1
  funext x
  have ci : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  rw [Micro.hintegral_eq volume (ci.integrable_of_hasCompactSupport (.intro hs (supp x))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (supp x)]

section Fubini

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]

open _root_.Filter

private theorem nested {f : A × B → ℂ} (hi : Integrable f (μ.prod ν)) :
    hintegral μ (fun x => hintegral ν (fun y => f (x,y))) = ∫ x, ∫ y, f (x,y) ∂ν ∂μ := by
  have e : (fun x => hintegral ν (fun y => f (x,y))) =ᵐ[μ] (fun x => ∫ y, f (x,y) ∂ν) :=
    hi.prod_right_ae.mono fun _ => Micro.hintegral_eq ν
  rw [Micro.hintegral_eq _ (hi.integral_prod_left.congr e.symm)]
  exact integral_congr_ae e

theorem swap {f : A → B → ℂ} (hi : Integrable (Function.uncurry f) (μ.prod ν)) :
    hintegral μ (fun x => hintegral ν (f x)) =
      hintegral ν (fun y => hintegral μ (fun x => f x y)) :=
  (nested hi).trans ((integral_integral_swap hi).trans (nested hi.swap).symm)

theorem factor (μ : Measure A) (c : ℂ) (f : A → ℂ) :
    c * hintegral μ f = hintegral μ (fun x => c * f x) :=
  (map_smul (hintegral μ) c f).symm

end Fubini

private theorem syn_h (h : ℝ) (f : Spec1) (v : ℝ) :
    syn h f v = hintegral volume (fun q => cis (q*v/h) * f q) := by
  unfold syn; rfl

variable {u : Z → ℝ} {f : Z → ℂ}

theorem continuous_observe (h : ℝ) (hu : Continuous u)
    (hf : Continuous f) (sf : HasCompactSupport f) :
    Continuous (observe h u f) := by
  refine continuous_const.mul (continuous_hintegral ?_ sf ?_)
  · unfold Function.uncurry cis; fun_prop
  · intro x z hz
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem beam_observe (h v : ℝ) {k : ℝ → ℂ} (hk : Continuous k) (sk : HasCompactSupport k)
    (hu : Continuous u) (hf : Continuous f) (sf : HasCompactSupport f) :
    syn h (k * observe h u f) v =
      hintegral volume (fun z => norming h * f z * syn h k (v-u z)) := by
  simp only [syn_h, observe, Pi.mul_apply, factor]
  rw [swap]
  · refine congrArg _ (funext fun z => congrArg _ (funext fun q => ?_))
    have e : cis (q*(v-u z)/h) = cis (q*v/h) * cis (-(q*u z/h)) := by
      rw [show q*(v-u z)/h = q*v/h + -(q*u z/h) by ring]
      simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [e]
    ring
  · apply Continuous.integrable_of_hasCompactSupport
    · unfold Function.uncurry cis; fun_prop
    · refine .intro (sk.prod sf) ?_
      rintro ⟨q,z⟩ h
      simp only [Set.mem_prod] at h
      rcases not_and_or.mp h with h | h <;> simp [image_eq_zero_of_notMem_tsupport h]

/-! ## Projection from spatial moments -/

abbrev Lines := Mono → Mono → ℕ → Spec1
abbrev Mass := Mono → Spec1

def focus (N : ℕ) (h v : ℝ) (Y : Vec) (k : Lines) : Mass →ₗ[ℂ] ℂ where
  toFun m := ∑ b ∈ rows N, mon b Y * ∑ x ∈ rows N, ∑ l ∈ Finset.range (N+1),
    (v : ℂ)^l * syn h (k x b l * m x) v
  map_add' := by intros; simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c m
    simp only [Pi.smul_apply, mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply]
    simp [mul_left_comm _ c, ← Finset.mul_sum]

def moments (h : ℝ) (u : Z → ℝ) (X : Z → Vec) (f : Z → ℂ) : Mass :=
  fun x => observe h u (fun z => mon x (X z) * f z)

def fire (h v : ℝ) (u : Z → ℝ) (k : Z → Spec1) (f : Z → ℂ) : ℂ :=
  hintegral volume (fun z => norming h * f z * syn h (k z) (v-u z))

theorem focus_def (N h v Y k m) :
    focus N h v Y k m =
      ∑ b ∈ rows N, mon b Y * ∑ x ∈ rows N, ∑ l ∈ Finset.range (N+1),
        (v : ℂ)^l * syn h (k x b l * m x) v := rfl

attribute [irreducible] focus

theorem focus_sub (N h v Y k l m) :
    focus N h v Y k m - focus N h v Y l m = focus N h v Y (k-l) m := by
  simp only [Pi.sub_apply, map_sub, focus_def, sub_mul, mul_sub, Finset.sum_sub_distrib]

structure Regular (K : Symbol) (R : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ K
  supp (z) : R < |z Arg.q| → K z = 0

variable {R : ℝ}

namespace Regular

variable (hr : Regular K R)
include hr

theorem line0 (v X Y q) (hq : R < |q|) : line K v X Y q = 0 := hr.supp _ hq

theorem slice0 (N x b l q) (hq : R < |q|) : slice N K x b l q = 0 := by
  have he : K =ᶠ[nhds (center q)] 0 := by
    have t : Continuous (fun z : Arg → ℝ => |z .q|) := by fun_prop
    filter_upwards [(isOpen_lt continuous_const t).mem_nhds (x := center q)
      (show R < |center q Arg.q| from hq)] with z hz
    exact hr.supp z hz
  simp only [slice]
  split
  · beta_reduce
    rw [he.pds_eq]
    rw [pds_zero]
    exact mul_zero _
  · rfl

theorem compact_slice (N x b l) : HasCompactSupport (slice N K x b l) :=
  HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun _ h =>
    hr.slice0 _ _ _ _ _ (lt_of_not_ge fun e => h (abs_le.mp e))

theorem rest0 (N v X Y q) (hq : R < |q|) : rest N K v X Y q = 0 := by
  simp [rest, partialSum, hr.line0 _ _ _ _ hq, hr.slice0 _ _ _ _ _ hq]

end Regular

theorem continuous_mon (x) : Continuous (mon x) :=
  Complex.continuous_ofReal.comp (Taylor.contDiff_powMon (m := ∞) x).continuous

variable {X : Z → Vec}

theorem fire_split (hr : Regular K R) (hu : Continuous u) (hX : Continuous X)
    (hf : Continuous f) (sf : HasCompactSupport f) (N h v Y) :
    fire h v u (fun z => line K v (X z) Y) f =
      focus N h v Y (slice N K) (moments h u X f) +
      fire h v u (fun z => rest N K v (X z) Y) f := by
  have e (x b l) : syn h (slice N K x b l * moments h u X f x) v =
      hintegral volume (fun z => norming h * (mon x (X z) * f z) *
        syn h (slice N K x b l) (v-u z)) :=
    beam_observe _ _ (smooth_slice hr.smooth ..).continuous (hr.compact_slice ..) hu
      (((continuous_mon x).comp hX).mul hf) sf.mul_left
  rw [← sub_eq_iff_eq_add]
  simp only [fire, ← map_sub, focus_def, e, factor, ← map_sum]
  refine congrArg _ (funext fun z => ?_)
  simp only [Pi.sub_apply, rest, map_sub, partialSum, map_sum, map_smul, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, mul_sub, sub_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

theorem moments_continuous (h) (hu : Continuous u) (hX : Continuous X)
    (hf : Continuous f) (sf : HasCompactSupport f) (x) :
    Continuous (moments h u X f x) :=
  continuous_observe _ hu (((continuous_mon x).comp hX).mul hf) sf.mul_left

structure Field (R : ℝ) (k : Z → Spec1) : Prop where
  cont : Continuous (Function.uncurry k)
  supp (z q) : R < |q| → k z q = 0

omit [MeasureSpace Z] [ProperSpace Z] [BorelSpace Z] [IsLocallyFiniteMeasure (volume : Measure Z)] in
theorem Regular.line_field (hr : Regular K R) (hX : Continuous X) (v Y) :
    Field R (fun z => line K v (X z) Y) := by
  refine ⟨hr.smooth.continuous.comp (continuous_pi fun i => ?_), fun _ => hr.line0 _ _ _⟩
  cases i <;> simp only [pack] <;> fun_prop

omit [MeasureSpace Z] [ProperSpace Z] [BorelSpace Z] [IsLocallyFiniteMeasure (volume : Measure Z)] in
theorem Regular.rest_field (hr : Regular K R) (hX : Continuous X) (N v Y) :
    Field R (fun z => rest N K v (X z) Y) := by
  refine ⟨(hr.line_field hX v Y).cont.sub ?_, fun _ => hr.rest0 _ _ _ _⟩
  change Continuous (fun p : Z × ℝ => partialSum N K v (X p.1) Y p.2)
  simp only [partialSum, Finset.sum_apply, Pi.smul_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => (continuous_const.mul
      ((continuous_mon _).comp (hX.comp continuous_fst)) |>.mul continuous_const).smul
      ((smooth_slice hr.smooth ..).continuous.comp continuous_snd)

variable {k : Z → Spec1}

omit [MeasureSpace Z] [BorelSpace Z] [IsLocallyFiniteMeasure (volume : Measure Z)] in
theorem continuous_fire (hu : Continuous u) (hk : Field R k) (h v) :
    Continuous (fun z => syn h (k z) (v-u z)) := by
  simp only [syn_h]
  refine continuous_hintegral ?_ (isCompact_Icc (a := -R) (b := R)) ?_
  · exact Continuous.mul (by unfold cis; fun_prop) hk.cont
  · intro z q hq
    rw [hk.supp z q (lt_of_not_ge fun e => hq (abs_le.mp e)), mul_zero]

theorem fire_integral (hu : Continuous u) (hf : Continuous f) (sf : HasCompactSupport f)
    (hk : Field R k) (h v) :
    fire h v u k f =
      ∫ z, norming h * f z * syn h (k z) (v-u z) :=
  Micro.hintegral_eq volume
    (((continuous_const.mul hf).mul (continuous_fire hu hk h v)).integrable_of_hasCompactSupport
      sf.mul_left.mul_right)

/-! ## Spool coordinates -/

open scoped Matrix.Norms.Elementwise Matrix

sb_fix_matrix

def entry (i j : SymIx) : Mat →L[ℝ] ℂ where
  toFun m := m i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

def monoK (B : Spool) (i j : SymIx) : Symbol := fun z => B z i j

structure RegularSpool (B : Spool) (R : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ B
  supp (z) : R < |z Arg.q| → B z = 0

namespace RegularSpool

variable {B : Spool} (hr : RegularSpool B R)
include hr

theorem mono (i j) : Regular (monoK B i j) R :=
  ⟨(entry i j).contDiff.comp hr.smooth, fun z h => congrArg (entry i j) (hr.supp z h)⟩

theorem jets_entry (i j s) : jets (monoK B i j) s = Spool.coeff B s i j := by
  rw [jets, ← Taylor.coeff_translate]
  have h : ContDiff ℝ (s.card : ℕ) (fun z => B (mark + z)) :=
    (hr.smooth.of_le (order_ok _)).comp (contDiff_const.add contDiff_id)
  exact Taylor.coeff_clm (entry i j) h.contDiffAt

theorem beam_entry (h v Y u X i j) :
    beam h⁻¹ 0 B v Y u X i j =
      norming h * syn h (line (monoK B i j) v X Y) (v-u) := by
  let F := fun q => cis (h⁻¹*q*(v-u)) • B (pack q v X Y)
  have ci : Continuous F := by
    unfold F
    have wc : Continuous (fun q => cis (h⁻¹*q*(v-u))) := by unfold cis; fun_prop
    exact wc.smul (hr.smooth.continuous.comp (smooth_pack v X Y).continuous)
  have fi : Integrable F := ci.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) (fun q hq => by
      have : B (pack q v X Y) = 0 := hr.supp _ (lt_of_not_ge fun e => hq (abs_le.mp e))
      exact congrArg₂ (· • ·) rfl this |>.trans (smul_zero ..)))
  rw [beam, add_zero, syn_h]
  change entry i j ((h⁻¹/(2*Real.pi)) • ∫ q, F q) = _
  rw [map_smul, ← ContinuousLinearMap.integral_comp_comm _ fi,
    ← Micro.hintegral_eq _ ((entry i j).integrable_comp fi), Complex.real_smul]
  congr 1
  · simp [norming, div_eq_mul_inv]
  congr 1
  funext q
  rw [show q * (v-u) / h = h⁻¹*q*(v-u) by ring]
  rfl

theorem bundle {g : Z → Ten ℂ} (hu : Continuous u) (hX : Continuous X)
    (hg : Continuous g) (sg : HasCompactSupport g) (h v Y) :
    Integrable (fun z => beam h⁻¹ 0 B v Y (u z) (X z) *ᵥ g z) ∧
    (∫ z, beam h⁻¹ 0 B v Y (u z) (X z) *ᵥ g z) =
      fun i => ∑ j, fire h v u (fun z => line (monoK B i j) v (X z) Y)
        (fun z => g z j) := by
  have hc : Continuous (fun z => beam h⁻¹ 0 B v Y (u z) (X z) *ᵥ g z) := by
    refine continuous_pi (fun i => ?_)
    simp only [Matrix.mulVec, dotProduct, hr.beam_entry]
    exact continuous_finsetSum _ fun _ _ => (continuous_const.mul
      (continuous_fire hu ((hr.mono ..).line_field hX v Y) ..)).mul
      ((continuous_apply _).comp hg)
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (.intro sg fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, Matrix.mulVec_zero])
  refine ⟨hi, ?_⟩
  funext i
  let P : Ten ℂ →L[ℝ] ℂ := ContinuousLinearMap.proj i
  change P (∫ z, _) = _
  rw [← P.integral_comp_comm hi,
    ← Micro.hintegral_eq _ (P.integrable_comp hi)]
  simp only [fire, ← map_sum]
  congr 1
  funext z
  simp [P, Matrix.mulVec, dotProduct, hr.beam_entry, mul_right_comm]

end RegularSpool

/-! ## Projection of compiled states -/

/-- Rectangular orders (0 through N included). -/
def square (N : ℕ) : Finset Orders :=
  Finset.range (N+1) ×ˢ Finset.range (N+1)

/-- Passage coefficients in NF, on scales T, W. -/
def coil (N : ℕ) (T W : ℝ) (g : Multiset Arg → Mat)
    (x b : Mono) (t : Orders) : Mat :=
  Matrix.of fun i j => (T : ℂ)^t.1 * (W : ℂ)^t.2 *
    coeff N (fun s => g s i j) x b t.1 t.2

def readout (p : Pattern) (d : Data) (s : Setup) (n : ℕ)
    (v : ℝ) (Y : Vec) : Ten ℂ :=
  fun i => ∑ b ∈ p.xs, mon b Y * s.time (p.state d n b i) v

def projected (p : Pattern) (d : Data) (s : Setup) (n : ℕ)
    (j : SymIx) : Mass :=
  fun x => s.eval (p.source d n x j)

variable {T W : ℝ}

theorem syn_full (ht : (T:ℂ) ≠ 0) (hw : (W:ℂ) ≠ 0)
    (N) (h v : ℝ) (g : Multiset Arg → Mat) (i j x b l f) :
    (v : ℂ)^l * syn h (full N (fun a => g a i j) x b l * f) v =
      ∑ m ∈ Finset.range (N+1),
        coil N T W g x b (l,m) i j * (((v : ℂ)/T)^l * syn h (offset W ^ m * f) v) := by
  simp only [full, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, coil, Matrix.of_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : (arg - 1)^m = (W : ℂ)^m • offset W ^ m := by
    funext q
    simp only [Pi.pow_apply, Pi.sub_apply, arg, Pi.one_apply, Pi.smul_apply, offset,
      smul_eq_mul, ← mul_pow, mul_div_cancel₀ _ hw]
  rw [this, smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul, div_pow]
  have aux (t w x c a : ℂ) (ht : t ≠ 0) :
      x * (c * (w*a)) = (t*w*c)*((x/t)*a) := by
    rw [mul_assoc t, mul_assoc t, mul_left_comm t, ← mul_assoc t, mul_div_cancel₀ _ ht]
    ac_rfl
  exact aux _ _ _ _ _ (pow_ne_zero _ ht)

theorem projection {p : Pattern} {d : Data} {s : Setup} {n N : ℕ}
    (hs : s.Valid) (ht : 0 < T) (hw : 0 < W)
    (hx : p.xs = rows N) (hts : p.coils = square N)
    (g : Multiset Arg → Mat) (hc : d.coil n = coil N T W g)
    (ct : d.clock n = s.tempo T) (cp : d.pitch n = s.tuning W)
    (v Y i) :
    readout p d s n v Y i =
      ∑ j, focus N s.h v Y (full N (fun a => g a i j)) (projected p d s n j) := by
  symm
  have hT : (T:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hW : (W:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  simp only [focus_def, readout, p.time_state d hs ct cp, hx, hts, hc, square,
    Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => syn_full hT hW N s.h v g ..

/-! ## Gate moment

For the first projection, before warp, we compute the source spectrum
directly from a polynomial patch in four phase coordinates. This
is the independence-of-variables calculation in Cn4. -/

open Setup
open scoped ComplexConjugate

def charge (U : V 4) : ℝ := U 0 + U 1 - U 2 - U 3

def voice (s : Setup) (W : ℝ) (i : Fin 4) (j : ℕ) : Spec1 :=
  syn s.hIn (s.tap W i j)

def pluck (s : Setup) (T W : ℝ) (z : Strike) (U : V 4) : ℂ :=
  ∏ i, signed i (((U i : ℂ)/T)^(z.1 i) * voice s W i (z.2 i) (U i))

/-- Gate patch for one spatial moment. -/
def patch (p : Pattern) (d : Data) (s : Setup) (T W : ℝ) (x : Mono) (i : SymIx)
    (U : V 4) : ℂ :=
  ∑ z ∈ p.strikes, d.gate x z i * pluck s T W z U

theorem pluck_eq (s : Setup) (z U) :
    pluck s T W z U = (∏ i, ((U i : ℂ)/T)^(z.1 i)) *
      ∏ i, signed i (voice s W i (z.2 i) (U i)) := by
  simp [pluck, Finset.prod_mul_distrib]

variable {s : Setup}

section Voice

variable (hs : s.Valid)
include hs

theorem continuous_voice (i j) : Continuous (voice s W i j) :=
  (((hs.tap_pulse W i j).rapid hs.waveIn).syn_smooth _).continuous

theorem voice0 {i u} (j) (hu : 2*s.HIn i < |u|) : voice s W i j u = 0 :=
  (hs.tap_pulse W i j).supp hs.waveIn _ hu

theorem pluck_cont (z) : Continuous (pluck s T W z) := by
  refine continuous_finsetProd _ fun i _ =>
    ((signed i).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional).comp ?_
  exact Continuous.mul (((Complex.continuous_ofReal.comp (continuous_apply i)).div_const _).pow _)
    ((continuous_voice hs ..).comp (continuous_apply i))

theorem pluck0 (z) {U i} (hu : 2*s.HIn i < |U i|) : pluck s T W z U = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by rw [voice0 hs _ hu, mul_zero, map_zero])

theorem patch_cont (p d x i) : Continuous (patch p d s T W x i) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (pluck_cont hs _)

theorem patch0 (p d x i) {U j} (hu : 2*s.HIn j < |U j|) : patch p d s T W x i U = 0 := by
  simp [patch, pluck0 hs _ hu]

omit hs in
theorem box_compact {f : V 4 → ℂ} (hf : ∀ U i, 2*s.HIn i < |U i| → f U = 0) :
    HasCompactSupport f := by
  refine .intro (isCompact_univ_pi fun i =>
    isCompact_Icc (a := -(2*s.HIn i)) (b := 2*s.HIn i)) ?_
  intro U h
  by_contra e
  exact h (fun i _ => abs_le.mp (le_of_not_gt fun p => e (hf U i p)))

theorem patch_compact (p d x i) : HasCompactSupport (patch p d s T W x i) :=
  box_compact (s := s) fun _ _ => patch0 hs _ _ _ _

end Voice

private theorem distributed (U) (q h : ℝ) :
    ∏ i, signed i (cis (-(q*U i/h))) = cis (-(q*charge U/h)) := by
  simp [signed, Fin.prod_univ_four, cis, charge, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  ring

private theorem integral_signed (i) (f : Spec1) :
    signed i (∫ u, f u) = ∫ u, signed i (f u) := by
  rw [signed]
  split
  · rfl
  · exact (integral_conj ..).symm

private theorem record (hs : s.Valid) (T W : ℝ) (z q) :
    quad (fun j => proj s.hIn ((fun u : ℝ => ((u : ℂ)/T)^(z.1 j)) *
        voice s W j (z.2 j)) q) =
      norming s.hIn ^ 4 *
        hintegral volume (fun U => cis (-(q*charge U/s.hIn)) * pluck s T W z U) := by
  let f (i : Fin 4) : Spec1 := (fun u : ℝ => ((u : ℂ)/T)^(z.1 i)) * voice s W i (z.2 i)
  let g i u := signed i (cis (-(q*u/s.hIn)) * f i u)
  have each (i) : signed i (proj s.hIn (f i) q) = norming s.hIn * ∫ u, g i u := by
    have hf : Continuous (f i) :=
      ((Complex.continuous_ofReal.div_const _).pow _).mul (continuous_voice hs ..)
    have hc : HasCompactSupport (f i) :=
      ((hs.tap_pulse ..).compact hs.waveIn).mul_left
    rw [proj_apply _ (hf.integrable_of_hasCompactSupport hc), map_mul, integral_signed]
    congr 1
    simp [norming, map_ofNat]
  change quad (fun j => proj s.hIn (f j) q) = _
  simp only [quad_eq, each, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← integral_fintype_prod_volume_eq_prod g]
  rw [Micro.hintegral_eq]
  · congr 2
    funext U
    simp only [g, map_mul _ (cis _) _, Finset.prod_mul_distrib, distributed]
    rfl
  · apply Continuous.integrable_of_hasCompactSupport
    · exact Continuous.mul (by unfold cis charge; fun_prop) (pluck_cont hs _)
    · exact box_compact (s := s) fun U i h => by rw [pluck0 hs _ h, mul_zero]

theorem gate (hs : s.Valid) (p : Pattern) (d : Data)
    (hc : d.chord = s.chords T W) (x i q) :
    projected p d s.straight 0 i x q =
      norming s.hIn ^ 4 *
        hintegral volume (fun U => cis (-(q*charge U/s.hIn)) * patch p d s T W x i U) := by
  rw [projected, p.eval_launch d hs hc]
  simp only [← voice.eq_def, record hs, mul_left_comm _ (norming s.hIn ^ 4), ← Finset.mul_sum]
  congr 1
  simp only [factor, ← map_sum]
  congr 1
  funext U
  simp [patch, Finset.mul_sum, mul_left_comm (cis _)]

/-! ## Gate tags

Exact rotation to the amplitude, with a tag index corresponding
to scaled differentiation.
-/

open Complex (I)

/-- Unsigned tag. Use `signed i` afterward for the negative slots. -/
def note (s : Setup) (W : ℝ) (i : Fin 4) (j : ℕ) : Spec1 :=
  fun u => cis (-(u/s.hIn)) * (I^j * voice s W i j u)

theorem rephase (s : Setup) (W : ℝ) (i j u) :
    cis (u/s.hIn) * note s W i j u = I^j * voice s W i j u := by
  rw [note, ← mul_assoc]
  simp [cis, ← Complex.exp_add]

section

variable (hs : s.Valid)
include hs

theorem smooth_voice (i j) : ContDiff ℝ ∞ (voice s W i j) :=
  ((hs.tap_pulse ..).rapid hs.waveIn).syn_smooth _

theorem smooth_note (i j) : ContDiff ℝ ∞ (note s W i j) :=
  ContDiff.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_id.div_const _).neg))).cexp (contDiff_const.mul (smooth_voice hs ..))

theorem voice_step (hw : (W:ℂ) ≠ 0) (i j u) :
    deriv (voice s W i j) u =
      I/s.hIn * (W * voice s W i (j+1) u + voice s W i j u) := by
  unfold voice
  rw [tap_succ, syn_offset hs.waveIn ((hs.tap_pulse ..).rapid hs.waveIn),
    mul_div_cancel₀ _ hw, sub_add_cancel, ← mul_assoc, div_mul_div_cancel₀,
    div_self Complex.I_ne_zero, one_mul]
  exact_mod_cast hs.waveIn.ne'

theorem note_step (hw : (W:ℂ) ≠ 0) (i j u) :
    HasDerivAt (note s W i j) (((W : ℂ)/s.hIn) * note s W i (j+1) u) u := by
  have e := ((hasDerivAt_id' u).div_const s.hIn).neg.ofReal_comp.const_mul I
  have f := ((smooth_voice hs (W := W) i j).differentiable (by simp) u).hasDerivAt
  refine (e.cexp.mul (f.const_mul (I^j))).congr_deriv ?_
  simp only [Pi.neg_apply, note, cis, voice_step hs hw]
  push_cast
  ring

theorem note_derivatives (hw : (W:ℂ) ≠ 0) (i j k) :
    iteratedDeriv k (note s W i j) = ((W : ℂ)/s.hIn)^k • note s W i (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext u
    rw [iteratedDeriv_succ, ih, Pi.smul_apply, pow_succ, smul_eq_mul, mul_assoc]
    exact ((note_step hs hw i (j+k) u).const_mul _).deriv

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.Split
