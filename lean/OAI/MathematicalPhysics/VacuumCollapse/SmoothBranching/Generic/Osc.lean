module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Testing an oscillation by its jets

Used for the high frequency comparisons in Cd–Cf.

For a large frequency `k` consider a real oscillation

`J(y) = Re(exp(i k φ(y)) a(y))`.

Assume bounded jets of phase and amplitude at zero, `φ(0)=0`, `a(0)→c` and
`dφ(0)→x`. Apply a differential functional of order at most `d` at zero,
divide by `k^d`. The limit is

`symbol(x) Re(i^d c)`.

Proved with ultrapower jets; see `limit_coeff_oscillate`, `limit_jetTest`.
`jetSym_ext` is the polynomial identity principle for the symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

/-! ## Taking limits -/

/-- Standard-part relation in argument order hypervalue, value. -/
def Limit {X : Type*} [TopologicalSpace X] (x : Hy X) (a : X) : Prop :=
  Near (𝓝 a) x

namespace Limit

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x y : Hy X} {a b : X}

theorem near (h : Limit x a) : Near (𝓝 a) x := h

theorem tendsto (h : Limit x a) : Tendsto @x uf (𝓝 a) := h

theorem const (a : X) : Limit a a := tendsto_const_nhds

theorem map (h : Limit x a) {f : X → Y} (hf : ContinuousAt f a) :
    Limit (f x) (f a) := h.near.map hf

theorem congr (h : Limit x a) (e : Ev (x = y)) : Limit y a :=
  h.tendsto.congr' e

theorem unique [T2Space X] (h : Limit x a) (g : Limit x b) : a = b :=
  tendsto_nhds_unique h.tendsto g.tendsto

theorem prodMk {y : Hy Y} {b : Y} (h : Limit x a) (g : Limit y b) :
    Limit (x, y) (a, b) := h.tendsto.prodMk_nhds g.tendsto

theorem ne [T1Space X] (h : Limit x a) (e : a ≠ b) : Ev (x ≠ b) :=
  h.near.ev (eventually_ne_nhds e)

theorem add [Add X] [ContinuousAdd X] (h : Limit x a) (g : Limit y b) :
    Limit (x + y) (a + b) := h.tendsto.add g.tendsto

theorem sub [Sub X] [ContinuousSub X] (h : Limit x a) (g : Limit y b) :
    Limit (x - y) (a - b) := h.tendsto.sub g.tendsto

theorem neg [Neg X] [ContinuousNeg X] (h : Limit x a) : Limit (-x) (-a) :=
  h.tendsto.neg

theorem smul [SMul X Y] [ContinuousSMul X Y] {y : Hy Y} {b : Y}
    (h : Limit x a) (g : Limit y b) : Limit (x • y) (a • b) :=
  h.tendsto.smul g.tendsto

theorem mul [Mul X] [ContinuousMul X] (h : Limit x a) (g : Limit y b) :
    Limit (x * y) (a * b) := h.tendsto.mul g.tendsto

theorem pow [Monoid X] [ContinuousMul X] (h : Limit x a) (n : ℕ) :
    Limit (x ^ n) (a ^ n) := h.tendsto.pow n

theorem div [GroupWithZero X] [ContinuousMul X] [ContinuousInv₀ X]
    (h : Limit x a) (g : Limit y b) (hb : b ≠ 0) :
    Limit (x / y) (a / b) := h.tendsto.div g.tendsto hb

theorem sum [AddCommMonoid X] [ContinuousAdd X] {ι : Type*} {s : Finset ι}
    {f : Hy (ι → X)} {g : ι → X} (h : ∀ i ∈ s, Limit (f i) (g i)) :
    Limit (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  tendsto_finsetSum s (fun i hi => (h i hi).tendsto)

theorem compact {S : Set X} (hc : IsCompact S) (hx : Ev (x ∈ S)) :
    ∃ a ∈ S, Limit x a := near_of_isCompact hc hx

end

section

variable {E : Type*} [NormedAddCommGroup E]
  {x y : Hy E} {a : E}

theorem of_zero (h : ‖x‖ ≺ 1) : Limit x 0 :=
  near_nhds_iff.mpr (by simpa only [dist_zero_right])

theorem tiny (h : Limit x 0) : ‖x‖ ≺ 1 := by
  simpa only [dist_zero_right] using near_nhds_iff.mp h.near

theorem bound (h : Limit x a) : ‖x‖ ≲ 1 :=
  bound_one_iff.mpr ⟨‖a‖ + 1, by
    have h' : Ev (‖x‖ < ‖a‖ + 1) :=
      h.tendsto.norm.eventually (gt_mem_nhds (lt_add_one _))
    exact h'.mono fun h => (abs_of_nonneg (norm_nonneg _)).le.trans h.le⟩

theorem of_sub (h : Limit x a) (e : ‖x - y‖ ≺ 1) : Limit y a := by
  simpa only [sub_sub_cancel, sub_zero] using h.sub (of_zero e)

theorem exists_of_bound [ProperSpace E] (hx : ‖x‖ ≲ 1) :
    ∃ a, Limit x a := by
  obtain ⟨r, hr⟩ := bound_one_iff.mp hx
  have h : Ev (x ∈ Metric.closedBall (0 : E) r) := hr.mono fun h => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_abs_self _).trans h
  obtain ⟨a, -, ha⟩ := compact (isCompact_closedBall ..) h
  exact ⟨a, ha⟩

end

theorem ofReal {x : Hy ℝ} {a : ℝ} (h : Limit x a) :
    Limit (Complex.ofReal x) (a : ℂ) := h.map Complex.continuous_ofReal.continuousAt

theorem re {x : Hy ℂ} {a : ℂ} (h : Limit x a) :
    Limit x.re a.re := h.map Complex.continuous_re.continuousAt

theorem cexp {x : Hy ℂ} {a : ℂ} (h : Limit x a) :
    Limit (Complex.exp x) (Complex.exp a) := h.map Complex.continuous_exp.continuousAt

end Limit

/-! ## Oscillations -/

open Taylor

/-- Scalar oscillation. -/
def oscillate {X : Type*} (k : ℝ) (φ : X → ℝ) (a : X → ℂ) (x : X) : ℂ :=
  Complex.exp (Complex.I * k * φ x) * a x

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The new amplitude after one normalized partial derivative. -/
def ampStep (k : ℝ) (φ : (ι → ℝ) → ℝ) (a : (ι → ℝ) → ℂ)
    (i : ι) (x : ι → ℝ) : ℂ :=
  Complex.I * pd i φ x * a x + k⁻¹ • pd i a x

section

variable {φ : (ι → ℝ) → ℝ} {a : (ι → ℝ) → ℂ} {x : ι → ℝ} {k : ℝ} {n : ℕ∞ω}

omit [DecidableEq ι] in
lemma oscillate_cd (k : ℝ) (hφ : ContDiffAt ℝ n φ x) (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (oscillate k φ a) x := by
  exact ((contDiffAt_const (c := Complex.I * k)).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffAt x hφ)).cexp.mul ha

lemma oscillate_pd (hk : k ≠ 0) (hφ : DifferentiableAt ℝ φ x)
    (ha : DifferentiableAt ℝ a x) (i) :
    k⁻¹ • pd i (oscillate k φ a) x = oscillate k φ (ampStep k φ a i) x := by
  have h := (((hasFDerivAt_const (Complex.I * k) x).mul
    (Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt)).cexp.mul ha.hasFDerivAt)
  change HasFDerivAt (fun x => Complex.exp (Complex.I * k * φ x) * a x) _ x at h
  unfold ampStep oscillate pd
  rw [h.fderiv]
  simp
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  field_simp
  ring

lemma oscillate_coeff_cons (hk : k ≠ 0) (i : ι) (s : Multiset ι)
    (hφ : ContDiffAt ℝ (s.card+1) φ 0) (ha : ContDiffAt ℝ (s.card+1) a 0) :
    k⁻¹ • coeff (oscillate k φ a) (i ::ₘ s) = coeff (oscillate k φ (ampStep k φ a i)) s := by
  rw [← coeff_pd i (oscillate_cd k hφ ha), ← coeff_const_smul]
  refine congrFun (coeff_congr ?_) s
  filter_upwards [hφ.eventually (by simp), ha.eventually (by simp)] with x h g
  exact oscillate_pd hk (h.differentiableAt (by simp)) (g.differentiableAt (by simp)) i

end

theorem pd_jetAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy ((ι → ℝ) → E)} {x : Hy (ι → ℝ)} {n : Hy ℕ} {A : Hy ℝ} {b : Budget}
    (hf : JetAt b (n+1) A f x) (i : ι) :
    JetAt b n A (pd i f) x := by
  have hd := hf.fderiv.clm_apply_const (c := Pi.single i 1) (.const _)
  simp only [one_mul] at hd
  exact hd

variable {φ : Hy ((ι → ℝ) → ℝ)} {a : Hy ((ι → ℝ) → ℂ)} {k : Hy ℝ}

lemma ampStep_jetAt {n : ℕ} (hk : k⁻¹ ≲ 1)
    (hφ : JetAt Budget.base (n+1) 1 φ 0)
    (ha : JetAt Budget.base (n+1) 1 a 0) (i : ι) :
    JetAt Budget.base n 1 (ampStep k φ a i) 0 := by
  have hn : Ev (n ≤ n+1) := .of_forall (Nat.le_succ _)
  have hi : JetAt Budget.base n 1 (fun _ : ι → ℝ => Complex.I) 0 :=
    JetAt.const (.const _)
  apply JetAt.add
  · have hm := (hi.mul ((pd_jetAt hφ i).map Complex.ofRealCLM)
      (.const n)).mul (ha.of_le hn) (.const n)
    simp only [one_mul] at hm
    exact hm
  · simpa only [one_mul] using (pd_jetAt ha i).const_smul (Budget.bound_base.mpr hk)

omit [Fintype ι] in
lemma Limit.ampStep {i : ι} {x : ℝ} {c : ℂ}
    (hk : Limit k⁻¹ 0) (hx : Limit (pd i φ 0) x)
    (hc : Limit (a 0) c) (hda : ‖pd i a 0‖ ≲ 1) :
    Limit (ampStep k φ a i 0) (Complex.I * x * c) := by
  obtain ⟨d, hd⟩ := Limit.exists_of_bound hda
  have h := (((Limit.const Complex.I).mul hx.ofReal).mul hc).add (hk.smul hd)
  rw [zero_smul, add_zero] at h
  exact h

/-- Principal jet of the oscillation, for centered phase. -/
lemma limit_coeff_oscillate {x : ι → ℝ} {c : ℂ} {s : Multiset ι}
    (hkn : Ev (k ≠ 0)) (hk : Limit k⁻¹ 0)
    (hφ : JetAt Budget.base s.card 1 φ 0) (ha : JetAt Budget.base s.card 1 a 0)
    (hz : Ev (φ 0 = 0)) (hx : ∀ i, Limit (pd i φ 0) (x i))
    (hc : Limit (a 0) c) :
    Limit (k⁻¹ ^ s.card • coeff (oscillate k φ a) s)
      (Complex.I ^ s.card * powMon s x * c) := by
  induction s using Multiset.induction_on generalizing a c with
  | empty =>
    simp [powMon]
    apply hc.congr
    exact hz.mono fun h => by simp [oscillate, h]
  | @cons i s ih =>
    rw [Multiset.card_cons] at hφ ha ⊢
    have hkb : k⁻¹ ≲ 1 := (abs_same _).2.trans hk.bound

    have h := ih (hφ.of_le (.of_forall (Nat.le_succ _))) (ampStep_jetAt hkb hφ ha i)
      (Limit.ampStep hk (hx i) hc (Budget.bound_base.mp (pd_jetAt ha i).val))
    rw [show Complex.I ^ (s.card + 1) * (powMon (i ::ₘ s) x : ℂ) * c =
        Complex.I ^ s.card * powMon s x * (Complex.I * x i * c) by
      rw [powMon_cons, Complex.ofReal_mul, pow_succ]; ring]
    apply h.congr
    filter_upwards [hkn, hφ.cd, ha.cd] with _ hkn hφ ha
    rw [Nat.cast_succ] at hφ ha
    rw [pow_succ, mul_smul, oscillate_coeff_cons hkn i s hφ ha]

/-- A differential jet test. -/
def jetTest (S : Finset (Multiset ι)) (w : S → ℝ)
    (f : (ι → ℝ) → ℝ) : ℝ :=
  ∑ s : S, w s * coeff f s.val

/-- Homogeneous symbol of a jet test. -/
def jetSym (S : Finset (Multiset ι)) (w : S → ℝ) (d : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ s : S, if s.val.card = d then w s * powMon s.val x else 0

omit [DecidableEq ι] in
lemma jetSym_contDiff (S : Finset (Multiset ι)) (d : ℕ) :
    ContDiff ℝ ω (fun (p : (S → ℝ) × (ι → ℝ)) => jetSym S p.1 d p.2) := by
  unfold jetSym
  apply ContDiff.sum
  intro s _
  split
  · exact ((contDiff_apply ℝ ℝ s).comp contDiff_fst).mul
      ((contDiff_powMon _).comp contDiff_snd)
  · exact contDiff_const

omit [DecidableEq ι] in
lemma jetSym_ext {S : Finset (Multiset ι)} {w : S → ℝ} {d : ℕ} {x : ι → ℝ}
    (h : ∀ᶠ y in 𝓝 x, jetSym S w d y = 0) :
    ∀ s : S, s.val.card = d → w s = 0 := by
  classical
  have hc : ContDiff ℝ ω (jetSym S w d) :=
    (jetSym_contDiff S d).comp (contDiff_const.prodMk contDiff_id)
  have hz : jetSym S w d = fun _ => 0 :=
    hc.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const h
  let a := fun s => if hs : s ∈ S then
    if s.card = d then (fact s : ℝ) * w ⟨s, hs⟩ else 0 else 0
  have he : Taylor.poly S a = jetSym S w d := by
    ext y
    unfold jetSym Taylor.poly
    rw [← Finset.sum_attach]
    apply Finset.sum_congr (by simp)
    intro s _
    simp only [a, dite_eq_left s.property, mon, smul_eq_mul]
    split
    · have : (fact s.val : ℝ) ≠ 0 := by exact_mod_cast (fact_pos _).ne'
      field_simp
    · simp
  intro s hs
  have ht : (fact s.val : ℝ) ≠ 0 := by exact_mod_cast (fact_pos _).ne'
  have h0 := congrArg (fun f => coeff f s.val) (he.trans hz)
  simpa [coeff_poly, coeff_const, a, s.property, hs, ht] using h0

lemma limit_coeff_re {x : ι → ℝ} {c : ℂ} {s : Multiset ι}
    (hkn : Ev (k ≠ 0)) (hk : Limit k⁻¹ 0)
    (hφ : JetAt Budget.base s.card 1 φ 0) (ha : JetAt Budget.base s.card 1 a 0)
    (hz : Ev (φ 0 = 0)) (hx : ∀ i, Limit (pd i φ 0) (x i))
    (hc : Limit (a 0) c) :
    Limit (k⁻¹ ^ s.card * coeff (fun y => (oscillate k φ a y).re) s)
      (powMon s x * (Complex.I ^ s.card * c).re) := by
  have h := (limit_coeff_oscillate hkn hk hφ ha hz hx hc).re
  rw [mul_comm (Complex.I ^ _) (Complex.ofReal _), mul_assoc,
    Complex.re_ofReal_mul] at h
  apply h.congr
  filter_upwards [hφ.cd, ha.cd] with i hφ ha
  change _ = _ * coeff (fun y => Complex.reCLM (oscillate k φ a y)) s
  rw [coeff_clm _ (oscillate_cd k hφ ha)]
  exact map_smul Complex.reCLM _ _

theorem limit_jetTest {x : ι → ℝ} {c : ℂ} {S : Finset (Multiset ι)}
    (w : S → ℝ) (d N : ℕ)
    (hw : ∀ s : S, w s ≠ 0 → s.val.card ≤ d ∧ s.val.card ≤ N)
    (hkn : Ev (k ≠ 0)) (hk : Limit k⁻¹ 0)
    (hφ : JetAt Budget.base N 1 φ 0) (ha : JetAt Budget.base N 1 a 0)
    (hz : Ev (φ 0 = 0)) (hx : ∀ i, Limit (pd i φ 0) (x i))
    (hc : Limit (a 0) c) :
    Limit (k⁻¹ ^ d * jetTest S w (fun y => (oscillate k φ a y).re))
      (jetSym S w d x * (Complex.I ^ d * c).re) := by
  unfold jetTest jetSym
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Limit.sum
  intro s _
  simp_rw [mul_left_comm _ (w s)]
  by_cases h0 : w s = 0
  · simp only [h0, zero_mul, ite_self]
    exact Limit.const _
  obtain ⟨hle, hl⟩ := hw s h0
  have h := limit_coeff_re (s := s.val) hkn hk
    (hφ.of_le (.of_forall hl)) (ha.of_le (.of_forall hl)) hz hx hc
  split
  · subst d
    rw [mul_assoc]
    exact (Limit.const _).mul h
  · have hp : d - s.val.card ≠ 0 := by omega
    have g := (Limit.const (w s)).mul ((hk.pow (d - s.val.card)).mul h)
    simpa only [zero_pow hp, zero_mul, mul_zero, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hle] using g

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
