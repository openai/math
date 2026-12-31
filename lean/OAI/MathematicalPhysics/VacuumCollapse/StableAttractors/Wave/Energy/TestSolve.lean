module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.JetPds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Retarded local inverse on tests, with parameters

Our solver is smooth for all parameters, retarded for all parameters, but
needs to be inverse only in some neighborhood of the base parameter (and
right inverse only up to target time). We assume good principal part at
the base parameter with uniform speed bound available there. Outside a
neighborhood of that parameter fiber the coefficients may be completely wild.

A sufficiently strong dilation transports the relevant compactum into a
standard period. We wrap coefficients smoothly in that period, keeping them
hyperbolic for all parameters by localizing parameter space as well.
In scaled coordinates use the periodic global linear theory; smoothness
and a test seminorm bound are inherited at this stage. Finally a cutoff
removes late times and spurious periods; by cone uniqueness this produces
both left and right inverse identities.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.TestSolve

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Price
open Set Filter Weak
open scoped Topology ContDiff

variable {ι P : Type} [Fintype ι]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]

@[expose] public section
abbrev Field (ι : Type) := X 4 → ι → ℝ

/-- The linear wave operator. -/
def op (A : LinearEq ι) (φ : Field ι) : Field ι :=
  fun x => pds [0, 0] φ x - (A x).acc φ x

/-- Solution map on tests φ supported in D, producing tests supported in K,
smooth in the parameter, vanishing as long as φ does. For parameters in U:
a uniform bound, right inverse through T, left inverse. -/
structure Valid (A : P → LinearEq ι) (T : ℝ) (D K : Set (X 4))
    (U : Set P) (S : P → Field ι → Field ι) : Prop where
  add {φ ψ} (h : Test D φ) (h' : Test D ψ) (p) : S p (φ+ψ) = S p φ + S p ψ
  smul {φ} (h : Test D φ) (p) (r : ℝ) : S p (r • φ) = r • S p φ
  test {φ} (h : Test D φ) (p) : Test K (S p φ)
  smooth {φ} (h : Test D φ) : ContDiff ℝ ∞ (fun z : P × X 4 => S z.1 φ z.2)
  ret {φ} (h : Test D φ) (p) (x : X 4) (hz : ∀ y : X 4, y 0 ≤ x 0 → φ y = 0) : S p φ x = 0
  bound : ∃ (n : ℕ) (C : ℝ), 0 < C ∧
    ∀ ⦃φ⦄, Test D φ → ∀ ⦃r⦄, CBd n φ r → ∀ p ∈ U, ∀ x, ‖S p φ x‖ ≤ C * r
  test_op {φ} (h : Test D φ) {p} (hp : p ∈ U) : Test D (op (A p) φ)
  right {φ} (h : Test D φ) {p} (hp : p ∈ U) (x : X 4) (hx : x 0 ≤ T) :
    op (A p) (S p φ) x = φ x
  left {φ} (h : Test D φ) {p} (hp : p ∈ U) : S p (op (A p) φ) = φ

end

-- begin internal

section
variable {A B : LinearEq ι} {a M R : ℝ} {x : X 4}
variable {u v φ : Field ι} {D : Set (X 4)}

lemma op_germ (he : A x = B x) (hu : u =ᶠ[𝓝 x] v) :
    op A u x = op B v x := by
  rw [op, he]
  exact (B x).lhs_congr hu

lemma op_test (hB : ContDiff ℝ ∞ B) (he : EqOn A B D) (h : Test D φ) :
    Test D (op A φ) := by
  have hz (C : LinearEq ι) (x : X 4) (hx : x ∉ tsupport φ) : op C φ x = 0 :=
    (C x).lhs_eq_zero (notMem_tsupport_iff_eventuallyEq.mp hx)
  have e : op A φ = op B φ := funext fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact op_germ (he (h.supp hx)) .rfl
    · exact (hz A x hx).trans (hz B x hx).symm
  rw [e]
  refine Test.of_supp (contDiff_iff_contDiffAt.mpr fun x => ?_) h.compact h.supp
    (fun x hx => by_contra fun hn => hx (hz B x hn))
  have f : CAt ⊤ φ x := h.smooth.contDiffAt
  exact (f.pds _ le_top).sub (CAt.acc hB.contDiffAt (f.lower le_top))

/-- Smooth field with zero data. -/
structure Z (a : ℝ) (u : Field ι) : Prop where
  smooth : ContDiff ℝ ∞ u
  val (x : X 4) (hx : x 0 = a) : u x = 0
  pd0 (x : X 4) (hx : x 0 = a) : pd 0 u x = 0

lemma Z.c (h : Z a u) {n} : CAt n u x :=
  h.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

lemma Z.d (h : Z a u) : DifferentiableAt ℝ u x :=
  h.c.diff le_rfl

lemma Z.add (h : Z a u) (g : Z a v) : Z a (u+v) := by
  refine ⟨h.smooth.add g.smooth, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Pi.add_apply, h.val x hx, g.val x hx, add_zero]
  · rw [Pi.add_def, pd_add _ h.d g.d, h.pd0 x hx, g.pd0 x hx, add_zero]

lemma op_add (h : Z a u) (g : Z a v) :
    op A (u+v) x = op A u x + op A v x :=
  (A x).lhs_add h.c g.c

lemma pd_const_smul (i) (r : ℝ) : pd i (r • u) = r • pd i u := by
  unfold pd
  rw [fderiv_const_smul_field]
  rfl

lemma Z.smul (h : Z a u) (r : ℝ) : Z a (r • u) := by
  refine ⟨contDiff_const.smul h.smooth, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Pi.smul_apply, h.val x hx, smul_zero]
  · rw [pd_const_smul, Pi.smul_apply, h.pd0 x hx, smul_zero]

lemma op_smul (h : Z a u) (r : ℝ) :
    op A (r • u) x = r • op A u x :=
  (A x).lhs_smul r h.c

structure Nice (B : LinearEq ι) (M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ B
  good (x : X 4) : (B x).p.Good
  bound (x : X 4) : ‖(B x).p‖ ≤ M

/-- Cone uniqueness from zero data on a slice and zero forcing in a box. -/
lemma Nice.zero (h : Nice B M) (hm : 1 ≤ M) (hu : Z a u)
    (hx : a ≤ x 0) (hr : 3 * M * (x 0 - a) < R)
    (he : ∀ y : X 4, y 0 ≤ x 0 → dist y x ≤ R → op B u y = 0) : u x = 0 := by
  let s := cone a (x 0) x.tail R (3*M)
  have mem : x ∈ closure s := subset_closure ⟨right_mem_uIcc, by
    simpa [abs_of_nonneg (sub_nonneg.mpr hx)]⟩
  have hq : Quiet B.prin u (pd 0 u) (closure s) := by
    refine Quiet.of_linear ⟨fun z _ => h.smooth.contDiffAt.fst.of_le (WithTop.coe_le_coe.mpr le_top),
      fun z _ => h.good z⟩ h.smooth.continuous.snd.continuousOn (fun _ _ => hu.c) ?_
    intro y hy
    obtain ⟨ht, hb⟩ := cone_closure_bound hy
    rw [uIcc_of_le hx] at ht
    refine sub_eq_zero.mp (he y ht.2 ?_)
    rw [cone_dist]
    price [ht.1, ht.2]
  have hz := hq.cone_zero
    (fun y _ _ => speed_timelike (h.good y) hm (h.bound y))
    (fun y _ => ⟨hu.val _ (by simp), hu.pd0 _ (by simp)⟩) mem
  exact congrFun hz none

lemma Nice.eq (h : Nice B M) (hm : 1 ≤ M) (hu : Z a u) (hv : Z a v)
    (hx : a ≤ x 0) (hr : 3 * M * (x 0 - a) < R)
    (he : ∀ y : X 4, y 0 ≤ x 0 → dist y x ≤ R → op B u y = op B v y) :
    u x = v x := by
  have hh := h.zero hm (hu.add (hv.smul (-1))) hx hr (fun y hy hy' => by
    rw [op_add hu (hv.smul _), op_smul hv, he y hy hy', neg_one_smul, add_neg_cancel])
  rw [neg_one_smul, ← sub_eq_add_neg, Pi.sub_apply, sub_eq_zero] at hh
  exact hh

end

/-- Untruncated solve; forcing and coefficients exact only on the big ball. -/
structure Core (A : P → LinearEq ι) (D : Set (X 4)) (M a b r : ℝ) (U : Set P)
    (B : P → LinearEq ι) (F : P → Field ι → Field ι) : Prop where
  nice (p) : Nice (B p) M
  exact_on (p) (hp : p ∈ U) (x) (hx : ‖x‖ ≤ r) : A p x = B p x
  smooth {φ} (h : Test D φ) : ContDiff ℝ ∞ (fun z : P × X 4 => F z.1 φ z.2)
  z {φ} (h : Test D φ) (p) : Z a (F p φ)
  eq {φ} (h : Test D φ) (p) (x) (hx : ‖x‖ ≤ r) : op (B p) (F p φ) x = φ x
  bound : ∃ C : ℝ, 0 < C ∧
    ∀ ⦃φ⦄, Test D φ → ∀ ⦃m⦄, CBd 3 φ m → ∀ p ∈ U, ∀ x ∈ slab (Icc a b), ‖F p φ x‖ ≤ C*m

/-! ## Cutting the solution to a test -/

/-- L bounds travel distance through time T+1 from slice a. Source tests have
radius d and start at a+1. We use a cutoff χ, equal to 1 near k (their zone
of influence through T, overestimated); χ supported in s, a slightly larger
box, with every point within L of s still in the big ball of the Core. Thus:
* on s the Core solution F is completely determined by source in the big ball;
* for data with parameter in U the operator B agrees with A there;
* the truncated S = χ • F is valid. In particular, cutoff errors are confined
  to late times: at times ≤ T, in s outside k, even the germ of F must vanish. -/
lemma Core.cut {A B : P → LinearEq ι} {F : P → Field ι → Field ι}
    {M a T d L : ℝ} {D : Set (X 4)} {U : Set P}
    (hm : 1 ≤ M) (ha : a < T+1) (hL : 3*M*(T+1-a) < L)
    (hD : ∀ x ∈ D, x 0 ∈ Icc (a+1) T ∧ ‖x‖ ≤ d)
    (c : Core A D M a (T+1) (d+2*L+1) U B F) :
    ∃ K S, IsCompact K ∧ (∀ x ∈ K, x 0 ≤ T+1) ∧ Valid A T D K U S := by
  let s := {x : X 4 | x 0 ∈ Ioo a (T+1) ∧ ‖x‖ < d+L+1}
  have ho : IsOpen s :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_lt continuous_norm continuous_const)
  let core := {x : X 4 | a+1 ≤ x 0 ∧ ‖x‖ ≤ d+L}
  have hc : IsCompact core :=
    (isCompact_closedBall (0 : X 4) (d+L)).of_isClosed_subset
      ((isClosed_Ici.preimage (continuous_apply 0)).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hx => by simpa using hx.2)
  let k := core ∩ {x | x 0 ≤ T}
  have hk : IsCompact k := hc.inter_right (isClosed_Iic.preimage (continuous_apply 0))
  have hks : k ⊆ s := fun x ⟨⟨hl, hd⟩, hr⟩ =>
    ⟨⟨(lt_add_one a).trans_le hl, lt_of_le_of_lt hr (lt_add_one T)⟩, hd.trans_lt (lt_add_one _)⟩
  have hDk : D ⊆ k := fun x hx =>
    ⟨⟨(hD x hx).1.1, by price [(hD x hx).2]⟩, (hD x hx).1.2⟩
  obtain ⟨χ, hχ, one⟩ := exists_test_one hk (show k ⊆ interior s by rwa [ho.interior_eq])
  have far {x} (hx : x ∉ s) : χ x = 0 := by_contra fun hn => hx (hχ.mem hn)
  let S (p) (φ) (x) := χ x • F p φ x

  -- Uniqueness on s.
  have small {x} (hx : x ∈ s) : ‖x‖ ≤ d+2*L+1 := by price [hx.2]
  have width {x} (hx : x ∈ s) : 3*M*(x 0-a) < L := by price [hx.1.2]
  have big {x y} (hx : x ∈ s) (hy : dist y x ≤ L) : ‖y‖ ≤ d+2*L+1 := by
    price [norm_sub_norm_le y x, dist_eq_norm y x, hx.2]
  have unique {p φ v} (h : Test D φ) (hv : Z a v)
      (he : ∀ y, ‖y‖ ≤ d+2*L+1 → φ y = op (B p) v y) (x) :
      S p φ x = χ x • v x := by
    unfold S
    by_cases hx : x ∈ s
    · congr 1
      exact (c.nice p).eq hm (c.z h p) hv hx.1.1.le (width hx) fun y _ hy =>
        (c.eq h p y (big hx hy)).trans (he y (big hx hy))
    · rw [far hx, zero_smul, zero_smul]
  have vanish {φ} (h : Test D φ) (p x)
      (hz : ∀ y : X 4, y 0 ≤ x 0 → dist y x ≤ L → φ y = 0) : S p φ x = 0 := by
    unfold S
    by_cases hx : x ∈ s
    · have hf := (c.nice p).zero hm (c.z h p) hx.1.1.le (width hx) fun y hy hy' =>
        (c.eq h p y (big hx hy')).trans (hz y hy hy')
      rw [hf, smul_zero]
    · rw [far hx, zero_smul]

  have test_op {φ} (h : Test D φ) {p} (hp : p ∈ U) : Test D (op (A p) φ) :=
    op_test (c.nice p).smooth
      (fun x hx => c.exact_on p hp x (small (hks (hDk hx)))) h

  refine ⟨tsupport χ, S, hχ.compact, fun x hx => (hχ.supp hx).1.2.le,
    ⟨?_, ?_, ?_, ?_, fun h p x hz => vanish h p x (fun y hy _ => hz y hy), ?_, test_op, ?_, ?_⟩⟩
  · intro φ ψ h h' p
    funext x
    rw [unique (h.add h') ((c.z h p).add (c.z h' p)), Pi.add_apply]
    · exact smul_add ..
    · intro y hy
      rw [op_add (c.z h p) (c.z h' p), c.eq h p y hy, c.eq h' p y hy, Pi.add_apply]
  · intro φ h p r
    funext x
    rw [unique (h.const_smul r) ((c.z h p).smul r), Pi.smul_apply]
    · exact smul_comm ..
    · intro y hy
      rw [op_smul (c.z h p), c.eq h p y hy, Pi.smul_apply]
  · intro φ h p
    have ht : Test (tsupport χ) χ := { hχ with supp := Subset.rfl }
    exact ht.smul_right (fun _ _ => (c.z h p).c)
  · intro φ h
    exact (hχ.smooth.comp contDiff_snd).smul (c.smooth h)
  · obtain ⟨C, hC, hb⟩ := c.bound
    obtain ⟨N, hN⟩ := CBd.exists_of_compact (k := 0) hχ.compact
      (hχ.smooth.of_le (by simp))
    refine ⟨3, max 1 N * C, by positivity, fun {φ} h {r} hr p hp x => ?_⟩
    unfold S
    rw [norm_smul, mul_assoc]
    by_cases hx : x ∈ s
    · exact mul_le_mul ((hN.le x).trans (le_max_right ..))
        (hb h hr p hp x (Ioo_subset_Icc_self hx.1)) (norm_nonneg _) (by positivity)
    · price [far hx, hr.nonneg]
  · -- Right inverse through target time.
    intro φ h p hp x hx
    by_cases hkx : x ∈ core
    · have hb := small (hks ⟨hkx, hx⟩)
      have hag : S p φ =ᶠ[𝓝 x] F p φ :=
        (one x ⟨hkx, hx⟩).mono fun y hy => by unfold S; rw [hy, one_smul]
      exact (op_germ (c.exact_on p hp x hb) hag).trans (c.eq h p x hb)
    · -- Lower or lateral: vanishes near x, by finite speed.
      have he := hc.isClosed.isOpen_compl.eventually_mem hkx
      have hag : S p φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [he] with z hz
        refine vanish h p z (fun y hy hy' => by_contra fun hn => ?_)
        obtain ⟨⟨hy0, _⟩, hy1⟩ := hD y (h.mem hn)
        exact hz ⟨hy0.trans hy, by
          price [norm_sub_norm_le z y, dist_comm z y, dist_eq_norm z y]⟩
      refine ((A p x).lhs_eq_zero hag).trans ?_
      exact Eq.symm (by_contra fun hn => hkx (hDk (h.mem hn)).1)
  · -- Left inverse by Cauchy uniqueness on s.
    intro φ h p hp
    have hz : Z a φ := by
      refine ⟨h.smooth, fun y hy => by_contra fun hn => ?_, fun y hy => by_contra fun hn => ?_⟩
      · price [(hD y (h.mem hn)).1.1]
      · price [(hD y ((h.pd 0).mem hn)).1.1]
    funext x
    rw [unique (test_op h hp) hz (fun y hy => op_germ (c.exact_on p hp y hy) .rfl)]
    by_cases h0 : φ x = 0
    · rw [h0, smul_zero]
    · rw [(one x (hDk (h.mem h0))).self_of_nhds, one_smul]

/-! ## Dilation to standard torus period -/

section Dilation
variable {t : ℝ} {u : Field ι}

def dil (t : ℝ) (u : Field ι) : Field ι := fun x => u (t • x)

def weight (t : ℝ) : Option (Fin 4) → ℝ
  | none => 1
  | some _ => t

def scale (t : ℝ) (c : Coeff ι) : Coeff ι :=
  (c.p, fun k => ((t^2)⁻¹ * weight t k) • c.low k)

lemma smooth_scale : ContDiff ℝ ∞ (scale (ι := ι) t) :=
  contDiff_fst.prodMk (contDiff_pi.mpr fun k =>
    by unfold Coeff.low; fun_prop)

lemma pd_dil (i) (x) :
    pd i (dil t u) x = t • pd i u (t • x) := by
  unfold dil pd
  rw [fderiv_comp_smul]
  rfl

lemma pd_pd_dil (i j) (x) :
    pd i (pd j (dil t u)) x = t^2 • pd i (pd j u) (t • x) := by
  have e : pd j (dil t u) = t • dil t (pd j u) := funext (pd_dil _)
  rw [e, pd_const_smul, Pi.smul_apply, pd_dil, smul_smul, sq]

lemma wp_dil (p : WP) (x) :
    p.acc (dil t u) x = t^2 • p.acc u (t • x) := by
  simp only [WP.acc, WP.vel, pds, List.foldr, smul_add, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_) <;> rw [pd_pd_dil, smul_comm]

lemma jet_dil (x k) :
    jet (dil t u) (pd 0 (dil t u)) x k =
      weight t k • jet u (pd 0 u) (t • x) k := by
  cases k with
  | none => rw [weight, jet_none, jet_none, one_smul]; rfl
  | some i => rw [jet_pd, jet_pd, weight, pd_dil]

lemma acc_dil (ht : 0 < t) (c : Coeff ι) (x) :
    c.acc (dil t u) x = t^2 • (scale t c).acc u (t • x) := by
  rw [Coeff.acc, Coeff.acc, Coeff.vel, Coeff.vel, smul_add]
  refine congrArg₂ (· + ·) (wp_dil c.p x) ?_
  funext i
  simp only [Coeff.lower, jet_dil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, scale, Coeff.low]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc]
  rw [mul_inv_cancel_left₀ (by positivity), mul_left_comm]

/-- Physical operator in terms of normalized operator, using x' = t • x. -/
lemma op_dil (ht : 0 < t) {A B : LinearEq ι}
    (x) (he : B (t • x) = scale t (A x)) :
    op A (dil t u) x = t^2 • op B u (t • x) := by
  rw [op, op, he, acc_dil ht, smul_sub]
  exact congrArg (· - _) (pd_pd_dil 0 0 x)

lemma z_dil {A : LinearEq ι} {f} {a}
    (h : A.SmoothZero (t*a) f u) : Z a (dil t u) := by
  have e (x : X 4) (hx : x 0 = a) : ydata u ((t • x) 0) = 0 := by
    simpa [hx] using h.data
  refine ⟨h.smooth.comp ((contDiff_const (c := t)).smul contDiff_id), fun x hx => ?_, fun x hx => ?_⟩
  · simpa only [ydata, slice, X.cons_tail] using! congrFun (congrArg Prod.fst (e x hx)) (t • x).tail
  · have hz : pd 0 u (t • x) = 0 := by
      simpa only [ydata, slice, X.cons_tail] using! congrFun (congrArg Prod.snd (e x hx)) (t • x).tail
    rw [pd_dil, hz, smul_zero]

end Dilation

section Build
variable {a b M t r : ℝ} {w : X 4 → X 4}
variable {A B : P → LinearEq ι} {U : Set P}

def force (t : ℝ) (w : X 4 → X 4) (φ : Field ι) : Field ι :=
  fun x => (t^2)⁻¹ • φ (w x)

lemma force_bound (ht : 0 < t) (hw : ContDiff ℝ ∞ w) (hp : Torus.Per w) :
    ∃ C > 0, ∀ {φ : Field ι} {m}, CBd 3 φ m →
      ∀ x, JetBound 3 (force t w φ) x (C*m) := by
  obtain ⟨N, hn⟩ := Wrap.per_bound (n := 3) hp (hw.of_le (by decide))
  refine ⟨2^3 * ‖(t^2)⁻¹‖ * ((3 : ℕ).factorial * ((↑(4 : ℕ) : ℝ)^3) * max 1 N ^ 3),
    by rw [Real.norm_of_nonneg (by positivity)]; positivity,
    fun {φ m} h x => ?_⟩
  have hφ := JetBound.of_pds (by decide) (h.cAt (w x)) fun z hz => h.bound z hz _
  exact ((JetBound.const 3 x ((t^2)⁻¹)).smul (hφ.comp (hn x))).mono (by apply le_of_eq; ring)

variable [FiniteDimensional ℝ P]

/-- Construct Core via periodic Cauchy problem. In normalized coordinates x':
smooth periodic coefficients B (modified by scale), and force by composing with
the periodic w. In the ball(s), B is exactly A at corresponding points (for
parameters in U), and w exactly recovers x. -/
lemma build_core (hab : a < b) (ht : 0 < t) (hc : Bornology.IsBounded U)
    (hw : ContDiff ℝ ∞ w) (hp : Torus.Per w)
    (he : ∀ x, ‖x‖ ≤ r → w (t • x) = x)
    (hs : ContDiff ℝ ∞ (Function.uncurry B))
    (hbp : ∀ p, Torus.Per (B p)) (hg : ∀ p x, (B p x).p.Good)
    (hm : ∀ p x, ‖(B p x).p‖ ≤ M)
    (hex : ∀ p ∈ U, ∀ x, ‖x‖ ≤ r → A p x = B p (t • x))
    (D : Set (X 4)) : ∃ B' F, Core A D M a b r U B' F := by
  let C (p) : LinearEq ι := scale t ∘ B p
  have cs : ContDiff ℝ ∞ (Function.uncurry C) := smooth_scale.comp hs
  have cp := fun p => Wrap.slice_per ((hbp p).comp (scale t))
  have cg (p x) : (C p x).p.Good := hg p x
  have fs {φ : Field ι} (h : Test D φ) : ContDiff ℝ ∞ (force t w φ) :=
    (contDiff_const (c := (t^2)⁻¹)).smul (h.smooth.comp hw)
  have fp (φ : Field ι) : ∀ s, Torus.Per (slice (force t w φ) s) :=
    Wrap.slice_per (hp.comp (fun x => (t^2)⁻¹ • φ x))
  have ex (φ) (h : Test D φ) (p) :
      ∃ u, (C p).SmoothZero (t*a) (force t w φ) u := by
    have sm : ContDiff ℝ ∞ (C p) :=
      cs.comp (show ContDiff ℝ ∞ (fun x : X 4 => (p, x)) by fun_prop)
    obtain ⟨u, h1, h2, h3, h4, h5⟩ :=
      LinearEq.exists_smooth_global sm (cp p) (cg p) (fs h) (fp φ)
        contDiff_const contDiff_const (Torus.per_const 0) (Torus.per_const 0) (t*a)
    exact ⟨u, h1, h2, h3, Prod.ext h4 h5⟩
  choose! u hu using ex
  refine ⟨(fun p x => B p (t • x)), (fun p φ => dil t (u φ p)), ?_⟩
  refine ⟨fun p => ⟨?_, fun _ => hg _ _, fun _ => hm _ _⟩, hex, ?_,
    fun h p => z_dil (hu _ h p), ?_, ?_⟩
  · exact hs.comp (show ContDiff ℝ ∞ (fun x : X 4 => (p, t • x)) by fun_prop)
  · intro φ h
    have sm : ContDiff ℝ ∞ (Function.uncurry (u φ)) :=
      LinearEq.smooth_parameter (A := C) (f := fun _ => force t w φ) cs cp cg
        ((fs h).comp contDiff_snd) (fun _ => fp φ) (hu φ h)
    exact sm.comp (show ContDiff ℝ ∞ (fun z : P × X 4 => (z.1, t • z.2)) by fun_prop)
  · intro φ h p x hx
    have e := hu φ h p
    rw [op_dil ht (B := C p) x rfl, op, e.eqn, add_sub_cancel_left,
      force, he x hx, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  · have hab' : t*a < t*b := by price
    obtain ⟨G, hG, hb⟩ := LinearEq.parameter_bound ℝ (A := C) cs cp cg hc.isCompact_closure hab' 0
    obtain ⟨L, hL, hf⟩ := force_bound (ι := ι) ht hw hp
    refine ⟨G*L, by positivity, fun {φ} h {m} hm p hp x hx => ?_⟩
    rw [mul_assoc]
    have hy : (t • x) 0 ∈ Icc (t*a) (t*b) :=
      ⟨mul_le_mul_of_nonneg_left hx.1 ht.le, mul_le_mul_of_nonneg_left hx.2 ht.le⟩
    exact (hb p (subset_closure hp) _ (left_mem_Icc.mpr hab'.le)
      (fs h) (fp φ) (hu φ h p) (fun y _ => hf hm y) _ hy).norm_le

/-- Wrap A to enable this construction, using the tube lemma over twice the ball. -/
lemma build {o : P} (hg : ∀ x, (A o x).p.Good)
    (ha : ∀ x, ∀ᶠ z in 𝓝 (o, x), CAt ⊤ (Function.uncurry A) z ∧
      ∀ i j, (A z.1 z.2).p.c i j = (A z.1 z.2).p.c j i)
    (hab : a < b) (hm : ∀ x, ‖(A o x).p‖ < M) (hr : 0 < r) (D : Set (X 4)) :
    ∃ U B F, IsOpen U ∧ o ∈ U ∧ Core A D M a b r U B F := by
  let t := (2*r)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let K := Metric.closedBall (0 : X 4) t⁻¹
  let s := {z : P × X 4 | CAt ⊤ (Function.uncurry A) z ∧
    (A z.1 z.2).p.Good ∧ ‖(A z.1 z.2).p‖ ≤ M}
  have hs : {o} ×ˢ K ⊆ interior s := by
    rintro ⟨p, x⟩ ⟨rfl : p = o, _⟩
    have lim : Tendsto (fun z : P × X 4 => (A z.1 z.2).p) (𝓝 (p, x)) (𝓝 (A p x).p) := by
      exact (ha x).self_of_nhds.1.continuousAt.fst
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ha x, lim (WP.quad_open.mem_nhds (hg x).2),
      lim.norm (ge_mem_nhds (hm x))] with z hz hg hb
    exact ⟨hz.1, ⟨hz.2, hg⟩, hb⟩
  obtain ⟨u, v, hu, _, hu', hv', huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall ..) isOpen_interior hs
  obtain ⟨δ, hδ, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (hu' (mem_singleton o)))
  obtain ⟨q, hq, _⟩ := Wrap.clamp_zero (E := P) hδ
  obtain ⟨w₀, hw, wp⟩ := Wrap.wave (d := 4) zero_lt_one (one_le_two.trans Real.two_le_pi)
  let w (x) := t⁻¹ • w₀ x
  have ws : ContDiff ℝ ∞ w := (contDiff_const (c := t⁻¹)).smul hw.smooth
  have wper : Torus.Per w := wp.const_smul _
  have we (x) (hx : ‖x‖ ≤ r) : w (t • x) = x := by
    have hh : ‖t • x‖ ≤ 1/2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      calc
        _ ≤ t * r := by price
        _ = _ := by unfold t; field_simp
    rw [show w (t • x) = _ from congrArg (t⁻¹ • ·) (hw.eq _ hh), inv_smul_smul₀ ht.ne']
  let g' (z : P × X 4) := (Wrap.center q o z.1, w z.2)
  have mem (p) (x) : g' (p, x) ∈ s := by
    refine interior_subset (huv ⟨he (hq.c_mem o p), hv' ?_⟩)
    change t⁻¹ • w₀ x ∈ Metric.closedBall _ _
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hw.small x).le
  let B (p : P) := A (Wrap.center q o p) ∘ w
  have smooth : ContDiff ℝ ∞ (Function.uncurry B) := by
    have cg' : ContDiff ℝ ∞ g' :=
      ((hq.c_smooth o).comp contDiff_fst).prodMk (ws.comp contDiff_snd)
    exact contDiff_iff_contDiffAt.mpr fun z => (mem z.1 z.2).1.comp z cg'.contDiffAt
  let U := Metric.ball o (δ/2)
  have ex (p) (hp : p ∈ U) (x) (hx : ‖x‖ ≤ r) : A p x = B p (t • x) := by
    unfold B
    rw [Function.comp_apply, we x hx, hq.c_eq (Metric.mem_ball.mp hp).le]
  obtain ⟨B', F, hc⟩ := build_core hab ht (U := U) Metric.isBounded_ball ws wper we smooth
    (fun p => wper.comp _) (fun p x => (mem p x).2.1) (fun p x => (mem p x).2.2) ex D
  exact ⟨U, B', F, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hδ), hc⟩

end Build

-- end internal

/-- Retarded inverse on tests in a bounded set through time T.
Assumes smoothness and principal symmetry on some neighborhood of the
parameter-o fiber; principal part good and bounded at o. -/
public theorem solve_bdd [FiniteDimensional ℝ P] {A : P → LinearEq ι}
    {o : P} {M : ℝ} (hm : 1 ≤ M) (hg : ∀ x, (A o x).p.Good) (ho : ∀ x, ‖(A o x).p‖ < M)
    (ha : ∀ x, ∀ᶠ z in 𝓝 (o, x), CAt ⊤ (Function.uncurry A) z ∧
      ∀ i j, (A z.1 z.2).p.c i j = (A z.1 z.2).p.c j i)
    {D : Set (X 4)} (hD : Bornology.IsBounded D)
    {T : ℝ} (hT : ∀ x ∈ D, x 0 ≤ T) :
    ∃ K U S, IsCompact K ∧ (∀ x ∈ K, x 0 ≤ T+1) ∧
      IsOpen U ∧ o ∈ U ∧ Valid A T D K U S := /-impl-/ by
  obtain ⟨d, hd, hb⟩ := hD.exists_pos_norm_le
  let a := min T (-d-1)
  have ha' : a < T+1 := by unfold a; price [min_le_left T (-d-1)]
  obtain ⟨L, hL⟩ := exists_gt (3*M*(T+1-a))
  obtain ⟨U, B, F, hU, hmem, c⟩ := build hg ha ha' ho
    (show 0 < d+2*L+1 by price) D
  have ht (x) (hx : x ∈ D) : a+1 ≤ x 0 := by
    unfold a
    price only [hb x hx, norm_le_pi_norm x 0, min_le_right T (-d-1)]
  obtain ⟨K, S, hK, ht', hS⟩ :=
    c.cut hm ha' hL (fun x hx => ⟨⟨ht x hx, hT x hx⟩, hb x hx⟩)
  exact ⟨K, U, S, hK, ht', hU, hmem, hS⟩

/-- Case with constant principal part at o. -/
public theorem solve [FiniteDimensional ℝ P] {A : P → LinearEq ι}
    {o : P} {g : WP} (hg : g.Good) (ho : ∀ x, (A o x).p = g)
    (ha : ∀ x, ∀ᶠ z in 𝓝 (o, x), CAt ⊤ (Function.uncurry A) z ∧
      ∀ i j, (A z.1 z.2).p.c i j = (A z.1 z.2).p.c j i)
    {D : Set (X 4)} (hD : Bornology.IsBounded D)
    {T : ℝ} (hT : ∀ x ∈ D, x 0 ≤ T) :
    ∃ K U S, IsCompact K ∧ (∀ x ∈ K, x 0 ≤ T+1) ∧
      IsOpen U ∧ o ∈ U ∧ Valid A T D K U S := /-impl-/
  solve_bdd (show 1 ≤ ‖g‖ + 1 by simp)
    (fun x => by rw [ho]; exact hg) (fun x => by simp [ho]) ha hD hT

/-- Single test, no parameters: globally good and bounded principal part. -/
public theorem solve_single {A : LinearEq ι} {M : ℝ} (hm : 1 ≤ M)
    (hs : ContDiff ℝ ∞ A) (hg : ∀ x, (A x).p.Good) (hb : ∀ x, ‖(A x).p‖ ≤ M)
    (t : ℝ) {f : Field ι} (hf : Test univ f) :
    ∃ u, Test univ u ∧ (∀ x : X 4, x 0 ≤ t → op A u x = f x) ∧
      (∀ a, (∀ y : X 4, y 0 ≤ a → f y = 0) → ∀ x : X 4, x 0 ≤ a → u x = 0) := /-impl-/ by
  have hd := hf.compact.isBounded
  obtain ⟨d, h⟩ := hd.exists_norm_le
  let T := max d t
  have ht (x) (hx : x ∈ tsupport f) : x 0 ≤ T :=
    (le_abs_self _).trans ((norm_le_pi_norm x 0).trans ((h x hx).trans (le_max_left _ _)))
  obtain ⟨K, U, S, -, -, -, hu, hv⟩ := solve_bdd (A := fun _ : ℝ => A) (o := 0)
    (show 1 ≤ M+1 by price) hg (fun x => (hb x).trans_lt (by simp))
    (fun _ => Eventually.of_forall fun z => ⟨(hs.comp contDiff_snd).contDiffAt, (hg z.2).1⟩)
    hd ht
  have hf' : Test (tsupport f) f := { hf with supp := Subset.rfl }
  exact ⟨S 0 f, { hv.test hf' 0 with supp := subset_univ _ },
    fun x hx => hv.right hf' hu x (hx.trans (le_max_right _ _)),
    fun _ hz x hx => hv.ret hf' _ _ fun y hy => hz y (hy.trans hx)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.TestSolve
