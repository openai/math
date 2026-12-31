module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubePath
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Nonstationary phase

A finite/deterministic estimate, also for weighted difference cubes of parameters.

* `D v`, `Ds v l`: constant-vector directional derivatives; iterates.
* `QJet`: `Box.N` bounds on directional jets; algebra properties.
* `ibp`: integration-by-parts amplitude; identity `integral_ibp`.
* `N_ibp_le`: pointwise-in-space cube norm bound; `norm_ibp_le` without cubes.
* `N_cis_le`: cube norm cost of putting the phase back.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FastInstances FastInstances.Normed
open Ultra Micro Filter Topology

variable {ι : Type} {E F G H : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedAddCommGroup H] [NormedSpace ℝ E]

section
variable [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]
  {x : E} {v : ι → E} {k : ℕ}
  {f g : E → F}

/-- Derivative along a constant vector. -/
def D (v : E) (f : E → F) (x : E) : F := fderiv ℝ f x v

/-- Iterated derivative along a family of vectors. -/
def Ds (v : ι → E) : List ι → (E → F) → E → F
  | [], f => f
  | i::l, f => D (v i) (Ds v l f)

theorem Ds_nil : Ds v [] f = f := rfl
theorem Ds_cons (i : ι) (l) : Ds v (i::l) f = D (v i) (Ds v l f) := rfl

theorem Ds_append (l l') : Ds v (l ++ l') f = Ds v l (Ds v l' f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, Ds_cons, ih, Ds_cons]

theorem Ds_snoc (l) (i : ι) : Ds v (l ++ [i]) f = Ds v l (D (v i) f) :=
  Ds_append _ _

theorem Ds_coord [Fintype ι] [DecidableEq ι] (l : List ι) (f : (ι → ℝ) → F) :
    Ds (fun i => Pi.single i 1) l f = pds l f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [Ds_cons, ih, pds_cons]; rfl

theorem D_congr (h : f =ᶠ[𝓝 x] g) (v) : D v f =ᶠ[𝓝 x] D v g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact DFunLike.congr_fun hy v

theorem Ds_congr (h : f =ᶠ[𝓝 x] g) (v : ι → E) (l) : Ds v l f =ᶠ[𝓝 x] Ds v l g := by
  induction l with
  | nil => exact h
  | cons i l ih => exact D_congr ih _

theorem contDiffAt_D {m n : WithTop ℕ∞} (h : ContDiffAt ℝ n f x) (v : E) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (D v f) x :=
  (h.fderiv_right hm).clm_apply contDiffAt_const
end

section
variable [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]

/-- Quantitative bounds on directional jets in a cube.
`R` is a nonnegative cost per derivative. -/
structure QJet (b : Box) (v : Cu (ι → E)) (k : ℕ) (R : ℝ)
    (x : Cu E) (f : Cu (E → F)) (A : ℝ) : Prop where
  rate : 0 ≤ R
  cd : b.At (ContDiffAt ℝ k f x)
  bound : ∀ l : List ι, l.length ≤ k → b.N (Ds v l f x) ≤ R ^ l.length * A

namespace QJet

variable {b : Box} {v : Cu (ι → E)} {k : ℕ} {x : Cu E} {R A B : ℝ}
  {f g : Cu (E → F)}

theorem value (h : QJet b v k R x f A) : b.N (f x) ≤ A := by
  simpa only [Ds_nil, List.length_nil, pow_zero, one_mul] using h.bound [] (Nat.zero_le _)

theorem nonneg (h : QJet b v k R x f A) : 0 ≤ A :=
  (b.N_nonneg _).trans h.value

theorem mono (h : QJet b v k R x f A) (hAB : A ≤ B) : QJet b v k R x f B :=
  ⟨h.rate, h.cd, fun l hl => (h.bound l hl).trans
    (mul_le_mul_of_nonneg_left hAB (pow_nonneg h.rate _))⟩

theorem of_le (h : QJet b v k R x f A) {m : ℕ} (hm : m ≤ k) : QJet b v m R x f A :=
  ⟨h.rate, fun _ hs => (h.cd hs).of_le (by exact_mod_cast hm), fun l hl => h.bound l (hl.trans hm)⟩

theorem congr (h : QJet b v k R x f A) (hfg : b.At (f =ᶠ[𝓝 x] g)) :
    QJet b v k R x g A :=
  ⟨h.rate, fun _ hs => (h.cd hs).congr_of_eventuallyEq (hfg hs).symm, fun l hl => by
    have he : b.At (Ds v l f x = Ds v l g x) :=
      fun _ hs => (Ds_congr (hfg hs) _ _).eq_of_nhds
    rw [← b.N_congr he]
    exact h.bound l hl⟩

theorem up (h : QJet b v k R x f A) {R' : ℝ} (hl : R ≤ R') :
    QJet b v k R' x f A :=
  ⟨h.rate.trans hl, h.cd, fun l hl' => (h.bound l hl').trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.rate hl _) h.nonneg)⟩

theorem down (h : QJet b v k R x f A) (hR : 1 ≤ R) : QJet b v k 1 x f (R ^ k * A) := by
  refine ⟨zero_le_one, h.cd, fun l hl => ?_⟩
  rw [one_pow, one_mul]
  exact (h.bound l hl).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hl) h.nonneg)

theorem step (h : QJet b v (k+1) R x f A) (i : ι) :
    QJet b v k R x (D (v i) f) (R * A) := by
  refine ⟨h.rate, fun _ hs => contDiffAt_D (h.cd hs) _ (by simp), fun l hl => ?_⟩
  simpa only [Ds_snoc, List.length_append, List.length_singleton, pow_succ, mul_assoc]
    using h.bound (l ++ [i]) (by simpa using hl)

theorem build (hR : 0 ≤ R) (hc : b.At (ContDiffAt ℝ k f x)) (hv : b.N (f x) ≤ A)
    (hs : ∀ m : ℕ, k = m+1 → ∀ i, QJet b v m R x (D (v i) f) (R * A)) :
    QJet b v k R x f A := by
  refine ⟨hR, hc, fun l hl => ?_⟩
  cases l using List.reverseRecOn with
  | nil => simpa only [Ds_nil, List.length_nil, pow_zero, one_mul] using hv
  | append_singleton l i =>
    simp only [Ds_snoc, List.length_append, List.length_singleton, pow_succ, mul_assoc] at hl ⊢
    cases k with
    | zero => omega
    | succ m => exact (hs m rfl i).bound l (by omega)

theorem const (hR : 0 ≤ R) (c : Cu F) : QJet b v k R x (fun _ => c) (b.N c) := by
  induction k using Nat.strong_induction_on generalizing c with
  | h k ih =>
    refine build hR (fun _ _ => contDiffAt_const) le_rfl (fun m hm i => ?_)
    refine ((ih m (by omega) 0).mono ?_).congr ?_
    · rw [Box.N_const, norm_zero]
      exact mul_nonneg hR (b.N_nonneg _)
    · intro _ _
      exact Eventually.of_forall fun _ => by simp [D]

theorem zero (hR : 0 ≤ R) : QJet b v k R x (fun _ => (0 : F)) 0 :=
  (const hR 0).mono (by rw [Box.N_const, norm_zero])

private theorem diff (h : QJet b v (k+1) R x f A) :
    b.At (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) := by
  intro _ hs
  exact ((h.cd hs).eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

theorem add (h : QJet b v k R x f A) (g' : QJet b v k R x g B) :
    QJet b v k R x (fun y => f y + g y) (A + B) := by
  induction k using Nat.strong_induction_on generalizing f g A B with
  | h k ih =>
    refine build h.rate (fun _ hs => (h.cd hs).add (g'.cd hs))
      ((b.N_add_le ..).trans (add_le_add h.value g'.value)) ?_
    rintro m rfl i
    rw [mul_add]
    refine (ih m (by omega) (h.step i) (g'.step i)).congr ?_
    intro _ hs
    filter_upwards [h.diff hs, g'.diff hs] with y h1 h2
    exact (DFunLike.congr_fun (fderiv_fun_add h1 h2) _).symm

theorem sum (hR : 0 ≤ R) {α : Type*} {s : Finset α} {f : Cu (α → E → F)} {A : α → ℝ}
    (h : ∀ i ∈ s, QJet b v k R x (f i) (A i)) :
    QJet b v k R x (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hR
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem clm (h : QJet b v k R x f A) (L : F →L[ℝ] G) {C : ℝ}
    (hC : 0 ≤ C) (hL : ∀ z, ‖L z‖ ≤ C * ‖z‖) :
    QJet b v k R x (fun y => L (f y)) (C * A) := by
  induction k using Nat.strong_induction_on generalizing f A with
  | h k ih =>
    refine build h.rate (fun _ hs => L.contDiff.contDiffAt.comp _ (h.cd hs))
      ((b.N_map_le L hL _).trans (mul_le_mul_of_nonneg_left h.value hC)) ?_
    rintro m rfl i
    rw [mul_left_comm]
    refine (ih m (by omega) (h.step i)).congr ?_
    intro _ hs
    filter_upwards [h.diff hs] with y hy
    exact (DFunLike.congr_fun (L.hasFDerivAt.comp _ hy.hasFDerivAt).fderiv _).symm

theorem neg (h : QJet b v k R x f A) : QJet b v k R x (fun y => - f y) A := by
  have t := h.clm (-ContinuousLinearMap.id ℝ F) zero_le_one (by simp)
  rw [one_mul] at t
  exact t

theorem sub (h : QJet b v k R x f A) (g' : QJet b v k R x g B) :
    QJet b v k R x (fun y => f y - g y) (A + B) := by
  simp only [sub_eq_add_neg]
  exact h.add g'.neg

theorem bilin {g : Cu (E → G)} (h : QJet b v k R x f A) (g' : QJet b v k R x g B)
    (L : F →L[ℝ] G →L[ℝ] H) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ z w, ‖L z w‖ ≤ C * (‖z‖ * ‖w‖)) :
    QJet b v k R x (fun y => L (f y) (g y)) (2^k * (C * (A * B))) := by
  induction k using Nat.strong_induction_on generalizing f g A B with
  | h k ih =>
    refine build h.rate (fun _ hs => (L.contDiff.contDiffAt.comp _ (h.cd hs)).clm_apply
      (g'.cd hs)) ?_ ?_
    · refine (b.N_bilinear_le (f := fun z w => L z w) ⟨by simp, by simp⟩ hC hL ..).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h.value g'.value (b.N_nonneg _) h.nonneg)
        hC).trans ?_
      exact le_mul_of_one_le_left (mul_nonneg hC (mul_nonneg h.nonneg g'.nonneg))
        (one_le_pow₀ (by norm_num))
    · rintro m rfl i
      have hm : m < m+1 := Nat.lt_succ_self m
      have h1 := ih m hm (h.of_le hm.le) (g'.step i)
      have h2 := ih m hm (h.step i) (g'.of_le hm.le)
      refine ((h1.add h2).mono ?_).congr ?_
      · rw [pow_succ]
        exact le_of_eq (by ring)
      · intro _ hs
        filter_upwards [h.diff hs, g'.diff hs] with y hy hy'
        exact (DFunLike.congr_fun (L.fderiv_of_bilinear hy hy') _).symm

variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

theorem smul [NormedSpace K F] [IsScalarTower ℝ K F]
    {f : Cu (E → K)} (h : QJet b v k R x f A) (g' : QJet b v k R x g B) :
    QJet b v k R x (fun y => f y • g y) (2^k * (A * B)) := by
  have t := h.bilin g' (ContinuousLinearMap.lsmul ℝ K) zero_le_one
    (fun z w => by rw [one_mul]; exact norm_smul_le ..)
  rw [one_mul] at t
  exact t

theorem mul {f g : Cu (E → K)} (h : QJet b v k R x f A) (g' : QJet b v k R x g B) :
    QJet b v k R x (fun y => f y * g y) (2^k * (A * B)) :=
  h.smul g'

theorem const_smul [NormedSpace K F] [IsScalarTower ℝ K F]
    (h : QJet b v k R x f A) (c : K) :
    QJet b v k R x (fun y => c • f y) (‖c‖ * A) :=
  h.clm (ContinuousLinearMap.lsmul ℝ K c) (norm_nonneg c) (fun _ => norm_smul_le ..)

/-- Inversion, induction step: take the per-derivative rate R large enough
depending on the order, jet size, and cube norm bound B for the value of
the reciprocal. Then all the weighted jet bounds stay ≤ B (despite two
reciprocal factors appearing on differentiation). This avoids an order-
exponential power of B. -/
theorem inv {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    {f : Cu (E → K)} (h : QJet b v k 1 x f A)
    (hn : b.At (f x ≠ 0)) (hB : b.N ((f x)⁻¹) ≤ B) (hR : 1 ≤ R)
    (hR' : 2^k * 2^k * (A * B) ≤ R) :
    QJet b v k R x (fun y => (f y)⁻¹) B := by
  have hB0 := (b.N_nonneg _).trans hB
  induction k using Nat.strong_induction_on with
  | h k ih =>
    refine build (zero_le_one.trans hR) (fun _ hs => (h.cd hs).inv (hn hs)) hB ?_
    rintro m rfl i
    have hm := Nat.lt_succ_self m
    have hRm : 2^m * 2^m * (A * B) ≤ R := by
      have := h.nonneg
      apply le_trans _ hR'
      gcongr <;> norm_num
    have g := ih m hm (h.of_le hm.le) hRm
    refine (((h.step i).up hR).mul (g.mul g)).neg.mono ?_ |>.congr ?_
    · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hRm hB0)
    · intro _ hs
      filter_upwards [h.diff hs, (h.cd hs).continuousAt.eventually_ne (hn hs)] with y hy hn'
      have ht := DFunLike.congr_fun
        (((hasFDerivAt_inv hn').restrictScalars ℝ).comp _ hy.hasFDerivAt).fderiv (v i)
      change _ = D (v i) f y * (-((f y)^2)⁻¹) at ht
      exact Eq.trans (by rw [sq, mul_inv, mul_neg]) ht.symm

/-- Inversion loss depending on the condition number estimate. -/
def loss (k d : ℕ) (r : ℝ) : ℝ :=
  (1 + 2^k * 2^k * ((1+r)^d * r)) ^ k * (1+r)^d

theorem inv_unit {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    {f : Cu (E → K)} (h : QJet b v k 1 x f A)
    (hB : 0 ≤ B) (hn : b.At (1 ≤ B * ‖f x‖)) :
    QJet b v k 1 x (fun y => (f y)⁻¹) (loss k b.dim (B * A) * B) := by
  have := h.nonneg
  have hR : 1 ≤ 1 + 2^k * 2^k * ((1+B*A)^b.dim * (B*A)) :=
    le_add_of_nonneg_right (by positivity)
  rw [loss, mul_assoc]
  refine (h.inv ?_ ?_ hR ?_).down hR
  · intro _ hs he
    have ht : 1 ≤ B * ‖f x‖ := hn hs
    rw [he, norm_zero, mul_zero] at ht
    exact not_le.mpr zero_lt_one ht
  · refine (b.N_inv_le hB hn).trans ?_
    have hp := b.osc_nonneg (f x)
    gcongr
    exact (b.osc_le_N _).trans h.value
  · rw [show A * (_ * B) = (1+B*A)^b.dim * (B*A) by ring]
    exact le_add_of_nonneg_left zero_le_one

end QJet
end

/-! ## Integration by parts -/

def slopeVec (v : ι → E) (φ : E → ℝ) (x : E) : ι → ℝ := fun i => D (v i) φ x

variable [Fintype ι] [NormedSpace ℂ F]

namespace NSP

def den (v : ι → E) (φ : E → ℝ) (x : E) : ℝ :=
  1 + ∑ i, D (v i) φ x * D (v i) φ x

def base (v : ι → E) (φ : E → ℝ) (a : E → F) (x : E) : F :=
  (den v φ x)⁻¹ • a x

def flux (v : ι → E) (φ : E → ℝ) (a : E → F) (i : ι) (x : E) : F :=
  Complex.I • (D (v i) φ x • base v φ a x)

def step (v : ι → E) (φ : E → ℝ) (a : E → F) (x : E) : F :=
  base v φ a x + ∑ i, D (v i) (flux v φ a i) x

end NSP

open NSP

/-- Iterated transfer of derivatives off the exponential in the integral of
`cis (φ x) • a x`. Preserves support. -/
def ibp (v : ι → E) (φ : E → ℝ) (a : E → F) : ℕ → E → F
  | 0 => a
  | k+1 => step v φ (ibp v φ a k)

namespace NSP

variable {v : ι → E} {φ : E → ℝ} {a : E → F} {k : WithTop ℕ∞}

theorem den_eq (x) : den v φ x = brk (slopeVec v φ x) ^ 2 := by
  rw [brk_sq]
  simp only [den, slopeVec, sq]

theorem den_pos (x) : 0 < den v φ x := by
  rw [den_eq]
  exact pow_pos (brk_pos _) _

theorem tsupport_base : tsupport (base v φ a) ⊆ tsupport a :=
  tsupport_smul_subset_right ..

theorem tsupport_flux (i) : tsupport (flux v φ a i) ⊆ tsupport a :=
  (tsupport_smul_subset_right ..).trans ((tsupport_smul_subset_right ..).trans tsupport_base)

theorem tsupport_step : tsupport (step v φ a) ⊆ tsupport a := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  have h1 : base v φ a x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun z => h (tsupport_base z))
  rw [step, h1, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have ht : tsupport (D (v i) (flux v φ a i)) ⊆ tsupport a :=
    (tsupport_fderiv_apply_subset ..).trans (tsupport_flux i)
  exact image_eq_zero_of_notMem_tsupport (fun z => h (ht z))

theorem cd_base (ha : ContDiff ℝ k a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ (k+1) φ x) :
    ContDiff ℝ k (base v φ a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport a
  · have hd (i) : ContDiffAt ℝ k (D (v i) φ) x := contDiffAt_D (hp x hx) _ le_rfl
    have hg : ContDiffAt ℝ k (den v φ) x :=
      contDiffAt_const.add (.sum fun i _ => (hd i).mul (hd i))
    exact (hg.inv (den_pos _).ne').smul ha.contDiffAt
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun z => hx (tsupport_base z)))

theorem cd_flux (ha : ContDiff ℝ k a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ (k+1) φ x) (i) :
    ContDiff ℝ k (flux v φ a i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport a
  · exact contDiffAt_const.smul ((contDiffAt_D (hp x hx) _ le_rfl).smul
      (cd_base ha hp).contDiffAt)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun z => hx (tsupport_flux i z)))

theorem cd_step (ha : ContDiff ℝ (k+1) a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ (k+1+1) φ x) :
    ContDiff ℝ k (step v φ a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((cd_base ha hp).contDiffAt.of_le le_self_add).add
    (.sum fun i _ => contDiffAt_D (cd_flux ha hp i).contDiffAt _ le_rfl)

private theorem div_eq (ha : ContDiff ℝ 1 a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ (1+1) φ x) (i : ι) (x) :
    D (v i) (fun y => cis (φ y) • flux v φ a i y) x =
      cis (φ x) • (D (v i) (flux v φ a i) x -
        (D (v i) φ x * D (v i) φ x) • base v φ a x) := by
  by_cases hx : x ∈ tsupport a
  · have hc := (hasDerivAt_cis _).hasFDerivAt.comp x
      ((hp x hx).differentiableAt (by simp)).hasFDerivAt
    have hf := ((cd_flux (v := v) ha hp i).differentiable (by simp) x).hasFDerivAt
    refine (DFunLike.congr_fun (hc.smul hf).fderiv (v i)).trans ?_
    change cis (φ x) • D (v i) (flux v φ a i) x +
      (D (v i) φ x • (Complex.I * cis (φ x))) • flux v φ a i x = _
    rw [flux, smul_assoc, ← mul_smul, mul_right_comm, Complex.I_mul_I, neg_one_mul,
      neg_smul, smul_neg, smul_comm _ (cis _), ← mul_smul, smul_sub, sub_eq_add_neg]
  · have hg : ∀ g : E → F, tsupport g ⊆ tsupport a → D (v i) g x = 0 := fun _ hs =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hs (tsupport_fderiv_apply_subset _ _ h))
    have hb : base v φ a x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_base h)
    rw [hg _ ((tsupport_smul_subset_right ..).trans (tsupport_flux i)),
      hg _ (tsupport_flux i), hb, smul_zero, sub_zero, smul_zero]

private theorem residual (ha : ContDiff ℝ 1 a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ (1+1) φ x) (x) :
    cis (φ x) • step v φ a x = cis (φ x) • a x +
      ∑ i, D (v i) (fun y => cis (φ y) • flux v φ a i y) x := by
  simp only [div_eq ha hp]
  rw [step, ← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul, ← smul_add]
  have he : a x = den v φ x • base v φ a x := (smul_inv_smul₀ (den_pos x).ne' _).symm
  rw [he, den, add_smul, one_smul, add_assoc, add_sub_cancel]

theorem cd_cis (ha : ContDiff ℝ k a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ k φ x) :
    ContDiff ℝ k (fun x => cis (φ x) • a x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport a
  · exact (contDiff_cis.contDiffAt.comp _ (hp x hx)).smul ha.contDiffAt
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun z => hx (tsupport_smul_subset_right _ _ z)))

open MeasureTheory
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem integrable_cis [IsFiniteMeasureOnCompacts μ]
    (ha : ContDiff ℝ k a) (hs : HasCompactSupport a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ k φ x) :
    Integrable (fun x => cis (φ x) • a x) μ :=
  (cd_cis ha hp).continuous.integrable_of_hasCompactSupport
    (hs.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right ..))

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

private theorem integral_D (ha : ContDiff ℝ 1 a) (hs : HasCompactSupport a) (v : E) :
    Integrable (D v a) μ ∧ ∫ x, D v a x ∂μ = 0 := by
  have hd : ContDiff ℝ 0 (D v a) := contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_D ha.contDiffAt _ (by simp)
  have hi : Integrable (D v a) μ := hd.continuous.integrable_of_hasCompactSupport
    (hs.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ..))
  refine ⟨hi, ?_⟩
  have ht := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
    (f := fun _ => (1 : ℝ)) (g := a) (v := v) (by simp) (by simp only [one_smul]; exact hi)
    (by simpa using ha.continuous.integrable_of_hasCompactSupport (μ := μ) hs)
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => ha.differentiable (by simp) _)
  simpa [D] using ht

theorem integral_step (ha : ContDiff ℝ 1 a) (hs : HasCompactSupport a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ (1+1) φ x) :
    ∫ x, cis (φ x) • step v φ a x ∂μ = ∫ x, cis (φ x) • a x ∂μ := by
  have ht (i) := integral_D (μ := μ)
    (cd_cis (φ := φ) (cd_flux (v := v) ha hp i)
      (fun x hx => (hp x (tsupport_flux _ hx)).of_le le_self_add))
    (hs.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_smul_subset_right ..).trans (tsupport_flux i))) (v i)
  have hi := integrable_cis (μ := μ) ha hs (fun x hx => (hp x hx).of_le le_self_add)
  simp only [residual ha hp]
  rw [integral_add hi (integrable_finsetSum _ fun i _ => (ht i).1),
    integral_finsetSum _ (fun i _ => (ht i).1), Finset.sum_eq_zero (fun i _ => (ht i).2), add_zero]

end NSP

open MeasureTheory
section

variable {v : ι → E} {φ : E → ℝ} {a : E → F} {n k : ℕ}

theorem ibp_zero : ibp v φ a 0 = a := rfl
theorem ibp_succ : ibp v φ a (n+1) = step v φ (ibp v φ a n) := rfl

theorem tsupport_ibp : tsupport (ibp v φ a n) ⊆ tsupport a := by
  induction n with
  | zero => rw [ibp_zero]
  | succ n ih => rw [ibp_succ]; exact tsupport_step.trans ih

theorem hasCompactSupport_ibp (hs : HasCompactSupport a) : HasCompactSupport (ibp v φ a n) :=
  hs.of_isClosed_subset (isClosed_tsupport _) tsupport_ibp

theorem contDiff_ibp (ha : ContDiff ℝ k a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ (k+1) φ x)
    {m : ℕ} (hn : m + n ≤ k) :
    ContDiff ℝ m (ibp v φ a n) := by
  induction n generalizing m with
  | zero =>
    rw [ibp_zero]
    exact ha.of_le (by exact_mod_cast hn)
  | succ n ih =>
    rw [ibp_succ]
    refine cd_step ?_ (fun x hx => (hp x (tsupport_ibp hx)).of_le ?_)
    · simpa using ih (m := m+1) (by omega)
    · exact add_le_add_left (by exact_mod_cast show m+1 ≤ k by omega) _

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem integrable_ibp [IsFiniteMeasureOnCompacts μ]
    (ha : ContDiff ℝ n a) (hs : HasCompactSupport a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ (n+1) φ x) :
    Integrable (fun x => cis (φ x) • ibp v φ a n x) μ :=
  integrable_cis (contDiff_ibp (m := 0) ha hp (by omega)) (hasCompactSupport_ibp hs)
    (fun x hx => (hp x (tsupport_ibp hx)).of_le (by simp))

theorem integral_ibp [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (ha : ContDiff ℝ n a) (hs : HasCompactSupport a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ (n+1) φ x) :
    ∫ x, cis (φ x) • ibp v φ a n x ∂μ = ∫ x, cis (φ x) • a x ∂μ := by
  induction n with
  | zero => rw [ibp_zero]
  | succ n ih =>
    have hd : ContDiff ℝ 1 (ibp v φ a n) := by
      simpa using contDiff_ibp (m := 1) (n := n) (v := v) ha hp (by omega)
    have hl : (n : WithTop ℕ∞) ≤ ↑(n+1 : ℕ) := by exact_mod_cast n.le_succ
    rw [ibp_succ]
    refine (integral_step hd (hasCompactSupport_ibp hs) ?_).trans
      (ih (ha.of_le hl) fun x hx => (hp x hx).of_le (add_le_add_left hl _))
    exact fun x hx => (hp x (tsupport_ibp hx)).of_le (add_le_add_left
      (by exact_mod_cast Nat.succ_pos n) _)

end

/-! ## Estimate -/

namespace NSP

def denCost (n k : ℕ) (C : ℝ) : ℝ :=
  1 + n * (2 ^ k * (C * C))

def invCost (n k d : ℕ) (C : ℝ) : ℝ :=
  QJet.loss k d (C^2 * denCost n k C) * C^2

def stepCost (n k d : ℕ) (C : ℝ) : ℝ :=
  (1 + n * (2 ^ k * C)) * (2 ^ k * invCost n k d C)

variable {b : Box} {v : Cu (ι → E)} {φ : Cu (E → ℝ)} {a : Cu (E → F)}
  {x : Cu E} {k m : ℕ} {A W C : ℝ}

theorem q_den (hW : 1 ≤ W) (hp : ∀ i, QJet b v k 1 x (D (v i) φ) (C * W)) :
    QJet b v k 1 x (den v φ) (denCost (Fintype.card ι) k C * W^2) := by
  have ht := QJet.sum (s := Finset.univ) zero_le_one (fun i _ => (hp i).mul (hp i))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  refine ((QJet.const zero_le_one 1).add ht).mono ?_
  rw [Box.N_const, norm_one, denCost, add_mul, one_mul]
  exact add_le_add (one_le_pow₀ hW) (le_of_eq (by ring))

theorem q_inv (hW : 1 ≤ W) (hp : ∀ i, QJet b v k 1 x (D (v i) φ) (C * W))
    (hl : b.At (W ≤ C * brk (slopeVec v φ x))) :
    QJet b v k 1 x (fun y => (den v φ y)⁻¹)
      (invCost (Fintype.card ι) k b.dim C / W^2) := by
  have hw : 0 < W := zero_lt_one.trans_le hW
  refine ((q_den hW hp).inv_unit (B := C^2 / W^2) (by positivity) ?_).mono ?_
  · intro _ hs
    beta_reduce
    rw [den_eq, Real.norm_of_nonneg (sq_nonneg _), div_mul_eq_mul_div, ← mul_pow,
      one_le_div (by positivity)]
    exact pow_le_pow_left₀ hw.le (hl hs) _
  · rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hw.ne'),
      ← mul_div_assoc, invCost]

omit [Fintype ι] in
private theorem q_scale {f : Cu (E → ℝ)} {B : ℝ}
    (hf : QJet b v m 1 x f B) (ha : QJet b v m 1 x a A) (hm : m ≤ k) :
    QJet b v m 1 x (fun y => f y • a y) (2^k * (B * A)) :=
  (hf.smul ha).mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm)
    (mul_nonneg hf.nonneg ha.nonneg))

theorem q_step (hW : 1 ≤ W) (hp : ∀ i, QJet b v k 1 x (D (v i) φ) (C * W))
    (hl : b.At (W ≤ C * brk (slopeVec v φ x)))
    (ha : QJet b v (m+1) 1 x a A) (hm : m + 1 ≤ k) :
    QJet b v m 1 x (step v φ a) (stepCost (Fintype.card ι) k b.dim C * A / W) := by
  let B := 2^k * (invCost (Fintype.card ι) k b.dim C / W^2 * A)
  have hb : QJet b v (m+1) 1 x (base v φ a) B :=
    q_scale ((q_inv hW hp hl).of_le hm) ha hm
  have hf (i) : QJet b v (m+1) 1 x (flux v φ a i) (2^k * (C * W * B)) :=
    ((q_scale ((hp i).of_le hm) hb hm).const_smul Complex.I).mono
      (by rw [Complex.norm_I, one_mul])
  have ht := QJet.sum (s := Finset.univ) zero_le_one (fun i _ => (hf i).step i)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  refine ((hb.of_le (Nat.le_succ m)).add ht).mono ?_
  refine (add_le_add_left (le_mul_of_one_le_left hb.nonneg hW) _).trans (le_of_eq ?_)
  rw [stepCost]
  unfold B
  have hw : 0 < W := zero_lt_one.trans_le hW
  conv_rhs => rw [← mul_div_mul_right _ W hw.ne']
  ring

end NSP

section

variable {b : Box} {v : Cu (ι → E)} {φ : Cu (E → ℝ)} {a : Cu (E → F)}
  {x : Cu E} {k m n : ℕ} {A W C : ℝ}

theorem QJet.ibp (ha : QJet b v k 1 x a A)
    (hW : 1 ≤ W) (hp : ∀ i, QJet b v k 1 x (D (v i) φ) (C * W))
    (hl : b.At (W ≤ C * brk (slopeVec v φ x))) (hm : m + n ≤ k) :
    QJet b v m 1 x (SP.ibp v φ a n) (stepCost (Fintype.card ι) k b.dim C ^ n * A / W ^ n) := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, div_one]
    exact ha.of_le hm
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ, ← div_div, mul_div_assoc]
    exact q_step hW hp hl (ih (m := m+1) (by omega)) (by omega)

/-- If through order k, amplitude jets cost A and slope components and
their jets cost CW in cube norm, while at each vertex the slope bracket
is at least W/C (C positive), then after k transfers the new amplitude
costs a multiple of A divided by W^k. No neighborhood bounds required.
All derivatives are along the given finite family of constant vector fields;
even these fields and the evaluation point x can vary across the cube. -/
theorem N_ibp_le (ha : QJet b v k 1 x a A)
    (hW : 1 ≤ W) (hp : ∀ i, QJet b v k 1 x (D (v i) φ) (C * W))
    (hl : b.At (W ≤ C * brk (slopeVec v φ x))) :
    b.N (ibp v φ a k x) ≤ stepCost (Fintype.card ι) k b.dim C ^ k * A / W ^ k :=
  (ha.ibp (m := 0) hW hp hl (by omega)).value

end

theorem norm_ibp_le {v : ι → E} {φ : E → ℝ} {a : E → F} {x : E} {k : ℕ} {A W C : ℝ}
    (ha : ContDiffAt ℝ k a x) (hp : ContDiffAt ℝ (k+1) φ x)
    (hA : ∀ l : List ι, l.length ≤ k → ‖Ds v l a x‖ ≤ A)
    (hP : ∀ i (l : List ι), l.length ≤ k → ‖Ds v l (D (v i) φ) x‖ ≤ C * W)
    (hW : 1 ≤ W) (hl : W ≤ C * brk (slopeVec v φ x)) :
    ‖ibp v φ a k x‖ ≤ stepCost (Fintype.card ι) k 0 C ^ k * A / W ^ k := by
  have ha' : QJet (Box.unit ∅) v k 1 x a A :=
    ⟨zero_le_one, fun _ _ => ha, fun l hl => by rw [Box.N_const, one_pow, one_mul]; exact hA l hl⟩
  have hp' (i) : QJet (Box.unit ∅) v k 1 x (D (v i) φ) (C * W) :=
    ⟨zero_le_one, fun _ _ => contDiffAt_D hp _ le_rfl, fun l hl => by
      rw [Box.N_const, one_pow, one_mul]
      exact hP i l hl⟩
  rw [← Box.N_const (Box.unit ∅)]
  exact N_ibp_le ha' hW hp' (fun _ _ => hl)

/-! ## Returning to the original integrand -/

private theorem cis_mvt (b : Box) (x y : Cu ℝ) {A : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, b.N (cis (x + t * y)) ≤ A) :
    b.N (cis (x+y) - cis x) ≤ b.N y * A := by
  let f : Cu (ℝ → ℂ) := fun t => cis (x + t * y)
  let f' : Cu (ℝ → ℂ) := fun t => y • (Complex.I • f t)
  have hd (t : ℝ) : b.At (HasDerivAt f (f' t) t) := by
    intro _ _
    exact (hasDerivAt_cis _).scomp t (by
      simpa using ((hasDerivAt_id' t).mul_const y).const_add x)
  have hb (t : ℝ) : HasDerivAt (fun t => t * (b.N y * A)) (b.N y * A) t := by
    simpa using (hasDerivAt_id' t).mul_const (b.N y * A)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, b.N (f' t) ≤ b.N y * A := by
    intro t ht
    refine (b.N_smul_le y (Complex.I • f t)).trans ?_
    rw [Box.N_const_smul, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left (h t ht) (b.N_nonneg y)
  simpa only [f, one_mul, zero_mul, add_zero, sub_zero] using
    b.N_sub_le_of_deriv (f := f) (f' := f') zero_le_one
      (fun t _ _ hs => (hd t hs).hasDerivWithinAt)
      (fun t _ => (hb t).hasDerivWithinAt) hg

private theorem N_cis_aux (d : ℕ) {A : ℝ} (hA : 0 ≤ A) (b : Box) (x : Cu ℝ)
    (hd : b.dim ≤ d) (hx : b.osc x ≤ A) :
    b.N (cis x) ≤ (1 + A)^d := by
  induction d using Nat.strong_induction_on generalizing b x with
  | h d ih =>
    rcases Finset.eq_empty_or_nonempty b.axes with he | ⟨i, hi⟩
    · rw [Box.N_empty _ he]
      change ‖cis (vertex ∅ x)‖ ≤ _
      rw [norm_cis]
      exact one_le_pow₀ (le_add_of_nonneg_right hA)
    let c := b.erase i
    have hc : c.dim < d := (b.dim_erase_lt hi).trans_le hd
    cases d with
    | zero => omega
    | succ d =>
      let y : Cu ℝ := cshift {i} x - x
      have hxy : c.osc x + c.N y / b.len i ≤ A := (b.osc_peel hi x).symm.trans_le hx
      have h1 : c.osc x ≤ A :=
        (le_add_of_nonneg_right (div_nonneg (c.N_nonneg y) (b.pos i).le)).trans hxy
      have h2 : c.N y / b.len i ≤ A :=
        (le_add_of_nonneg_left (c.osc_nonneg x)).trans hxy
      have h3 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : c.osc (x + t • y) ≤ A := by
        refine (c.osc_add_le ..).trans ((add_le_add le_rfl ?_).trans hxy)
        rw [Box.osc_const_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (c.osc_nonneg _) ht.2).trans
          ((c.osc_le_N _).trans (le_div_self (c.N_nonneg _) (b.pos _) (b.le_one _)))
      specialize ih d (Nat.lt_succ_self d) c
      have h4 := cis_mvt c x y (fun t ht => ih _ (Nat.le_of_lt_succ hc) (h3 t ht))
      simp only [y, add_sub_cancel] at h4
      rw [b.N_peel hi, pow_succ', add_mul, one_mul]
      refine add_le_add (ih x (Nat.le_of_lt_succ hc) h1) ?_
      refine (div_le_div_of_nonneg_right h4 (b.pos i).le).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem N_cis_le (b : Box) (x : Cu ℝ) : b.N (cis x) ≤ (1 + b.osc x)^b.dim :=
  N_cis_aux _ (b.osc_nonneg x) b x le_rfl le_rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP
