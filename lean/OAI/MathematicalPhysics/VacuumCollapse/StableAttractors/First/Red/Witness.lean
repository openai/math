module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.ReductionAnchor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorDensity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

-- internal

/-!
# Witness applications

* `cap_witness`: construct an explicit conformal profile for [V] C5.5.
* `solve_div₂` and `solve_probe`: with one witness point in a connected
  open set, solve the divergence equation with compact support; see
  Second E for the application.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

open scoped EO Est

open Filter Topology MeasureTheory

-- begin internal

/-!
## Conformal cap curvature witness

We realize a triangular matrix as the gradients of the first four successive
waves of a homogeneous function germ. This suffices, by linearizing a conformal
variation of flat space and using the scalar curvature as first witness.

To realize column `j` (counting from one), use the germ `(u/v)^j` for opposite null
coordinates. Taking a sum or difference under `u ↔ v` selects the gradient direction
(time or space respectively). The waves past the jth vanish. We cut off outside the
germ and exponentiate for positivity.
-/

namespace CapProfile
open scoped PD

open scoped Accelerate
open Finset

local notation "I" => (Fin 4)
local notation "e" => (X.cons 1 0 : X 4)
local notation "B" => (box (fun _ => mink 3))

lemma box_eq (f : X 4 → ℝ) (x : X 4) :
    B f x = ∑ j : I, (if j = 0 then (-1 : ℝ) else 1) * pd j (pd j f) x := by
  simp only [box, Mat.trace, mink_inv]
  simp [hess, christ, mink, ite_mul]

/-- Local wave tower, homogeneous base. -/
def Realizes (s : ℕ → X 4) : Prop :=
  ∃ w : ℕ → X 4 → ℝ,
    (∀ x (t : ℝ), 0 < t → w 0 (t • x) = w 0 x) ∧
    (∀ k, ∀ᶠ x in 𝓝 e, CAt ⊤ (w k) x ∧ B (w k) x = w (k+1) x) ∧
    (∀ k (j : I), pd j (w k) e = s k j)

lemma Realizes.add {s t : ℕ → X 4} (hs : Realizes s) (ht : Realizes t) :
    Realizes (s+t) := by
  obtain ⟨w, w0, hw, dw⟩ := hs
  obtain ⟨v, v0, hv, dv⟩ := ht
  refine ⟨fun k x => w k x + v k x, by simp +contextual [w0, v0], ?_, ?_⟩
  · intro k
    filter_upwards [hw k, hv k] with x ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨by est, ?_⟩
    rw [← ha, ← hb, box_eq, box_eq, box_eq]
    pdiff
    simp only [mul_add, sum_add_distrib]
  · intro k j
    have := (hw k).self_of_nhds.1
    have := (hv k).self_of_nhds.1
    pdiff
    simp [dw, dv]

section

variable (i : I)

def u (d : ℝ) (x : X 4) := x 0 + d * x i

def du (d : ℝ) (j : I) : ℝ := (if j = 0 then 1 else 0) + (if j = i then d else 0)

def z (d : ℝ) (p : ℤ) (x : X 4) := u i d x ^ p

variable {x : X 4}

@[local est] lemma u_c {d : ℝ} : CAt ⊤ (u i d) x := by unfold u; est

lemma z_c {d : ℝ} {p : ℤ} (hx : u i d x ≠ 0) : CAt ⊤ (z i d p) x := by
  unfold z
  cases p with
  | ofNat p => simpa [Int.ofNat_eq_natCast] using! (u_c i (d := d) (x := x)).pow p
  | negSucc p =>
    simpa [zpow_negSucc] using! ((u_c i).pow (p+1)).inv (pow_ne_zero _ hx)

lemma z_pd {d : ℝ} (hx : u i d x ≠ 0) (p : ℤ) (j : I) :
    pd j (z i d p) x = p * z i d (p-1) x * du i d j := by
  have h : pd j (u i d) x = du i d j := by
    unfold u du
    pdiff
    simp [eq_comm]
  simpa only [h] using!
    pd_scalar j (a := u i d) (hasDerivAt_zpow p _ (.inl hx)) ((u_c i).diff le_top)

/-- A mode, written in the two null coordinates. -/
def m (c : ℝ) (p q : ℤ) (x : X 4) := c * (z i 1 p x * z i (-1) q x)

def Good (x : X 4) := u i 1 x ≠ 0 ∧ u i (-1) x ≠ 0

variable {i}

lemma Good.ev (h : Good i x) : ∀ᶠ y in 𝓝 x, Good i y :=
  ((u_c i).continuousAt.eventually_ne h.1).and ((u_c i).continuousAt.eventually_ne h.2)

@[local est] lemma Good.c (h : Good i x) (c : ℝ) (p q : ℤ) :
    CAt ⊤ (m i c p q) x := (CAt.const _).mul ((z_c i h.1).mul (z_c i h.2))

lemma Good.pd' (h : Good i x) (c : ℝ) (p q : ℤ) (j : I) :
    pd j (m i c p q) x =
      (p * du i 1 j) * m i c (p-1) q x +
      (q * du i (-1) j) * m i c p (q-1) x := by
  have := z_c i (p := p) h.1
  have := z_c i (p := q) h.2
  unfold m
  pdiff
  rw [z_pd i h.1, z_pd i h.2]
  ring

lemma Good.box' (h : Good i x) (hi : i ≠ 0) (c : ℝ) (p q : ℤ) :
    B (m i c p q) x = m i (-4 * p * q * c) (p-1) (q-1) x := by
  have he (j : I) : pd j (m i c p q) =ᶠ[𝓝 x] (fun y =>
      (p * du i 1 j) * m i c (p-1) q y + (q * du i (-1) j) * m i c p (q-1) y) :=
    h.ev.mono fun _ hy => hy.pd' _ _ _ _
  rw [box_eq, ← add_sum_erase _ _ (mem_univ (0 : I)),
    sum_eq_single_of_mem i (by simp [hi])]
  · rw [pd_congr _ (he 0), pd_congr _ (he i)]
    pdiff
    simp only [h.pd', du, hi, Ne.symm hi, ↓reduceIte, Int.cast_sub, Int.cast_one]
    unfold m
    ring
  · intro j hj hj'
    rw [pd_congr _ (he j)]
    simp [du, hj', (mem_erase.mp hj).1]

def coef (n : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 4 * (n ^ 2 - k ^ 2) * coef n k

lemma coef_neg (n : ℝ) (k : ℕ) : coef (-n) k = coef n k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [coef, ih]

lemma mode (hi : i ≠ 0) (c : ℝ) (n : ℤ) :
    Realizes fun k j => coef n k * c *
      ((if j = 0 then -(2 : ℝ) * k else 0) + (if j = i then (2 : ℝ) * n else 0)) := by
  have ei : e i = 0 := by
    cases i using Fin.cases with
    | zero => contradiction
    | succ j => simp
  have ue (d : ℝ) : u i d e = 1 := by simp [u, ei]
  have good : Good i e := by simp [Good, ue]
  refine ⟨fun k => m i (coef n k * c) (n-k) (-n-k), ?_, ?_, ?_⟩
  · intro x t ht
    have us (d : ℝ) : u i d (t • x) = t * u i d x := by
      simp only [u, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [m, z, us, mul_zpow, Nat.cast_zero, sub_zero]
    rw [mul_mul_mul_comm (t ^ n), ← zpow_add₀ ht.ne']
    simp
  · intro k
    filter_upwards [good.ev] with y hy
    refine ⟨hy.c _ _ _, ?_⟩
    rw [hy.box' hi, coef]
    congr 1 <;> push_cast <;> ring
  · intro k j
    dsimp only
    rw [good.pd']
    simp only [m, z, ue, one_zpow, du]
    push_cast
    split_ifs <;> ring

end

/-! Triangular matrix from columns. -/

def slope (k : ℕ) (j : I) : ℝ :=
  coef (j.val+1) k * (4 * if j = 0 then (k : ℝ) else (j.val : ℝ) + 1)

lemma oneCol (i : I) : Realizes fun k j => if j = i then slope k i else 0 := by
  by_cases h : i = 0
  · subst i
    have h1 : (1 : I) ≠ 0 := by decide
    convert (mode h1 (-1) 1).add (mode h1 (-1) (-1)) using 1
    funext k j
    simp only [Pi.add_apply, slope, Fin.val_zero, Nat.cast_zero, zero_add,
      Int.cast_neg, Int.cast_one, coef_neg]
    split_ifs <;> ring
  convert (mode h 1 (i.val+1)).add (mode h (-1) (-(i.val+1))) using 1
  funext k j
  simp only [Pi.add_apply, slope, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast,
    coef_neg, ite_eq_right h]
  split_ifs <;> ring

lemma slope_realizes : Realizes slope := by
  convert (((oneCol 0).add (oneCol 1)).add (oneCol 2)).add (oneCol 3) using 1
  funext k j
  fin_cases j <;> simp

lemma coef_zero {n k : ℕ} (h : n < k) : coef n k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [coef]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · rw [ih h, mul_zero]
    · simp

lemma coef_pos {n k : ℕ} (h : k ≤ n) : 0 < coef n k := by
  induction k with
  | zero => rw [coef]; positivity
  | succ k ih =>
    rw [coef]
    have hk : (k : ℝ) < n := by exact_mod_cast h
    exact mul_pos (mul_pos (by norm_num)
      (sub_pos.mpr (by gcongr))) (ih (by omega))

def minor : Mat 4 := fun a j => -3 * slope (a.val+1) j

lemma minor_det : minor.det ≠ 0 := by
  rw [Mat.det, Matrix.det_of_isUpperTriangular]
  · refine prod_ne_zero_iff.mpr fun a _ => ?_
    change minor a a ≠ 0
    rw [minor, slope, ← Nat.cast_add_one]
    have := coef_pos (k := a.val+1) le_rfl
    exact mul_ne_zero (by norm_num) (by split_ifs <;> positivity)
  · intro a j h
    change minor a j = 0
    rw [minor, slope, ← Nat.cast_add_one,
      coef_zero (show j.val+1 < a.val+1 from Nat.succ_lt_succ h), zero_mul, mul_zero]

lemma len_e : len e = 1 := by
  simp [len, Fin.sum_univ_succ]

lemma e_ne : e ≠ 0 := len_pos.mp (by rw [len_e]; norm_num)

lemma cutoff {f : X 4 → ℝ}
    (hf : ∀ᶠ x in 𝓝 e, CAt ⊤ f x)
    (h0 : ∀ x (t : ℝ), 0 < t → f (t • x) = f x) :
    ∃ φ : X 4 → ℝ, (∀ x, x ≠ 0 → CAt ⊤ φ x) ∧
      (∀ x (t : ℝ), 0 < t → φ (t • x) = φ x) ∧
      (∀ x, x 0 ≤ 5 * len x.tail → φ x = 0) ∧ φ =ᶠ[𝓝 e] f := by
  have hcone : ∀ᶠ x in 𝓝 e, 5 * len x.tail < x 0 :=
    (isOpen_lt (by fun_prop) (continuous_apply _)).mem_nhds
      (show 5 * len (e).tail < e 0 by simp)
  obtain ⟨b, hsub⟩ := Bridge.exists_bump (hf.and hcone)
  let F (x : X 4) := b x * f x
  have hs : ∀ x ∈ tsupport (b : X 4 → ℝ), CAt ⊤ f x ∧ 5 * len x.tail < x 0 := by
    rw [b.tsupport_eq]
    exact fun _ h => hsub h
  have hF (x : X 4) : CAt ⊤ F x := by
    by_cases h : x ∈ tsupport (b : X 4 → ℝ)
    · exact b.contDiffAt.mul (hs _ h).1
    refine (CAt.const 0).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [F, hy]
  let N (x : X 4) := (len x)⁻¹ • x
  have hN (x) (hx : x ≠ 0) : CAt ⊤ N x := by unfold N; est; positivity
  refine ⟨fun x => F (N x), fun x h => (hF _).chain (hN x h), ?_, ?_, ?_⟩
  · intro x t ht
    simp [N, abs_of_pos ht, smul_smul, ht.ne']
  · intro x h
    have hx : 0 ≤ (len x)⁻¹ := by positivity
    have hy : N x 0 ≤ 5 * len (N x).tail := by
      simp only [N, Pi.smul_apply, smul_eq_mul, X.tail_smul, len_smul, abs_of_nonneg hx]
      rw [mul_left_comm 5]
      gcongr
    have hb : b (N x) = 0 := by
      by_contra hn
      exact hy.not_gt (hs _ (subset_tsupport _ hn)).2
    simp [F, hb]
  · have ht : Tendsto N (𝓝 e) (𝓝 e) := by
      simpa [ContinuousAt, N, len_e] using! (hN e e_ne).continuousAt
    filter_upwards [ht.eventually b.eventuallyEq_one, eventually_ne_nhds e_ne] with x hb hx
    simp only [F, hb, Pi.one_apply, one_mul]
    exact h0 _ _ (by positivity)

/-! Linearization at flat space (at `t=0` the witness derivatives vanish). -/

local notation "η" => (fun _ : X 4 => mink 3)

lemma det_ne : (mink 3).det ≠ 0 := by simp [mink_det]

lemma jac_zero : witJac false η e = 0 := by
  have he : witScalars false η = fun _ => witScalars false η e := by
    funext x
    have z (y : X 4) := (witScalars_jet false).lift_tape (x := y) (CAt.const (mink 3)) det_ne
    rw [← z x, ← z e]
    congr 1
    funext w
    change pds w.val η x = pds w.val η e
    by_cases h : w.val = []
    · rw [h]; rfl
    · simp only [pds_const_of_ne_nil _ h]
  unfold witJac
  rw [he]
  funext i j
  simp [jac]

def conf (f : X 4 → ℝ) (t : ℝ) (x : X 4) := Real.exp (t * f x) • mink 3

lemma conf0 (f : X 4 → ℝ) : conf f 0 = η := by funext x; simp [conf]

lemma pd_conf (f : X 4 → ℝ) (x : X 4) :
    pd () (fun t => conf f t x) 0 = f x • mink 3 := by
  unfold conf
  pdiff
  simp

lemma det_conf (f : X 4 → ℝ) (t : ℝ) : (conf f t e).det ≠ 0 := by
  rw [conf, Mat.det_smul]
  exact mul_ne_zero (by positivity) det_ne

lemma entry_deriv {w : ℕ → X 4 → ℝ}
    (hw : ∀ k, ∀ᶠ x in 𝓝 e, CAt ⊤ (w k) x ∧ B (w k) x = w (k+1) x)
    (dw : ∀ k (j : I), pd j (w k) e = slope k j)
    (a j : I) :
    HasDerivAt (fun t => witJac false (conf (w 0) t) e a.castSucc j) (minor a j) 0 := by
  have rw0 := (hw 0).self_of_nhds.1
  have hc : CAt 12 (Function.uncurry (conf (w 0))) (0, e) := by
    unfold Function.uncurry conf; est
  let J (t : ℝ) := witJac false (conf (w 0) t) e
  have hj : CAt 1 J 0 :=
    ((witJac_jet false).cAt_family (k := 1) hc (det_conf _ _)).chain
      (f := fun t => (t, e)) (by est)
  have h1 : CAt 1 (fun t => J t a.castSucc j) 0 := by est
  suffices pd () (fun t => J t a.castSucc j) 0 = minor a j by
    rw [← this, pd_real]
    exact h1.diff1.hasDerivAt
  have tower (k : ℕ) : B^[k] (w 0) =ᶠ[𝓝 e] w k := by
    induction k with
    | zero => exact EventuallyEq.refl ..
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      filter_upwards [ih.eventuallyEq_nhds, hw k] with x hx hx'
      rw [box_congr .rfl hx, hx'.2]
  unfold J
  rw [pd_witJac false hc (det_conf _ _), conf0]
  simp only [pd_conf]
  let v := linWit false η (fun x => w 0 x • mink 3)
  have hv : CAt 1 v e :=
    linWit_cAt false (CAt.const _) det_ne (by est)
  have he : (fun x => v x a.castSucc) =ᶠ[𝓝 e] fun x => -3 * w (a.val+1) x := by
    filter_upwards [hw 0, tower (a.val+1)] with x hx hx'
    unfold v
    rw [linWit_flat (temporal_mink 3).isMetric (hx.1.lower le_top), Fin.val_castSucc, hx']
  change pd j v e a.castSucc = _
  rw [← pd_apply j hv.diff1, pd_congr j he]
  have := (hw (a.val+1)).self_of_nhds.1
  pdiff
  simp [dw, minor]

lemma rank {J : ℝ → Mat 5 4} (h0 : J 0 = 0)
    (h : ∀ a j : I, HasDerivAt (fun t => J t a.castSucc j) (minor a j) 0) :
    ∃ t L, Mat.mm L (J t) = Mat.one 4 := by
  let P (t : ℝ) : Mat 4 5 := fun a b => if b = a.castSucc then t⁻¹ else 0
  let H (t : ℝ) := (P t).mm (J t)
  have ht : Tendsto H (𝓝[≠] 0) (𝓝 minor) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun j => ?_
    simpa [h0, H, P, Mat.mm, dotProduct, ite_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (h a j)
  have hd := Mat.continuous_det.continuousAt.eventually_ne minor_det
  obtain ⟨t, ht⟩ := (ht.eventually hd).exists
  refine ⟨t, (H t).inv.mm (P t), ?_⟩
  rw [Mat.mm_assoc]
  exact Mat.inv_mm_self ht

end CapProfile

-- end internal

/-- A conformally flat cap with a curvature witness at the positive pole. -/
public theorem cap_witness :
    ∃ f : X 4 → ℝ,
      (∀ x, x ≠ 0 → CAt ⊤ f x) ∧
      (∀ x (t : ℝ), 0 < t → f (t • x) = f x) ∧
      (∀ x, x 0 ≤ 5 * len x.tail → f x = 1) ∧
      (∀ x, 0 < f x) ∧
      (∀ g, (∀ᶠ x in 𝓝 (X.cons 1 0), g x = f x • mink 3) →
        HasWit false g (X.cons 1 0)) := /-impl-/ open CapProfile in by
  obtain ⟨w, w0, hw, dw⟩ := slope_realizes
  obtain ⟨t, L, hL⟩ := rank (J := fun t => witJac false (conf (w 0) t) (X.cons 1 0))
    (by rw [conf0, jac_zero]) (entry_deriv hw dw)
  obtain ⟨φ, hφ, h0, hc, he⟩ := cutoff ((hw 0).mono fun _ h => h.1) w0
  refine ⟨fun x => Real.exp (t * φ x), ?_, ?_, ?_, fun _ => Real.exp_pos _, ?_⟩
  · intro x hx
    have := hφ x hx
    est
  · simp +contextual [h0]
  · simp +contextual [hc]
  · intro g hg
    have eq : g =ᶠ[𝓝 (X.cons 1 0)] conf (w 0) t := by
      filter_upwards [hg, he] with x hx hx'
      rw [hx, hx', conf]
    have hr : CAt 11 (conf (w 0) t) (X.cons 1 0) := by
      have := (hw 0).self_of_nhds.1
      unfold conf
      est
    have hd : (g (X.cons 1 0)).det ≠ 0 := eq.eq_of_nhds.symm ▸ det_conf _ _
    refine ⟨L, ?_⟩
    rw [← (witJac_jet false).lift_tape (hr.congr eq) hd, tape_congr eq,
      (witJac_jet false).lift_tape hr (det_conf _ _)]
    exact hL

/-!
## Local stress solver

On a connected open set with a witness point we can solve the divergence
equation with compact support there.

* `seed`: by the differential operator from `Bridge`, we have solvability
  for forces supported near the point, with loss of 10 derivatives.
* `spread`: within a ball, solvability near one point gives solvability
  near any other, with just one derivative loss. Use a `Leg` to push the
  force; the residual force is very smooth.
* Propagate, then partition the force (`glue`).
* `solve_div₂`: undo the density change. `solve_probe`: adjoint identity.
-/

-- begin internal

namespace Bridge

open scoped Accelerate
open Metric

variable {n : ℕ∞} {a x : Pt}

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Pt} {f : Pt → F}

structure Box (n : ℕ∞) (U : Set Pt) (f : Pt → F) : Prop where
  reg : ∀ x, CAt n f x
  cpt : IsCompact (tsupport f)
  sub : tsupport f ⊆ U

theorem box_make {K : Set Pt} (hK : IsCompact K) (hsub : K ⊆ U)
    (hr : ∀ x ∈ K, CAt n f x) (hz : ∀ x, x ∉ K → f x = 0) :
    Box n U f := by
  have hs : tsupport f ⊆ K :=
    closure_minimal (fun x hx => by_contra fun h => hx (hz x h)) hK.isClosed
  refine ⟨fun x => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hsub⟩
  by_cases hx : x ∈ K
  · exact hr x hx
  · exact CAt.congr (by est) (off_support hK hz hx)

theorem Box.contDiff (hf : Box n U f) : ContDiff ℝ (n : WithTop ℕ∞) f :=
  contDiff_iff_contDiffAt.mpr hf.reg

end

namespace Propagate

variable {g : Pt → Ten} {U : Set Pt}

def Solve (n : ℕ∞) (g : Pt → Ten) (U : Set Pt) (f : Pt → Pt) : Prop :=
  ∃ T, Box n U T ∧ ∀ x, Bears (christ g) T x (f x)

theorem zero : Solve n g U (fun _ => 0) :=
  ⟨_, box_make isCompact_empty (Set.empty_subset _) (by simp) (by intro; exact fun _ => rfl),
    fun _ => .zero⟩

theorem Solve.add {f f' : Pt → Pt} (h : Solve n g U f) (h' : Solve n g U f') :
    Solve n g U (fun x => f x + f' x) := by
  obtain ⟨_, hT, he⟩ := h
  obtain ⟨_, hT', he'⟩ := h'
  refine ⟨_, box_make (hT.cpt.union hT'.cpt) (Set.union_subset hT.sub hT'.sub)
    (fun x _ => (hT.reg x).add (hT'.reg x)) ?_, fun x => (he x).add (he' x)⟩
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (.inl h)),
    image_eq_zero_of_notMem_tsupport (fun h => hx (.inr h)), add_zero]

theorem sum {ι : Type} {s : Finset ι} {f : ι → Pt → Pt}
    (h : ∀ i, Solve n g U (f i)) : Solve n g U (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | @insert i s hi ih => simpa [hi] using (h i).add ih

/-- Can solve for any order m force supported near the point. -/
def Fed (n m : ℕ∞) (g : Pt → Ten) (U : Set Pt) (a : Pt) : Prop :=
  ∃ s ∈ 𝓝 a, ∀ f, (∀ x, CAt m f x) → (∀ x, x ∉ s → f x = 0) → Solve n g U f

theorem glue {m : ℕ∞} (h : ∀ x ∈ U, Fed n m g U x)
    {f : Pt → Pt} (hf : Box m U f) : Solve n g U f := by
  let reg (u : Pt → Pt) := ∀ x, CAt m u x
  -- Clear a piece s of the support, leaving a remainder v.
  let p (s : Set Pt) := ∀ u, reg u → ∃ v, reg v ∧
    Solve n g U (fun x => u x - v x) ∧ ∀ x, u x = 0 ∨ x ∈ s → v x = 0
  suffices p (tsupport f) by
    obtain ⟨v, _, hv, hz⟩ := this f hf.reg
    have hz' (x) := hz x (or_iff_not_imp_left.mpr fun h => subset_tsupport _ h)
    simpa only [hz', sub_zero] using hv
  refine hf.cpt.induction_on ?_ ?_ ?_ ?_
  · exact fun u hu => ⟨u, hu, by simpa using zero, by simp⟩
  · intro s t hst ht u hu
    obtain ⟨v, hv, he, hz⟩ := ht u hu
    exact ⟨v, hv, he, fun x hx => hz x (hx.imp_right (fun h => hst h))⟩
  · intro s t hs ht u hu
    obtain ⟨v, hv, he, hz⟩ := hs u hu
    obtain ⟨w, hw, he', hz'⟩ := ht v hv
    exact ⟨w, hw, by simpa using he.add he',
      fun x hx => hz' x ((or_assoc.mpr hx).imp_left (hz x))⟩
  · intro x hx
    obtain ⟨s, hs, hh⟩ := h x (hf.sub hx)
    obtain ⟨b, hb⟩ := exists_bump hs
    refine ⟨closedBall x b.rIn, mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds _ b.rIn_pos), ?_⟩
    intro u hu
    unfold reg at hu
    have hr (y) : CAt m b y := b.contDiffAt
    refine ⟨fun y => u y - b y • u y, fun y => by est, hh _ (fun y => by est) ?_, ?_⟩
    · intro y hy
      have : b.rOut ≤ dist y x := le_of_not_ge (fun h => hy (hb h))
      simp [b.zero_of_le_dist this]
    · rintro y (hy | hy)
      · simp [hy]
      · simp [b.one_of_mem_closedBall hy]

variable (hn : 1 ≤ n) (hg : ∀ y ∈ U, MetricAt (n+21) g y)
include hn hg

theorem seed (ha : U ∈ 𝓝 a) {k : Bool} (hw : HasWit k g a) :
    Fed n (n+10) g U a := by
  obtain ⟨b, hb⟩ := exists_bump ha
  let g' := fun y => g (tuck b y)
  have hg' (y) : MetricAt (n+21) g' y := tuck_metric b fun _ h => hg _ (hb h)
  have he : g' =ᶠ[𝓝 a] g := by
    filter_upwards [closedBall_mem_nhds a b.rIn_pos] with y hy using congrArg g (tuck_eq b hy)
  have hp : 0 < End.spark k g' a := by
    rw [End.spark_congr k he]
    exact End.spark_pos ((hg a (mem_of_mem_nhds ha)).lower (by enat_omega)) hw
  obtain ⟨δ, hd, hw⟩ := exists_between hp
  have hs := (End.spark_reg (n := 0) k ((hg' a).lower (by enat_omega))).continuousAt
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp
    ((show ∀ᶠ y in 𝓝 a, y ∈ U from ha).and
      (he.eventuallyEq_nhds.and (hs.eventually (le_mem_nhds hw))))
  have hK := isCompact_closedBall a r
  refine ⟨_, closedBall_mem_nhds a hr, fun f hf hz => ?_⟩
  have ho (y) (hy : y ∉ closedBall a r) : End.finish k g' δ f y = 0 :=
    End.finish_zero _ _ _ (off_support hK hz hy)
  refine ⟨_, box_make hK (fun _ hy => (h hy).1)
    (fun y _ => End.finish_reg k (hg' y) (hf y) hd) ho, fun y => ?_⟩
  refine (End.bears hK (fun y => (hg' y).lower (by enat_omega))
    (fun y => (hf y).lower (by enat_omega)) hz hd
    (fun y hy => (h (by_contra fun h => hy (hz y h))).2.2) y).change ?_
  by_cases hy : y ∈ closedBall a r
  · exact .inr (christ_congr (h hy).2.1.symm)
  · exact .inl (ho y hy)

omit hn in
/-- Within K, route to a neighborhood s of z in a single leg. -/
theorem route (b : ContDiffBump a) (hb : closedBall a b.rOut ⊆ U)
    {z : Pt} {s : Set Pt} (hs : s ∩ closedBall a b.rIn ∈ 𝓝 z) :
    let K := closedBall a b.rIn
    ∃ l : Leg, ∃ V : Set Pt, l.Good (n+10+3) ∧ IsCompact V ∧
      (∀ y v, v ∉ V → l.k (y, v) = 0) ∧ (∀ y, l.mass V y = 1) ∧
      (∀ y ∈ K, l.C y = christ g y) ∧
      ∀ y ∈ K, ∀ v, l.Active y v → y+v ∈ s ∩ K := by
  intro K
  obtain ⟨c, hc⟩ := exists_bump hs
  let l : Leg := ⟨fun y => christ g (tuck b y),
    fun p => c.normed volume (tuck b p.1 + p.2)⟩
  have hl : Leg.Good (n+10+3) l := by
    constructor
    · intro y
      have h := hg _ (hb (tuck_mem b y))
      exact (christ_reg (h.reg.lower (by enat_omega)) h.det).comp y (tuck_reg b)
    · intro p
      have hr (y) : CAt (n+10+3) (c.normed volume) y :=
        c.contDiff_normed.contDiffAt
      dsimp [l]
      est
  have hv (y v) (h : l.Active y v) : tuck b y + v ∈ closedBall z c.rOut := by
    refine closure_minimal ?_ (isClosed_closedBall.preimage
      (continuous_const.add continuous_id')) h
    intro w hw
    have : tuck b y + w ∈ tsupport (c.normed volume) := subset_tsupport _ hw
    rwa [c.tsupport_normed_eq] at this
  let V := Set.image (fun p => p.1 - p.2) (closedBall z c.rOut ×ˢ closedBall a b.rOut)
  have hV : IsCompact V :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      (continuous_fst.sub continuous_snd)
  have hvz (y v) (hh : v ∉ V) : l.k (y, v) = 0 := by
    by_contra h
    exact hh ⟨(_, _), ⟨hv y v (subset_tsupport _ h), tuck_mem b y⟩, by simp [tuck]⟩
  have hm (y) : l.mass V y = 1 := by
    unfold Leg.mass
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hvz y)]
    dsimp [l]
    rw [integral_add_left_eq_self, c.integral_normed]
  refine ⟨l, V, hl, hV, hvz, hm, fun y hy => congrArg (christ g) (tuck_eq b hy), fun y hy v ha => ?_⟩
  simpa only [tuck_eq b hy] using hc (hv y v ha)

theorem spread (b : ContDiffBump a) (hb : closedBall a b.rOut ⊆ U)
    {z : Pt} (hx : x ∈ ball a b.rIn) (hz : z ∈ ball a b.rIn)
    (h : Fed n (n+10) g U z) :
    Fed n (n+1) g U x := by
  obtain ⟨s, hs, hh⟩ := h
  let K := closedBall a b.rIn
  have hk (y) (hy : y ∈ ball a b.rIn) : K ∈ 𝓝 y :=
    mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨l, V, hl, hV, hvz, hm, hc, hind⟩ := route hg b hb (inter_mem hs (hk z hz))
  have step (p : Pt) (u : Pt → ℝ) (hr : ∀ y, CAt (n+1) u y)
      (ho : ∀ y, y ∉ K → u y = 0) : Solve n g U (fun y => u y • p) := by
    have hu y (hy : u y ≠ 0) : y ∈ K := by_contra fun h => hy (ho y h)
    -- Solve for the residual using solvability near z, then it suffices
    -- to give a compact solution for the difference.
    have hrem : Solve n g U (l.rem K p u) := by
      have cont : Continuous u := continuous_iff_continuousAt.mpr fun y => (hr y).continuousAt
      refine hh _ (hl.rem cont hK p) fun y hy => ?_
      by_contra he
      obtain ⟨w, hw, ha⟩ := Leg.rem_active hK he
      exact hy (by simpa using (hind w (hu _ hw) _ ha).1)
    suffices Solve n g U (fun y => u y • p - l.rem K p u y) by
      simpa using this.add hrem
    have hsup (y) (hy : y ∉ K) : l.stress V p u y = 0 := by
      by_contra he
      obtain ⟨w, v, hw, ha, t, ht, rfl⟩ := Leg.stress_active hV he
      have he := hu _ hw
      have hq := (hind w he v ha).2
      have hcv : Convex ℝ K := convex_closedBall _ _
      apply hy
      simpa [sub_smul, smul_add, ← add_assoc] using
        hcv he hq (sub_nonneg.mpr ht.2) ht.1 (by simp)
    refine ⟨_, box_make hK ((closedBall_subset_closedBall b.rIn_lt_rOut.le).trans hb)
      (fun y _ => (hl.lower (by enat_omega)).stress
        (fun y => (hr y).lower (by enat_omega)) hV p y) hsup, fun y => ?_⟩
    have hb := Leg.equation (hl.lower (by enat_omega)) hV hvz
      (fun y => (hr y).lower (by enat_omega)) ho p y
    rw [hm, one_smul] at hb
    refine hb.change ?_
    by_cases hy : y ∈ K
    · exact .inr (hc y hy).symm
    · exact .inl (hsup y hy)
  refine ⟨_, hk x hx, fun f hf hz => ?_⟩
  have he : f = fun y => ∑ i, f y i • (Pi.single i 1 : Pt) := by
    funext y i
    simp [Pi.single_apply]
  rw [he]
  exact sum fun i => step _ (fun y => f y i) (fun y => by est)
    (fun y hy => by simp [hz y hy])

theorem solve (hU : IsOpen U) (hc : IsPreconnected U)
    (ha : a ∈ U) {k : Bool} (hw : HasWit k g a)
    {f : Pt → Pt} (hf : Box (n+1) U f) : Solve n g U f := by
  have up (y) (h : Fed n (n+1) g U y) : Fed n (n+10) g U y := by
    obtain ⟨s, hs, hh⟩ := h
    exact ⟨s, hs, fun f hf => hh f (fun y => (hf y).lower (by enat_omega))⟩
  refine glue (fun y hy => ?_) hf
  refine hc.induction₂' (fun x y => Fed n (n+10) g U x → Fed n (n+1) g U y)
    ?_ (fun _ _ _ _ _ _ h h' h'' => h' (up _ (h h''))) ha hy
    (seed hn hg (hU.mem_nhds ha) hw)
  intro x hx
  obtain ⟨b, hb⟩ := exists_bump (hU.mem_nhds hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x b.rIn_pos)] with z hz
  have hx := mem_ball_self (x := x) b.rIn_pos
  exact ⟨spread hn hg b hb hz hx, spread hn hg b hb hx hz⟩

end Propagate

section Density

def down (A T : Ten) : Ten := A.dens⁻¹ • A.mm (T.mm A)

def up (A : Ten) (x : Pt) : Pt := A.dens • A.inv.mv x

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m T : E → Ten} {u : E → Pt} {z : E}

theorem down_reg (hm : CAt n m z) (hne : (m z).det ≠ 0)
    (hT : CAt n T z) : CAt n (fun y => down (m y) (T y)) z := by
  have := hm.dens hne
  unfold down
  est
  exact (Mat.dens_pos hne).ne'

theorem up_reg (hm : CAt n m z) (hne : (m z).det ≠ 0)
    (hu : CAt n u z) : CAt n (fun y => up (m y) (u y)) z := by
  have := hm.dens hne
  unfold up
  est

theorem down_zero (A : Ten) : down A 0 = 0 := by simp [down]

theorem up_zero (A : Ten) : up A 0 = 0 := by simp [up]

theorem down_sym {A S : Ten} (h : A.Symm) (hs : S.Symm) : (down A S).Symm :=
  Mat.Symm.smul (Mat.symm_iff_tp.mpr (by simp [h.tp_eq, hs.tp_eq, Mat.mm_assoc])) _

theorem up_inj {A : Ten} (h : A.det ≠ 0) : Function.Injective (up A) := by
  intro x y he
  apply Mat.mv_injective (A := A.inv) (by simp [h])
  exact smul_right_injective _ (Mat.dens_pos h).ne' he

theorem Bears.div2 {g T : Pt → Ten} {v : Pt} (hg : MetricAt 1 g x)
    (h : Bears (christ g) T x (up (g x) v)) :
    div2 g (fun y => down (g y) (T y)) x = v := by
  let S y := down (g y) (T y)
  let R y := (g y).dens • (g y).inv.mm ((S y).mm (g y).inv)
  have hb : Bears (christ g) R x (up (g x) v) := by
    apply h.congr
    filter_upwards [hg.ev_isMetric] with y hy
    unfold R S down
    rw [Mat.smul_mm, Mat.mm_smul, smul_smul, mul_inv_cancel₀ (Mat.dens_pos hy.det).ne',
      one_smul, Mat.mm_assoc, Mat.mm_assoc, Mat.mm_inv hy.det, Mat.mm_one,
      ← Mat.mm_assoc, Mat.inv_mm_self hy.det, Mat.one_mm]
  apply up_inj hg.det
  rw [← hb.raw_eq]
  exact funext (dens_div2_raise hg (down_reg hg.reg hg.det h.reg))

end Density

end Bridge

attribute [local simp] Bridge.down_zero Bridge.up_zero

-- end internal

section LocalSolve

variable {U : Set (X 4)} (hU : IsOpen U) (hc : IsPreconnected U)
    {j : ℕ} (hj : 1 ≤ j)
    {g : Met} (hg : ∀ x ∈ U, MetricAt (j+40) g x)
    {a : X 4} (ha : a ∈ U) {useK : Bool} (hw : HasWit useK g a)
    {f : Vec} (hf : COn (j+2) f U) (hf₁ : HasCompactSupport f) (hf₂ : tsupport f ⊆ U)
include hU hc hj hg ha hw hf hf₁ hf₂

/-- Divergence solver preserving compact support in an open set. -/
public theorem solve_div₂ :
    ∃ T : Met, ContDiff ℝ j T ∧ HasCompactSupport T ∧ tsupport T ⊆ U ∧
      (∀ x, (T x).Symm) ∧ div2 g T = f := /-impl-/ open Bridge in by
  have hz (y) (hy : y ∉ U) : f y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hf₂ h))
  have hb : Box (j+1) U (fun y => up (g y) (f y)) :=
    box_make hf₁ hf₂
      (fun y hy => up_reg ((hg y (hf₂ hy)).reg.lower (by enat_omega))
        (hg y (hf₂ hy)).det ((hf y (hf₂ hy)).lower (by enat_omega)))
      (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
  obtain ⟨T, hT, he⟩ := Propagate.solve (by enat_omega)
    (fun y hy => (hg y hy).lower (by enat_omega)) hU hc ha hw hb
  let S y := down (g y) (T y)
  have hs : Box j U S :=
    box_make hT.cpt hT.sub
      (fun y hy => down_reg ((hg y (hT.sub hy)).reg.lower (by enat_omega))
        (hg y (hT.sub hy)).det (hT.reg y))
      (fun y hy => by simp [S, image_eq_zero_of_notMem_tsupport hy])
  have ho (y) (hy : y ∉ U) : S =ᶠ[𝓝 y] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hs.sub h))
  refine ⟨S, hs.contDiff, hs.cpt, hs.sub, fun y => ?_, funext fun y => ?_⟩
  · by_cases hy : y ∈ U
    · exact down_sym (hg y hy).isMetric.symm (he y).sym
    · simp [(ho y hy).eq_of_nhds]
  · by_cases hy : y ∈ U
    · exact (he y).div2 ((hg y hy).lower (by enat_omega))
    · rw [div2_congr .rfl (ho y hy), hz y hy]
      funext i
      simp [div2, nabla2]

/-- Probe a vector field by its Lie derivative. -/
public theorem solve_probe :
    ∃ T : Met, ContDiff ℝ j T ∧ HasCompactSupport T ∧ tsupport T ⊆ U ∧
      (∀ x, (T x).Symm) ∧
      ∀ v : Vec, COn 1 v U →
        (∫ x, ∑ i, ∑ k, lie v g x i k * T x i k) = ∫ x, v x ⬝ᵥ f x := /-impl-/ open Bridge in by
  let F y := (-1/2 : ℝ) • (g y).inv.mv (f y)
  have hb : Box (j+1) U F := by
    refine box_make hf₁ hf₂ ?_ (fun y hy => by simp [F, image_eq_zero_of_notMem_tsupport hy])
    intro y hy
    specialize hf y (hf₂ hy)
    have := (hg y (hf₂ hy)).reg
    unfold F
    est
    exact (hg y (hf₂ hy)).det
  obtain ⟨T, hT, he⟩ := Propagate.solve (by enat_omega)
    (fun y hy => (hg y hy).lower (by enat_omega)) hU hc ha hw hb
  have hs x := (he x).sym
  refine ⟨T, hT.contDiff, hT.cpt, hT.sub, hs, fun v hv => ?_⟩
  refine (lie_ibp hT.cpt (fun y hy => (hg _ (hT.sub hy)).lower (by enat_omega))
    (fun y hy => hv _ (hT.sub hy)) (fun y => (he y).reg) hs
    (fun y => image_eq_zero_of_notMem_tsupport)).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [(he x).raw_eq]
  by_cases hx : x ∈ U
  · unfold F
    rw [Mat.mv_smul, Mat.mv_inv_mv (hg x hx).det, dotProduct_smul, smul_eq_mul]
    ring
  · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hf₂ h))
    simp [F, hz]

end LocalSolve

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
