module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Prolong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Prolongation calculus

Proof of `CommAPI` for the classical energy argument in gate smoothing
(Aj2.1, Ic2.3); see `Prolong` for context.

We first give three forms of Leibniz bound:
* full derivative;
* remainder omitting the term of top order on the second factor;
* remainder omitting also the slot terms of next-to-top order.

These estimates use a bound on mixed products. We control the latter by a
general weight `w` on orders: multiplying weights is dominated by adding orders.
`Weight.err` bounds the commuted error. It has exactly one weight factor on the
right; the powers of `R` there involve only low norms or prescribed coefficients.

Finally, pay for high derivatives by setting the weight large strictly above half
the maximal order. The tame estimate here doesn't require interpolation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Comm

@[expose] public section
open scoped Extensions.Matrix
set_option autoImplicit false
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
noncomputable section

section
open SmoothBranching.Extensions

open Function _root_.Filter
open scoped _root_.ContDiff

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {m : ℕ} {x : V 4} {f : V 4 → E} {g : V 4 → F}

local notation "D" => prolong

/-! ## Partial derivatives indexed by words -/

private lemma finite_order {a : E → F} {p : E} (ha : ContDiffAt ℝ ∞ a p) :
    ContDiffAt ℝ m a p :=
  ha.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma ev_diff {a : E → F} {p : E} (ha : ContDiffAt ℝ ∞ a p) :
    ∀ᶠ y in nhds p, DifferentiableAt ℝ a y := by
  have h := (show ContDiffAt ℝ 1 a p from ha.of_le (by simp)).eventually (by simp)
  exact h.mono fun _ hy => hy.differentiableAt (by simp)

lemma pd_reg (hf : ContDiffAt ℝ ∞ f x) (i : Fin 4) : ContDiffAt ℝ ∞ (pd i f) x :=
  hf.pd i (by simp)

lemma D_reg (hf : ContDiffAt ℝ ∞ f x) (I : Word m) : ContDiffAt ℝ ∞ (D I f) x :=
  hf.pds _ (WithTop.coe_le_coe.mpr le_top)

lemma D_empty (I : Word 0) (f : V 4 → E) : D I f = f := by
  simp [prolong]

lemma D_cons (i : Fin 4) (I : Word m) (f : V 4 → E) :
    D (Fin.cons i I) f = pd i (D I f) := by
  simp only [prolong, List.ofFn_cons, pds_cons]

lemma D_congr {f' : V 4 → E} (h : f =ᶠ[nhds x] f') (I : Word m) :
    D I f x = D I f' x :=
  h.pds_eq

lemma D_norm (hf : ContDiffAt ℝ ∞ f x) (I : Word m) :
    ‖D I f x‖ ≤ ‖iteratedFDeriv ℝ m f x‖ := by
  have h := norm_pds_le (l := List.ofFn I) (finite_order hf)
  rw [List.length_ofFn] at h
  exact h

lemma D_norm_rev (hf : ContDiffAt ℝ ∞ f x) {M : ℝ}
    (h : ∀ I : Word m, ‖D I f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ 4 ^ m * M := by
  have := norm_iteratedFDeriv_le_of_pds (n := m) (M := M) (finite_order hf) (by
    rintro l rfl
    simpa only [prolong, List.ofFn_get] using h l.get)
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using this

lemma D_id (hm : 1 ≤ m) (I : Word m) : ‖D I id x‖ ≤ 1 := by
  obtain _|m := m
  · omega
  refine (D_norm contDiffAt_id I).trans ?_
  rw [← norm_iteratedFDeriv_fderiv,
    show fderiv ℝ id = fun _ => ContinuousLinearMap.id ℝ (V 4) from funext fun _ => fderiv_id]
  cases m with
  | zero => rw [norm_iteratedFDeriv_zero, ContinuousLinearMap.norm_id]
  | succ m => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact zero_le_one

lemma D_prod (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (I : Word m) :
    D I (fun y => (f y, g y)) x = (D I f x, D I g x) :=
  pds_prodMk (finite_order hf) (finite_order hg)

lemma D_add {f' : V 4 → E} (hf : ContDiffAt ℝ ∞ f x) (hf' : ContDiffAt ℝ ∞ f' x)
    (I : Word m) :
    D I (fun y => f y + f' y) x = D I f x + D I f' x :=
  pds_fun_add (finite_order hf) (finite_order hf')

lemma D_sum {ι : Type} [Fintype ι] {a : ι → V 4 → E}
    (ha : ∀ i, ContDiffAt ℝ ∞ (a i) x) (I : Word m) :
    D I (fun y => ∑ i, a i y) x = ∑ i, D I (a i) x :=
  pds_fun_sum (fun i _ => finite_order (ha i))

lemma D_pd (hf : ContDiffAt ℝ ∞ f x) (i : Fin 4) (I : Word m) :
    D I (pd i f) x = D (Fin.cons i I) f x := by
  rw [D_cons]
  exact pds_pd_comm (hf.of_le (WithTop.coe_le_coe.mpr le_top)) i

lemma D_swap (hf : ContDiffAt ℝ ∞ f x) (i j : Fin 4) (I : Word m) :
    D (Fin.cons i (Fin.cons j I)) f x = D (Fin.cons j (Fin.cons i I)) f x := by
  simp only [prolong, List.ofFn_cons]
  exact pds_perm (.swap ..) (finite_order hf)

lemma grad_reg (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (grad f) x :=
  contDiffAt_pi.mpr (pd_reg hf)

lemma D_grad (hf : ContDiffAt ℝ ∞ f x) (I : Word m) :
    D I (grad f) x = grad (D I f) x := by
  funext i
  change _ = pd i (D I f) x
  rw [← D_cons, ← D_pd hf]
  exact (pds_apply (finite_order (grad_reg hf)) i).symm

lemma D_cons_comp {v : E → F} (hv : ContDiffAt ℝ ∞ v (f x))
    (hf : ContDiffAt ℝ ∞ f x) (i : Fin 4) (I : Word m) :
    D (Fin.cons i I) (v ∘ f) x =
      D I (fun y => fderiv ℝ v (f y) (pd i f y)) x := by
  rw [← D_pd (hv.comp x hf)]
  refine D_congr ?_ I
  filter_upwards [hf.continuousAt.eventually (ev_diff hv), ev_diff hf]
  exact fun y hy hy' => pd_comp hy hy'

lemma D_cons_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (i : Fin 4) (I : Word m) :
    D (Fin.cons i I) (fun y => B (f y) (g y)) x =
      D I (fun y => B (pd i f y) (g y)) x + D I (fun y => B (f y) (pd i g y)) x := by
  have reg {a : V 4 → E} {b : V 4 → F} (ha : ContDiffAt ℝ ∞ a x)
      (hb : ContDiffAt ℝ ∞ b x) : ContDiffAt ℝ ∞ (fun y => B (a y) (b y)) x :=
    (B.contDiff.comp_contDiffAt x ha).clm_apply hb
  rw [← D_pd (reg hf hg)]
  rw [← D_add (reg (pd_reg hf i) hg) (reg hf (pd_reg hg i))]
  refine D_congr ?_ I
  filter_upwards [ev_diff hf, ev_diff hg]
  exact fun y hy hy' => pd_bilinear B hy hy'

/-! ## Leibniz bounds -/

section Leibniz

variable {B : E →L[ℝ] F →L[ℝ] G} {k : ℕ} {M : ℝ}

/-- Bounds all order-`m` mixed terms with at least `k` derivatives on the first factor. -/
structure Mixed (x : V 4) (m k : ℕ) (B : E →L[ℝ] F →L[ℝ] G)
    (f : V 4 → E) (g : V 4 → F) (M : ℝ) : Prop where
  left : ContDiffAt ℝ ∞ f x
  right : ContDiffAt ℝ ∞ g x
  nonneg : 0 ≤ M
  bound : ∀ {p q : ℕ}, p + q = m → k ≤ p → ∀ (J : Word p) (K : Word q),
    ‖B (D J f x) (D K g x)‖ ≤ M

private lemma Mixed.pd_left (h : Mixed x (m + 1) k B f g M) (i : Fin 4) :
    Mixed x m (k - 1) B (pd i f) g M := by
  refine ⟨pd_reg h.left i, h.right, h.nonneg, ?_⟩
  intro p q hsum hp J K
  rw [D_pd h.left]
  exact h.bound (by omega) (by omega) _ _

private lemma Mixed.pd_right (h : Mixed x (m + 1) k B f g M) (i : Fin 4) :
    Mixed x m k B f (pd i g) M := by
  refine ⟨h.left, pd_reg h.right i, h.nonneg, ?_⟩
  intro p q hsum hp J K
  rw [D_pd h.right]
  exact h.bound (by omega) hp _ _

omit [NormedSpace ℝ G] in
private lemma add_bound {a b : G}
    (ha : ‖a‖ ≤ 2 ^ m * M) (hb : ‖b‖ ≤ 2 ^ m * M) :
    ‖a + b‖ ≤ 2 ^ (m + 1) * M := by
  rw [pow_succ', mul_assoc, two_mul]
  exact (norm_add_le a b).trans (add_le_add ha hb)

lemma Mixed.total (h : Mixed x m 0 B f g M) (I : Word m) :
    ‖D I (fun y => B (f y) (g y)) x‖ ≤ 2 ^ m * M := by
  induction I using Fin.consInduction generalizing f g with
  | elim0 =>
    simpa only [D_empty, pow_zero, one_mul] using h.bound rfl le_rfl Fin.elim0 Fin.elim0
  | cons i I ih =>
    rw [D_cons_bilinear B h.left h.right]
    exact add_bound (ih (h.pd_left i)) (ih (h.pd_right i))

lemma Mixed.rest (h : Mixed x m 1 B f g M) (I : Word m) :
    ‖D I (fun y => B (f y) (g y)) x - B (f x) (D I g x)‖ ≤ 2 ^ m * M := by
  induction I using Fin.consInduction generalizing g with
  | elim0 =>
    simpa only [D_empty, sub_self, norm_zero, pow_zero, one_mul] using h.nonneg
  | cons i I ih =>
    rw [D_cons_bilinear B h.left h.right, add_sub_assoc, ← D_pd h.right]
    exact add_bound ((h.pd_left i).total I) (ih (h.pd_right i))

/-- Here `g` agrees with `pd b v` (at the level of jets). This lets us index the
next-to-top terms by simply replacing one letter in the word by `b`. -/
lemma Mixed.lower (h : Mixed x m 2 B f g M) (I : Word m)
    {v : V 4 → F} (hv : ContDiffAt ℝ ∞ v x) (b : Fin 4)
    (match_ : ∀ {n} (J : Word n), D J g x = D (Fin.cons b J) v x) :
    ‖D I (fun y => B (f y) (g y)) x - B (f x) (D I g x)
      - ∑ j, B (pd (I j) f x) (D (update I j b) v x)‖ ≤ 2 ^ m * M := by
  induction I using Fin.consInduction generalizing g v with
  | elim0 =>
    simpa [D_empty] using h.nonneg
  | cons i I ih =>
    have right := ih (h.pd_right i) (pd_reg hv i) (by
      intro n J
      rw [D_pd h.right, D_pd hv, match_, D_swap hv])
    rw [D_cons_bilinear B h.left h.right, add_sub_assoc, Fin.sum_univ_succ, add_sub_add_comm]
    apply add_bound
    · rw [Fin.cons_zero, Fin.update_cons_zero, ← match_]
      exact (h.pd_left i).rest I
    · rw [← D_pd h.right]
      simp only [Fin.cons_succ, ← Fin.cons_update, ← D_pd hv]
      exact right

end Leibniz

/-! ## Composition with a weight -/

section Composition

/-- A weight for counting costly derivatives, and an independent low-order bound `R`.
Products are absorbed up to the indicated maximum order. -/
structure Weight (N : ℕ) where
  R : ℝ
  w : ℕ → ℝ
  hR : 2 ≤ R
  hw : ∀ n, 1 ≤ w n
  combine : ∀ i j, i + j ≤ N → w i * w j ≤ w (i + j)

namespace Weight

variable {N : ℕ} (W : Weight N)

/-- Generous polynomial degree after composition. -/
def cost : ℕ → ℕ
  | 0 => 1
  | n + 1 => n + (cost n + 1)

lemma cost_mono : Monotone cost :=
  monotone_nat_of_le_succ (fun n => by rw [cost]; omega)

lemma one_le : 1 ≤ W.R := le_trans (by norm_num) W.hR

lemma nonneg : 0 ≤ W.R := zero_le_one.trans W.one_le

lemma w_nonneg (i) : 0 ≤ W.w i := zero_le_one.trans (W.hw i)

lemma power_nonneg (d i) : 0 ≤ W.R ^ d * W.w i :=
  mul_nonneg (pow_nonneg W.nonneg d) (W.w_nonneg i)

lemma mixed_cost {a b : ℝ} {n i j : ℕ}
    (ha : a ≤ W.R ^ cost i * W.w i) (hb : b ≤ W.R * W.w j) (hb0 : 0 ≤ b)
    (hi : i ≤ n) (h : i + j ≤ N) :
    a * b ≤ W.R ^ (cost n + 1) * W.w (i + j) := by
  refine (mul_le_mul ha hb hb0 (W.power_nonneg _ _)).trans ?_
  rw [mul_mul_mul_comm, ← pow_succ]
  exact mul_le_mul (pow_le_pow_right₀ W.one_le (Nat.succ_le_succ (cost_mono hi)))
    (W.combine _ _ h) (mul_nonneg (W.w_nonneg _) (W.w_nonneg _))
    (pow_nonneg W.nonneg _)

lemma absorb (n i) :
    2 ^ n * (W.R ^ (cost n + 1) * W.w i) ≤ W.R ^ cost (n + 1) * W.w i := by
  rw [cost, pow_add W.R n, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) W.hR n)
    (W.power_nonneg _ _)

/-- Weighted estimate for composition, in two versions. With `k = 0`, standard
estimate. With `k = 1`, estimate remainder after subtracting the linearized term; no
bound assumed on top derivative of inner map `f`. -/
lemma comp_bound (hm : m ≤ N) (k : ℕ) (hk : k ≤ 1) (hkm : k ≤ m)
    {v : E → F} (hv : ContDiffAt ℝ ∞ v (f x)) (hf : ContDiffAt ℝ ∞ f x)
    (houter : ∀ j ≤ m, ‖iteratedFDeriv ℝ j v (f x)‖ ≤ W.R)
    (hinner : ∀ j, 1 ≤ j → j + k ≤ m → ∀ I : Word j, ‖D I f x‖ ≤ W.R * W.w j)
    (I : Word m) :
    ‖D I (v ∘ f) x - (if k = 0 then 0 else fderiv ℝ v (f x) (D I f x))‖ ≤
      W.R ^ cost m * W.w m := by
  induction m using Nat.strong_induction_on generalizing F k with
  | h m ih =>
    cases m with
    | zero =>
      have h0 : ‖v (f x)‖ ≤ W.R := by simpa using houter 0 le_rfl
      simp only [Nat.eq_zero_of_le_zero hkm, D_empty, Function.comp_apply, ite_true,
        sub_zero, cost, pow_one]
      exact h0.trans (le_mul_of_one_le_right W.nonneg (W.hw _))
    | succ m =>
      obtain ⟨i, I, rfl⟩ : ∃ (i : Fin 4) (J : Word m), I = Fin.cons i J :=
        ⟨_, _, (Fin.cons_self_tail I).symm⟩
      have hd : ContDiffAt ℝ ∞ (fderiv ℝ v) (f x) := hv.fderiv_right (by simp)
      -- Differentiate first in direction `i`; it remains to bound an order-`m`
      -- derivative of the product `(Dv ∘ f) (pd i f)`.
      have mix : Mixed x m k (ContinuousLinearMap.id ℝ _)
          (fderiv ℝ v ∘ f) (pd i f) (W.R ^ (cost m + 1) * W.w (m + 1)) := by
        refine ⟨hd.comp _ hf, pd_reg hf i, W.power_nonneg _ _, ?_⟩
        intro p q hpq kp J K
        have hJ := ih p (by omega) (by omega) 0 (by decide) (Nat.zero_le _) hd
          (fun j hj => by rw [norm_iteratedFDeriv_fderiv]; exact houter _ (by omega))
          (fun j hj hjp => hinner j hj (by omega)) J
        rw [ite_eq_left rfl, sub_zero] at hJ
        rw [D_pd hf, ContinuousLinearMap.id_apply]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have hK := hinner (q + 1) (by omega) (by omega) (Fin.cons i K)
        have h := W.mixed_cost (n := m) hJ hK (norm_nonneg _) (by omega) (by omega)
        rwa [show p + (q + 1) = m + 1 by omega] at h
      rw [D_cons_comp hv hf]
      refine le_trans ?_ (W.absorb _ _)
      rcases (show k = 0 ∨ k = 1 from by omega) with rfl | rfl
      · rw [ite_eq_left rfl, sub_zero]
        exact mix.total I
      · rw [ite_eq_right (by decide), ← D_pd hf]
        exact mix.rest I

end Weight
end Composition
end

/-! ## Commuted equation -/

section

open Filter Topology Function
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {x : V 4} {u : V 4 → E}

local notation "D" => prolong

variable {g : V 4 → Mat 4 4} {M : ℝ}

private def entry (a b : Fin 4) : Mat 4 4 →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ).comp
    (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap

private lemma principal_entry (hu : ContDiffAt ℝ ∞ u x)
    (hg : ContDiffAt ℝ ∞ g x)
    (hM : 0 ≤ M)
    (hb : ∀ {p q : ℕ}, p + q = m → 2 ≤ p → ∀ (J : Word p) (K : Word (q + 2)),
      ‖D J g x‖ * ‖D K u x‖ ≤ M)
    (I : Word m) (a b : Fin 4) :
    ‖D I (fun y => g y a b • pd a (pd b u) y) x
      - g x a b • pd a (pd b (D I u)) x
      - ∑ j, pd (I j) g x a b • pd a (D (update I j b) u) x‖ ≤ 2 ^ m * M := by
  have mix : Mixed x m 2 (entry a b) g (pd a (pd b u)) M := by
    refine ⟨hg, pd_reg (pd_reg hu b) a, hM, ?_⟩
    intro p q hpq kp J K
    rw [D_pd (pd_reg hu b), D_pd hu]
    change ‖D J g x a b • D _ u x‖ ≤ _
    rw [norm_smul]
    refine le_trans ?_ (hb hpq kp J (Fin.cons b (Fin.cons a K)))
    exact mul_le_mul_of_nonneg_right (Matrix.norm_entry_le_entrywise_sup_norm _) (norm_nonneg _)
  -- Write `(pd a)(pd b)u` as `(pd b)(pd a)u` before applying `Mixed.lower`,
  -- so each slot term has an `a` gradient and a slot replaced by `b`.
  have r := mix.lower I (pd_reg hu a) b (by
    intro n J
    rw [D_pd (pd_reg hu b), D_pd hu, D_pd hu, D_swap hu])
  rw [D_pd (pd_reg hu b), D_pd hu, D_swap hu] at r
  simp only [D_pd hu, D_cons] at r
  exact r

omit [NormedSpace ℝ E] in
private lemma cycle_sum {m : ℕ} (f : Fin m → Fin 4 → Fin 4 → E) :
    ∑ j, ∑ a, ∑ b, f j a b = ∑ a, ∑ b, ∑ j, f j a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma principal_mixed (hu : ContDiffAt ℝ ∞ u x)
    (hg : ContDiffAt ℝ ∞ g x)
    (hM : 0 ≤ M)
    (hb : ∀ {p q : ℕ}, p + q = m → 2 ≤ p → ∀ (J : Word p) (K : Word (q + 2)),
      ‖D J g x‖ * ‖D K u x‖ ≤ M)
    (I : Word m) :
    ‖D I (fun y => wavePrincipal (g y) u y) x - wavePrincipal (g x) (D I u) x
      - slot (grad g x) (fun J => grad (D J u) x) I‖ ≤ 16 * (2 ^ m * M) := by
  have reg (a b : Fin 4) : ContDiffAt ℝ ∞ (fun y => g y a b • pd a (pd b u) y) x :=
    ((entry (E := E) a b).contDiff.comp_contDiffAt x hg).clm_apply (pd_reg (pd_reg hu b) a)
  have reg' (a : Fin 4) : ContDiffAt ℝ ∞ (fun y => ∑ b, g y a b • pd a (pd b u) y) x :=
    ContDiffAt.sum fun b _ => reg a b
  unfold wavePrincipal slot
  rw [cycle_sum, D_sum reg']
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, 2 ^ m * M := by
      refine norm_sum_le_of_le _ fun a _ => ?_
      rw [D_sum (reg a), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact norm_sum_le_of_le _ fun b _ => principal_entry hu hg hM hb I a b
    _ = _ := by norm_num [← mul_assoc]

namespace Weight

/-- We ask for bounds on derivatives of `u` at orders up to two ahead of
the order being charged, as long as these do not exceed order `m`. -/
def Input (W : Weight m) (u : V 4 → E) (x : V 4) : Prop :=
  ∀ j ≤ m, ∀ n, j ≤ n + 2 → ∀ I : Word j, ‖D I u x‖ ≤ W.R * W.w n

variable (W : Weight m)

/-- A common upper budget. -/
def amount : ℝ := W.R ^ cost (m + 1) * W.w m

private lemma principal (hu : ContDiffAt ℝ ∞ u x) (h : W.Input u x)
    (hg : ContDiffAt ℝ ∞ g x)
    (hb : ∀ j ≤ m, ∀ J : Word j, ‖D J g x‖ ≤ W.R ^ cost j * W.w j)
    (I : Word m) :
    ‖D I (fun y => wavePrincipal (g y) u y) x - wavePrincipal (g x) (D I u) x
      - slot (grad g x) (fun J => grad (D J u) x) I‖ ≤ 16 * W.amount := by
  refine (principal_mixed hu hg (W.power_nonneg (cost m + 1) m) ?_ I).trans
    (mul_le_mul_of_nonneg_left (W.absorb _ _) (by norm_num))
  intro p q hpq kp J K
  have hK := h (q + 2) (by omega) q le_rfl K
  have hh := W.mixed_cost (n := m) (hb p (by omega) J) hK (norm_nonneg _) (by omega) hpq.le
  rwa [hpq] at hh

variable {q : V 4 × E → Mat 4 4} {F : V 4 × E × (Fin 4 → E) → E}

lemma one_le_bound (j) : 1 ≤ W.R * W.w j := one_le_mul_of_one_le_of_one_le W.one_le (W.hw j)

private lemma source (hm : 1 ≤ m)
    (hu : ContDiffAt ℝ ∞ u x) (h : W.Input u x)
    (hF : ContDiffAt ℝ ∞ F (x, u x, grad u x))
    (hb : ∀ j ≤ m, ‖iteratedFDeriv ℝ j F (x, u x, grad u x)‖ ≤ W.R) (I : Word m) :
    ‖D I (fun y => F (y, u y, grad u y)) x -
      drift F (x, u x, grad u x) (grad (D I u) x)‖ ≤ 2 * W.amount := by
  let f := fun y => (y, u y, grad u y)
  have hg := grad_reg hu
  have hf : ContDiffAt ℝ ∞ f x := contDiffAt_id.prodMk (hu.prodMk hg)
  have jets {j} (J : Word j) :
      D J f x = (D J id x, D J u x, grad (D J u) x) := by
    rw [← D_grad hu, ← D_prod hu hg, ← D_prod contDiffAt_id (hu.prodMk hg)]
    rfl
  have inner j (hj : 1 ≤ j) (hj' : j + 1 ≤ m) (J : Word j) :
      ‖D J f x‖ ≤ W.R * W.w j := by
    rw [jets, Prod.norm_def, Prod.norm_def]
    refine max_le ((D_id hj J).trans (W.one_le_bound j)) (max_le (h j (by omega) j (by omega) J) ?_)
    rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans (W.one_le_bound j))]
    intro i
    change ‖pd i (D J u) x‖ ≤ _
    rw [← D_cons]
    exact h (j + 1) hj' j (by omega) (Fin.cons i J)
  have top := W.comp_bound le_rfl 1 le_rfl hm hF hf hb inner I
  rw [ite_eq_right (by decide)] at top
  -- `top` subtracted all of `(DF)(D f)`. Only the drift piece is
  -- actually removed; put back the rest, which costs no high derivative
  -- beyond order `m`.
  let v : V 4 × E × (Fin 4 → E) := (D I id x, D I u x, 0)
  have hv : ‖v‖ ≤ W.R * W.w m := by
    unfold v
    rw [Prod.norm_def, Prod.norm_def, norm_zero]
    exact max_le ((D_id hm I).trans (W.one_le_bound m))
      (max_le (h m le_rfl m (by omega) I) (zero_le_one.trans (W.one_le_bound m)))
  have low : ‖fderiv ℝ F (f x) v‖ ≤ W.amount := by
    have h1 : ‖fderiv ℝ F (f x)‖ ≤ W.R := by simpa using hb 1 hm
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul h1 hv (norm_nonneg _) W.nonneg).trans ?_)
    rw [← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ W.one_le (show cost 1 ≤ cost (m + 1) from cost_mono (by omega)))
      (W.w_nonneg _)
  have split : D I f x - (0, 0, grad (D I u) x) = v := by
    rw [jets]
    simp [v]
  change ‖D I (F ∘ f) x - fderiv ℝ F (f x) (0, 0, grad (D I u) x)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ F (f x) (D I f x)) _).trans ?_
  rw [← map_sub, split, two_mul]
  exact add_le_add (top.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ W.one_le (cost_mono (Nat.le_succ m))) (W.w_nonneg _))) low

lemma err (hm : 1 ≤ m) (hu : ContDiffAt ℝ ∞ u x) (h : W.Input u x)
    (hq : ContDiffAt ℝ ∞ q (x, u x))
    (hF : ContDiffAt ℝ ∞ F (x, u x, grad u x))
    (he : ∀ᶠ y in 𝓝 x, wavePrincipal (q (y, u y)) u y = F (y, u y, grad u y))
    (bq : ∀ j ≤ m, ‖iteratedFDeriv ℝ j q (x, u x)‖ ≤ W.R)
    (bF : ∀ j ≤ m, ‖iteratedFDeriv ℝ j F (x, u x, grad u x)‖ ≤ W.R) :
    ‖commError (m := m) (fun y => q (y, u y)) (drift F (x, u x, grad u x)) u x‖ ≤
      18 * W.amount := by
  let g := fun y => q (y, u y)
  have hf : ContDiffAt ℝ ∞ (fun y => (id y, u y)) x := contDiffAt_id.prodMk hu
  have hg : ContDiffAt ℝ ∞ g x := hq.comp x hf
  have bg j (hj : j ≤ m) (J : Word j) : ‖D J g x‖ ≤ W.R ^ cost j * W.w j := by
    have r := W.comp_bound hj 0 (by decide) (Nat.zero_le _) hq hf (fun _ hi => bq _ (hi.trans hj))
      (by
        intro i hi hi' K
        rw [D_prod contDiffAt_id hu, Prod.norm_def]
        exact max_le ((D_id hi K).trans (W.one_le_bound i)) (h i (by omega) i (by omega) K))
      J
    rw [ite_eq_left rfl, sub_zero] at r
    exact r
  have h0 : 0 ≤ W.amount := W.power_nonneg _ _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) h0)]
  intro I
  unfold commError
  rw [sub_add_eq_add_sub, show (18 : ℝ) = 16 + 2 by norm_num, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D I (fun y => F (y, u y, grad u y)) x) _).trans
    (add_le_add ?_ (W.source hm hu h hF bF I))
  have same := D_congr (f := fun y => wavePrincipal (g y) u y)
    (f' := fun y => F (y, u y, grad u y)) he I
  rw [← same, norm_sub_rev, ← sub_sub]
  exact W.principal hu h hg bg I

end Weight

/-! ## Specialization and assembly -/

private lemma D_replace (hu : ContDiffAt ℝ ∞ u x) (I : Word m) (a : Fin 4) (j : Fin m) :
    D (Fin.cons a I) u x = D (Fin.cons (I j) (update I j a)) u x := by
  induction I using Fin.consInduction generalizing u with
  | elim0 => exact j.elim0
  | cons i I ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Fin.cons_zero, Fin.update_cons_zero, D_swap hu]
    · rw [Fin.cons_succ, ← Fin.cons_update, D_swap hu a i, D_swap hu (I k) i,
        ← D_pd hu, ← D_pd hu]
      exact ih (pd_reg hu i) k

lemma D_stencil (hu : ContDiffAt ℝ ∞ u x) :
    Stencil (fun I : Word m => grad (D I u) x) := by
  intro I a j
  simpa only [grad, D_cons] using D_replace hu I a j

/-- Charge only very high derivatives to the high norm. This works because at
most one factor can be charged; the threshold is above half the order. -/
def topWeight (hm : 12 ≤ m) (R H : ℝ) (hR : 2 ≤ R) (hH : 1 ≤ H) :
    Weight m where
  R := R
  w k := if k + 5 ≤ m then 1 else H
  hR := hR
  hw k := by split; exact le_rfl; exact hH
  combine i j hij := by
    by_cases hi : i + 5 ≤ m
    · rw [ite_eq_left hi, one_mul]
      split
      · split; exact le_rfl; exact hH
      · rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hi, ite_eq_left (by omega), mul_one, ite_eq_right (by omega)]

lemma D_le_jnorm (hu : ContDiffAt ℝ ∞ u x) {n : ℕ} (hm : m ≤ n) (I : Word m) :
    ‖D I u x‖ ≤ jnorm n u x :=
  (D_norm hu I).trans (iteratedFDeriv_le_jnorm hm)

lemma state_le (hu : ContDiffAt ℝ ∞ u x) :
    ‖fun I : Word m => (D I u x, grad (D I u) x)‖ ≤ jnorm (m + 1) u x := by
  rw [pi_norm_le_iff_of_nonneg (jnorm_nonneg _ _ _)]
  intro I
  rw [Prod.norm_def]
  refine max_le (D_le_jnorm hu (Nat.le_succ _) I) ?_
  rw [pi_norm_le_iff_of_nonneg (jnorm_nonneg _ _ _)]
  intro i
  change ‖pd i (D I u) x‖ ≤ _
  rw [← D_cons]
  exact D_le_jnorm hu le_rfl (Fin.cons i I)

lemma le_state (hu : ContDiffAt ℝ ∞ u x) {C : ℝ} (hC : 4 ^ (m + 1) ≤ C) :
    jnorm (m + 1) u x ≤ C * (jnorm m u x + ‖fun I : Word m => (D I u x, grad (D I u) x)‖) := by
  have hone : 1 ≤ C := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)).trans hC
  rw [jnorm_succ]
  apply max_le
  · exact (le_mul_of_one_le_left (jnorm_nonneg _ _ _) hone).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
        (zero_le_one.trans hone))
  · refine (D_norm_rev hu ?_).trans
      (mul_le_mul hC (le_add_of_nonneg_left (jnorm_nonneg _ _ _)) (norm_nonneg _)
        (zero_le_one.trans hone))
    intro I
    rw [← Fin.cons_self_tail I, D_cons]
    let s := fun J : Word m => (D J u x, grad (D J u) x)
    exact (norm_le_pi_norm (s (Fin.tail I)).2 (I 0)).trans
      ((norm_snd_le (s (Fin.tail I))).trans (norm_le_pi_norm s (Fin.tail I)))

private lemma bounds (hm : 12 ≤ m) {C : ℝ} (hC : max (4 ^ (m + 1)) 18 ≤ C)
    {q : V 4 × E → Mat 4 4} {F : V 4 × E × (Fin 4 → E) → E}
    (hu : ContDiffAt ℝ ∞ u x)
    (hq : ContDiffAt ℝ ∞ q (x, u x))
    (hF : ContDiffAt ℝ ∞ F (x, u x, grad u x))
    (he : ∀ᶠ y in 𝓝 x, wavePrincipal (q (y, u y)) u y = F (y, u y, grad u y)) :
    ProlongBounds m C (Weight.cost (m + 1)) q F u x := by
  obtain ⟨hC, h18⟩ := max_le_iff.mp hC
  refine ⟨D_reg hu, D_stencil hu, state_le hu, le_state hu hC, ?_⟩
  let R := 2 + jnorm m q (x, u x) + jnorm m F (x, u x, grad u x) + jnorm (m - 3) u x
  let H := 1 + jnorm m u x
  have costs {a b c R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : R = 2 + a + b + c) :
      2 ≤ R ∧ a ≤ R ∧ b ≤ R ∧ c ≤ R := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hb, hc, h]
  obtain ⟨hR, bq, bF, bu⟩ := costs (R := R)
    (jnorm_nonneg _ _ _) (jnorm_nonneg _ _ _) (jnorm_nonneg _ _ _) rfl
  have hH : 1 ≤ H := le_add_of_nonneg_right (jnorm_nonneg _ _ _)
  let W := topWeight hm R H hR hH
  have hin : W.Input u x := by
    intro j hj n hn I
    change _ ≤ R * (if n + 5 ≤ m then 1 else H)
    split
    · rw [mul_one]
      exact (D_le_jnorm hu (by omega) I).trans bu
    · have h : jnorm m u x ≤ H := le_add_of_nonneg_left zero_le_one
      exact (D_le_jnorm hu hj I).trans (h.trans
        (le_mul_of_one_le_left (zero_le_one.trans hH) W.one_le))
  refine (W.err (by omega) hu hin hq hF he
    (fun _ hj => (iteratedFDeriv_le_jnorm hj).trans bq)
    (fun _ hj => (iteratedFDeriv_le_jnorm hj).trans bF)).trans ?_
  have hw : W.w m = H := ite_eq_right (by omega)
  rw [mul_assoc C]
  change _ ≤ C * (W.R ^ Weight.cost (m + 1) * H)
  rw [← hw]
  exact mul_le_mul_of_nonneg_right h18 (W.power_nonneg _ _)

theorem makeCommAPI : CommAPI where
  bounds := by
    intro _ _ _ _ hm
    refine ⟨_, _, ?_, fun hu hq hF he => bounds hm le_rfl hu hq hF he⟩
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ 18)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.Comm.makeCommAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Comm
