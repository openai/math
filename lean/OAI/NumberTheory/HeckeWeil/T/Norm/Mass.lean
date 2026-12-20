module
public import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

/-!
# Logged norms

Logged entry-list norm as soft-max at width `c`. Also some soft-max utilities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (soft expBot scaleBot)
open scoped Classical

namespace Tariff

variable {K X : Type} [Field K] (C : Tariff K)

lemma charge_eq {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C.charge a = C.charge b ↔ a = b := by
  rw [le_antisymm_iff, C.charge_le_charge ha hb, C.charge_le_charge hb ha, ← le_antisymm_iff]

/-- Inverse of charge. -/
def uncharge (p : WithBot ℝ) : ℝ :=
  expBot (scaleBot C.lam⁻¹ p)

@[simp] lemma charge_uncharge (p) : C.charge (C.uncharge p) = p := by
  rw [charge, uncharge, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_expBot, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot,
    mul_inv_cancel₀ C.pos.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]

lemma uncharge_nonneg (p) : 0 ≤ C.uncharge p :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _

lemma uncharge_charge {x} (hx : 0 ≤ x) : C.uncharge (C.charge x) = x :=
  (C.charge_eq (C.uncharge_nonneg _) hx).mp (C.charge_uncharge _)

lemma charge_le {x} {p} (hx : 0 ≤ x) : C.charge x ≤ p ↔ x ≤ C.uncharge p := by
  rw [← C.charge_le_charge hx (C.uncharge_nonneg _), C.charge_uncharge]

lemma le_charge {x} {p} (hx : 0 ≤ x) : p ≤ C.charge x ↔ C.uncharge p ≤ x := by
  rw [← C.charge_le_charge (C.uncharge_nonneg _) hx, C.charge_uncharge]

lemma uncharge_strictMono : StrictMono C.uncharge :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.comp (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_strictMono (inv_pos.mpr C.pos))

lemma uncharge_add (x y) : C.uncharge (x + y) = C.uncharge x * C.uncharge y := by
  rw [uncharge, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_add]; rfl

@[simp] lemma uncharge_bot : C.uncharge ⊥ = 0 := rfl

@[simp] lemma uncharge_zero : C.uncharge 0 = 1 := by simp [uncharge]

@[simp] lemma uncharge_pos {p} : 0 < C.uncharge p ↔ p ≠ ⊥ := by simp [uncharge]

lemma uncharge_soft [Fintype X] (f : X → WithBot ℝ) :
    C.uncharge (soft C.lam f) = ∑ x, C.uncharge (f x) :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft C.pos.ne' _

lemma charge_prod (s : Finset X) (f : X → ℝ) :
    C.charge (∏ x ∈ s, f x) = ∑ x ∈ s, C.charge (f x) := by
  rw [charge, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_prod, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_sum]; rfl

lemma scalar_prod (s : Finset X) (f : X → K) :
    C.scalar (∏ x ∈ s, f x) = ∑ x ∈ s, C.scalar (f x) := by
  rw [scalar, map_prod, C.charge_prod]; rfl

lemma charge_pow (x) (n : ℕ) : C.charge (x ^ n) = n • C.charge x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, C.charge_mul, ih, succ_nsmul]

lemma expBot_c (h : C.arch) (x : WithBot ℝ) :
    expBot (scaleBot C.c⁻¹ x) = C.uncharge x ^ 2 := by
  induction x with
  | bot => simp
  | coe x =>
    rw [uncharge, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe,
      sq, ← Real.exp_add, C.c_arch h, inv_div]
    congr 1; ring

lemma c_pos (h : C.arch) : 0 < C.c := (C.c_arch h).symm ▸ half_pos C.pos

lemma charge_magnitude [Fintype X] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    C.charge (C.magnitude f) = soft C.c (fun x => C.charge (f x)) := by
  by_cases h : C.arch
  · have hc := (C.c_pos h).ne'
    apply OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_injective (inv_ne_zero hc)
    apply OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_injective
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hc, C.expBot_c h, C.uncharge_charge (C.magnitude_nonneg hf),
      magnitude, ite_eq_left h, finsum_eq_sum_of_fintype, Real.sq_sqrt (by positivity)]
    simp_rw [C.expBot_c h, C.uncharge_charge (hf _)]
  rw [C.c_nonarch h, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  refine le_antisymm ?_ (Finset.sup_le fun x _ =>
    C.charge_mono (hf _) (C.le_magnitude f x))
  rw [C.charge_le (C.magnitude_nonneg hf), magnitude, ite_eq_right h]
  exact Real.iSup_le (fun x => (C.charge_le (hf x)).mp
    (Finset.le_sup (f := fun x => C.charge (f x)) (Finset.mem_univ x))) (C.uncharge_nonneg _)

/-- Logged entry-list norm (mass). -/
irreducible_def mass (T : X → K) := C.charge (C.F T)

/-- Scored mass. -/
irreducible_def marks (s : X → ℝ) (T : X → K) := C.charge (C.Fs s T)

lemma mass_eq [Fintype X] (T : X → K) :
    C.mass T = soft C.c (fun x => C.scalar (T x)) :=
  by rw [mass]; exact C.charge_magnitude fun _ => C.abv.nonneg _

lemma marks_eq [Fintype X] (s) (T : X → K) :
    C.marks s T = soft C.c (fun x => C.scalar (T x) + ↑(s x)) := by
  rw [marks, Fs, C.charge_magnitude fun x =>
    mul_nonneg (Real.exp_pos _).le (C.abv.nonneg _)]
  congr 1; ext
  rw [C.charge_mul, charge_exp_div, add_comm]; rfl

lemma uncharge_mass (T : X → K) : C.uncharge (C.mass T) = C.F T :=
  by rw [mass]; exact C.uncharge_charge (C.F_nonneg _)

lemma uncharge_marks (s) (T : X → K) : C.uncharge (C.marks s T) = C.Fs s T :=
  by rw [marks]; exact C.uncharge_charge (C.Fs_nonneg ..)

lemma uncharge_scalar (a) : C.uncharge (C.scalar a) = C.abv a :=
  C.uncharge_charge (C.abv.nonneg _)

@[simp] lemma marks_zero_score (T : X → K) : C.marks 0 T = C.mass T := by
  simp [marks, mass]

@[simp] lemma marks_zero (s : X → ℝ) : C.marks s 0 = ⊥ := by simp [marks]

@[simp] lemma mass_zero : C.mass (0 : X → K) = ⊥ := by simp [mass]

variable [Finite X]

@[simp] lemma mass_eq_bot {T : X → K} : C.mass T = ⊥ ↔ T = 0 := by
  let := Fintype.ofFinite X
  simp [mass_eq, funext_iff]

@[simp] lemma marks_eq_bot {s} {T : X → K} : C.marks s T = ⊥ ↔ T = 0 := by
  let := Fintype.ofFinite X
  simp [marks_eq, funext_iff]

lemma le_mass (T : X → K) (x) : C.scalar (T x) ≤ C.mass T :=
  by rw [mass]; exact C.charge_mono (C.abv.nonneg _) (C.le_F T x)

lemma le_marks (s) (T : X → K) (x) : C.scalar (T x) + ↑(s x : ℝ) ≤ C.marks s T := by
  let := Fintype.ofFinite X
  rw [C.marks_eq]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft (c := fun x => C.scalar (T x) + ↑(s x)) C.c_nonneg x

end Tariff

section Soft
variable {I J : Type*} [Fintype I] [Fintype J]

lemma soft_congr {w : ℝ} {f g : I → WithBot ℝ} (h : ∀ i, f i = g i) :
    soft w f = soft w g :=
  congrArg _ (funext h)

lemma soft_const_add (w : ℝ) (x : WithBot ℝ) (f : I → WithBot ℝ) :
    soft w (fun i => x + f i) = x + soft w f := by
  rw [add_comm, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  exact soft_congr fun i => add_comm ..

lemma soft_prod (w : ℝ) (f : I × J → WithBot ℝ) :
    soft w f = soft w (fun i => soft w (fun j => f (i, j))) := by
  rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_equiv w (Equiv.sigmaEquivProd I J), OAI.NumberTheory.ExtendedRiemannHypothesis.soft_sigma]
  rfl

lemma soft_prod' (w : ℝ) (f : I × J → WithBot ℝ) :
    soft w f = soft w (fun j => soft w (fun i => f (i, j))) := by
  rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_equiv w (Equiv.prodComm J I), soft_prod]
  rfl

lemma soft_comm (w : ℝ) (f : I → J → WithBot ℝ) :
    soft w (fun i => soft w (f i)) = soft w (fun j => soft w (fun i => f i j)) :=
  (soft_prod w (Function.uncurry f)).symm.trans (soft_prod' _ _)

lemma soft_single (w : ℝ) (i : I) {f : I → WithBot ℝ} (h : ∀ j, j ≠ i → f j = ⊥) :
    soft w f = f i := by
  by_cases hw : w = 0
  · rw [hw, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (Finset.mem_univ i))
    by_cases e : j = i
    · rw [e]
    · rw [h j e]; exact bot_le
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_injective (inv_ne_zero hw)
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_injective
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hw, Fintype.sum_eq_single i]
  exact fun j hj => by rw [h j hj]; rfl

lemma soft_push [DecidableEq J] (w : ℝ) (p : I → J) (f : I → WithBot ℝ) :
    soft w f = soft w (fun j => soft w fun i => if p i = j then f i else ⊥) := by
  symm
  rw [soft_comm]
  refine soft_congr fun i => ?_
  rw [soft_single _ (p i), ite_eq_left rfl]
  exact fun j h => ite_eq_right (Ne.symm h)

lemma soft_inj {w : ℝ} (hw : 0 ≤ w) {f : I → WithBot ℝ} {g : J → WithBot ℝ}
    (r : I → J → Prop) (hr : ∀ i, f i ≠ ⊥ → ∃ j, r i j ∧ f i ≤ g j)
    (hi : ∀ i k j, r i j → r k j → i = k) :
    soft w f ≤ soft w g := by
  let F i j := if r i j then g j else ⊥
  calc
    _ ≤ soft w fun i => soft w (F i) := OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw fun i => by
      by_cases h : f i = ⊥
      · simp [h]
      obtain ⟨j, rj, hj⟩ := hr i h
      exact hj.trans (by simpa only [F, ite_eq_left rj] using OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft hw (F i) j)
    _ ≤ soft w g := by
      rw [soft_comm]
      refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw fun j => ?_
      by_cases h : ∃ i, r i j
      · obtain ⟨i, h⟩ := h
        rw [soft_single _ i]
        · exact (ite_eq_left h).le
        · exact fun k hk => ite_eq_right fun rk => hk (hi k i j rk h)
      · simp [F, not_exists.mp h]

end Soft

end OAI.NumberTheory.HeckeWeil.T
