module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.Basic

/-!
# Based signals plus scalars

Based signals form a nonunital commutative algebra. Here we include scalars to
get a unital commutative algebra. A tap is assigned to a signal if assigned
both to its tail (based) and its constant (by a simple scalar test).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact

open Tap NNReal

variable {ι A Row : Type}

/-- Which taps are compatible with the scalar location (positive infinitesimal). -/
def Allows (s : Spot ι) (h : ℝ) : Prop :=
  match s with
  | .mark _ => h ≤ 0
  | .edge e => if e.up then h < 0 else h ≤ 0

lemma Allows.nonpos {s : Spot ι} {h} (m : Allows s h) : h ≤ 0 := by
  cases s
  · exact m
  · simp only [Allows] at m
    split at m
    · exact m.le
    · exact m

lemma allows_neg (s : Spot ι) {h} (neg : h < 0) : Allows s h := by
  cases s <;> simp [Allows, neg, neg.le]

lemma Allows.mono {s : Spot ι} {h k} (m : Allows s h) (le : k ≤ h) : Allows s k :=
  le.eq_or_lt.elim (fun e => e.symm ▸ m) (fun l => allows_neg s (l.trans_le m.nonpos))

variable [Ring A] {f g : Signal A Row}

def tail : Signal A Row →+ Signal A Row := .id _ - apex.toAddMonoidHom

lemma tail_eq (f : Signal A Row) : tail f = f - apex f := rfl

lemma tail_self (h : apex f = 0) : tail f = f := by rw [tail_eq, h, sub_zero]

@[simp] lemma apex_tail (f : Signal A Row) : apex (tail f) = 0 := by simp [tail_eq]

lemma tail_mul (f g : Signal A Row) :
    tail (f * g) = tail f * tail g + apex f * tail g + tail f * apex g := by
  simp only [tail_eq, map_mul, mul_sub, sub_mul]
  abel

variable [Algebra ℚ A]

@[simp] lemma tail_scalar (q : ℚ) : tail (algebraMap ℚ (Signal A Row) q) = 0 := by
  simp [tail_eq]

namespace World

variable (W : World ι A Row)

/-- Based signals with scalars adjoined. -/
def raw : Subalgebra ℚ (Signal A Row) where
  carrier := {f | W.Based (tail f) ∧ apex f ∈ (algebraMap ℚ _).range}
  algebraMap_mem' q := by
    simp only [Set.mem_ofPred_eq, tail_scalar, apex_scalar]
    exact ⟨W.based_zero, q, rfl⟩
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, map_add]
    exact ⟨hf.1.add hg.1, add_mem hf.2 hg.2⟩
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, map_mul]
    refine ⟨?_, mul_mem hf.2 hg.2⟩
    obtain ⟨q, h⟩ := hf.2
    obtain ⟨r, k⟩ := hg.2
    rw [tail_mul, ← h, ← k, ← Algebra.commutes r, ← Algebra.smul_def, ← Algebra.smul_def]
    exact ((hf.1.mul hg.1).add (hg.1.smul _)).add (hf.1.smul _)

lemma scalar (x : W.raw) : ∃ q, algebraMap ℚ _ q = apex x.val := x.property.2

lemma based (x : W.raw) : W.Based (tail x.val) := x.property.1

instance : CommRing W.raw := by
  refine { (inferInstance : Ring W.raw) with mul_comm := fun x y => Subtype.ext ?_ }
  have h (x : W.raw) (z) : Commute (apex x.val) z := by
    obtain ⟨q, e⟩ := W.scalar x
    rw [← e]
    exact Algebra.commutes q z
  have e (x : W.raw) : tail x.val + apex x.val = x.val := sub_add_cancel _ _
  change Commute x.val y.val
  rw [← e x, ← e y]
  exact (((W.based x).comm (W.based y)).add_right (h y _).symm).add_left (h x _)

variable {W}

lemma Based.mem (m : W.Based f) : f ∈ W.raw := by
  change W.Based _ ∧ _
  rw [tail_self m.apex_zero, m.apex_zero]
  exact ⟨m, zero_mem _⟩

def Based.raw (m : W.Based f) : W.raw := ⟨f, m.mem⟩

lemma based_of_apex (x : W.raw) (h : apex x.val = 0) : W.Based x.val :=
  tail_self h ▸ W.based x

variable (W)

/-- A tap in the augmented algebra. -/
def tap (s : Spot ι) (h : ℝ) : AddSubgroup W.raw where
  carrier := {x | (tail x.val, s, h) ∈ W.scene ∧ (apex x.val ≠ 0 → Allows s h)}
  zero_mem' := by simpa using W.tap_zero s h
  add_mem' {x y} m n := by
    simp only [Set.mem_ofPred_eq, AddMemClass.coe_add, map_add]
    refine ⟨W.tap_add m.1 n.1, fun hp => ?_⟩
    by_cases e : apex x.val = 0
    · exact n.2 (by simpa [e] using hp)
    · exact m.2 e
  neg_mem' {x} m := by
    simp only [Set.mem_ofPred_eq, NegMemClass.coe_neg, map_neg]
    exact ⟨W.tap_neg m.1, fun hp => m.2 (by simpa using hp)⟩

variable {s : Spot ι} {h k : ℝ}

lemma tap_scalar (q : ℚ) (m : Allows s h) :
    algebraMap ℚ W.raw q ∈ W.tap s h := by
  refine ⟨?_, fun _ => m⟩
  change (tail (algebraMap ℚ _ q), _, _) ∈ _
  rw [tail_scalar]
  exact W.tap_zero ..

lemma tap_mono (s) : Antitone (W.tap s) :=
  fun _ _ le _ m => ⟨W.weaker m.1 le, fun hp => (m.2 hp).mono le⟩

lemma tap_iff (x : W.raw) (e : apex x.val = 0) :
    x ∈ W.tap s h ↔ (x.val, s, h) ∈ W.scene := by
  change (_ ∈ W.scene ∧ _) ↔ _
  simp [tail_self e, e]

lemma tap_prod {x y : W.raw} (m : x ∈ W.tap s h) (n : y ∈ W.tap s k) :
    x * y ∈ W.tap s (h + k) := by
  change (tail (x.val * y.val), _, _) ∈ _ ∧ (apex (x.val * y.val) ≠ 0 → _)
  rw [tail_mul, map_mul]
  constructor
  · refine W.tap_add (W.tap_add (W.tap_mul m.1 n.1) ?_) ?_
    · by_cases e : apex x.val = 0
      · rw [e, zero_mul]; exact W.tap_zero ..
      obtain ⟨q, hq⟩ := W.scalar x
      rw [← hq, ← Algebra.smul_def]
      exact W.tap_smul q (W.weaker n.1 (add_le_of_nonpos_left (m.2 e).nonpos))
    · by_cases e : apex y.val = 0
      · rw [e, mul_zero]; exact W.tap_zero ..
      obtain ⟨q, hq⟩ := W.scalar y
      rw [← hq, ← Algebra.commutes q, ← Algebra.smul_def]
      exact W.tap_smul q (W.weaker m.1 (add_le_of_nonpos_right (n.2 e).nonpos))
  · intro ne
    exact (m.2 (left_ne_zero_of_mul ne)).mono
      (add_le_of_nonpos_right (n.2 (right_ne_zero_of_mul ne)).nonpos)

abbrev mark (c : ℝ≥0) := W.tap (.mark c)
abbrev edge (key : Key ι) (b : ℝ) := W.tap (.edge key) (-b)
abbrev facet (p : Page ι) (d : Dir ι) := W.edge (d.key p)

lemma mark_scalar (c : ℝ≥0) (q : ℚ) :
    algebraMap ℚ W.raw q ∈ W.mark c 0 :=
  W.tap_scalar q (by exact le_rfl)

lemma mark_one (c : ℝ≥0) : (1 : W.raw) ∈ W.mark c 0 := by simpa using W.mark_scalar c 1

lemma mark_raise (c : ℝ≥0) : W.mark 0 h ≤ W.mark c h :=
  fun _ m => ⟨W.raise m.1 c, m.2⟩

lemma mark_mono (c : ℝ≥0) : Antitone (W.mark c) := W.tap_mono _

lemma mark_all (c : ℝ≥0) (x : W.raw) : ∃ h, x ∈ W.mark c h := by
  obtain ⟨h, m⟩ := W.based x
  exact ⟨min h 0, W.mark_raise c ⟨W.weaker m (min_le_left ..), fun _ => min_le_right ..⟩⟩

variable {x y : W.raw} {c : ℝ≥0}

lemma mark_mul (m : x ∈ W.mark c h) (n : y ∈ W.mark c k) :
    x * y ∈ W.mark c (h + k) := W.tap_prod m n

lemma mark_pow (m : x ∈ W.mark c h) (n : ℕ) :
    x ^ n ∈ W.mark c (n * h) := by
  induction n with
  | zero => simpa using W.mark_one c
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact W.mark_mul ih m

end World

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact
