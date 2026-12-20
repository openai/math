module
public import OAI.NumberTheory.HeckeWeil.G.Packet
public import OAI.NumberTheory.HeckeWeil.G.Latitude

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Matching packets up to scalars with a given squared cost -/

open OAI.NumberTheory.HeckeWeil.AR Finset

variable {F : Frame} {W : Web F} [Lat W] {A : F}

/-- A coupling (after gates) with a bound on squared distance modulo scalars. -/
def Match (p q : Packet W) (r : ℝ) : Prop :=
  ∃ (A : F) (x y : W A),
    packet x = p ∧ packet y = q ∧ dist (dev x) (dev y) ^ 2 ≤ r

namespace Match
variable {p q u v : Packet W} {r s : ℝ}

lemma symm (h : Match p q r) : Match q p r := by
  obtain ⟨_, x, y, rfl, rfl, h⟩ := h
  exact ⟨_, y, x, rfl, rfl, by rwa [dist_comm]⟩

lemma refl (p : Packet W) : Match p p 0 := by
  cases p with
  | packet A x => exact ⟨A, x, x, rfl, rfl, by simp⟩

lemma realize {x : W A} (h : Match (packet x) q r) :
    ∃ (y : W A) (t : ℝ), packet y = q ∧ dist x (shift y t) ^ 2 ≤ r := by
  obtain ⟨_, z, y, e, rfl, h⟩ := h
  obtain ⟨g, rfl⟩ := packet_eq.mp e
  refine ⟨g ▷ᵍ y, -len y + len z, packet_act .., ?_⟩
  rw [← Lat.act_shift, Web.dist_act, ← dist_shift _ _ (-len z), shift_shift,
    add_assoc, add_neg_cancel, add_zero]
  exact h

variable [TrivialCenter W]

lemma add (h : Match p q r) (k : Match u v s) : Match (p + u) (q + v) (r + s) := by
  obtain ⟨_, x, y, rfl, rfl, h⟩ := h
  obtain ⟨_, z, w, rfl, rfl, k⟩ := k
  refine ⟨_, x ⊗ᵍ z, y ⊗ᵍ w, rfl, rfl, ?_⟩
  rw [dev_ten, dev_ten, (center_dev x).dist_sq_ten (center_dev y)]
  exact add_le_add h k

lemma nsmul (h : Match p q r) (n : ℕ) : Match (n • p) (n • q) (n * r) := by
  induction n with
  | zero => rw [zero_smul, zero_smul, Nat.cast_zero, zero_mul]; exact .refl _
  | succ n ih => rw [succ_nsmul, succ_nsmul, Nat.cast_succ, add_mul, one_mul]; exact ih.add h

lemma cross (h : Match p q r) (n k : ℕ) :
    Match (n • p + k • q) (k • p + n • q) (|↑n - (k : ℝ)| * r) := by
  wlog e : k ≤ n generalizing k n
  · rw [abs_sub_comm]
    exact (this k n (le_of_not_ge e)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d), add_smul, add_smul,
    add_right_comm, ← add_assoc (k • p) (k • q)]
  simpa using (Match.refl (k • p + k • q)).add (h.nsmul d)

lemma sum {ι : Type*} (s : Finset ι) {a b : ι → Packet W} {e : ι → ℝ}
    (h : ∀ i, Match (a i) (b i) (e i)) :
    Match (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Match.refl (0 : Packet W))
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact (h i).add ih

/-- Coupling two multisets, padded crosswise. -/
lemma counts {ι : Type*} [Fintype ι] (x : ι → W A) (k l : ι → ℕ) :
    Match ((∑ i, k i • packet (x i)) + (∑ i, l i) • packet (W.o A))
      ((∑ i, l i • packet (x i)) + (∑ i, k i) • packet (W.o A))
      (∑ i, |↑(k i) - (l i : ℝ)| * size (dev (x i)) ^ 2) := by
  rw [sum_smul, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
  exact Match.sum _ fun i => Match.cross
    ⟨_, x i, 0, rfl, rfl, by simp [size]⟩ _ _

end OAI.NumberTheory.HeckeWeil.G.Match
