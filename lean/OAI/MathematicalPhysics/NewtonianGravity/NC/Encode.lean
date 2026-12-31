module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonDefs
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Encoding conveniences; finite tuples of words by interleaving

An `Encode` instance for the function type with finite domain. Bits at each residue
give one component; the renumbering via `Finite.equivFin` is fixed, not required
to be effective (an index can be computed by a finite table).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

/-- Encode by injecting into a type with an encoding. Default injection proof for the
common case of a structure mapped to its fields in a tuple. -/
abbrev Encode.via {α : Type*} {β : Type*} [Encode β] (f : α → β)
    (hf : Function.Injective f := by rintro ⟨⟩ ⟨⟩ heq; cases heq; rfl) :
    Encode α :=
  ⟨code ∘ f, Encode.inj.comp hf⟩

/-- Encode an arbitrary finite type. A convenience, not an instance (so as not
to overlap with existing encodings). -/
abbrev Encode.finite {α : Type*} [Finite α] : Encode α :=
  .via (Finite.equivFin _) (Finite.equivFin _).injective

variable {ι : Type*} [Finite ι]

/-- Low-level weave. -/
def weavePi (x : ι → ℕ) : ℕ :=
  letI := Fintype.ofFinite ι
  bits (Nat.card ι * Finset.univ.sup fun i => (x i).size) fun j =>
    if h : j % Nat.card ι < Nat.card ι then
      (x ((Finite.equivFin ι).symm ⟨_, h⟩)).testBit (j / Nat.card ι)
    else false

lemma testBit_weavePi (x : ι → ℕ) (j : ℕ) :
    (weavePi x).testBit j =
      if h : j % Nat.card ι < Nat.card ι then
        (x ((Finite.equivFin ι).symm ⟨_, h⟩)).testBit (j / Nat.card ι)
      else false := by
  let := Fintype.ofFinite ι
  rw [weavePi, testBit_bits]
  split
  · rfl
  rename_i hj
  split
  · rename_i h
    have hh := Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt h) |>.mpr
      (Nat.mul_comm .. ▸ Nat.le_of_not_gt hj)
    exact (testBit_of_size_le ((Finset.le_sup (f := fun i => (x i).size)
      (Finset.mem_univ _)).trans hh)).symm
  · rfl

lemma lane_weavePi (x : ι → ℕ) (i : ι) (k : ℕ) :
    (weavePi x).testBit ((Finite.equivFin ι i).val + Nat.card ι * k) = (x i).testBit k := by
  rw [testBit_weavePi, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (Finite.equivFin ι i).isLt)]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finite.equivFin ι i).isLt,
    dite_eq_left (Finite.equivFin ι i).isLt, Fin.eta, Equiv.symm_apply_apply,
    Nat.div_eq_of_lt (Finite.equivFin ι i).isLt, zero_add]

lemma weavePi_injective : Function.Injective (weavePi (ι := ι)) :=
  fun _ _ h => funext fun i => Nat.eq_of_testBit_eq fun k => by
    rw [← lane_weavePi, h, lane_weavePi]

lemma size_weavePi_le (x : ι → ℕ) {w} (h : ∀ i, (x i).size ≤ w) :
    (weavePi x).size ≤ Nat.card ι * w :=
  (size_bits ..).trans (Nat.mul_le_mul_left _ (Finset.sup_le (fun i _ => h i)))

lemma size_lane_weavePi (x : ι → ℕ) (i : ι) :
    (x i).size ≤ (weavePi x).size := by
  rw [Nat.size_le]
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [← lane_weavePi]
  exact testBit_of_size_le (hk.trans ((Nat.le_mul_of_pos_left _
    (Nat.zero_lt_of_lt (Finite.equivFin ι i).isLt)).trans (Nat.le_add_left ..)))

variable {β : Type*} [Encode β]

instance : Encode (ι → β) where
  code x := weavePi (fun i => code (x i))
  inj _ _ h := funext fun i => Encode.inj (congrFun (weavePi_injective h) i)

lemma code_pi (x : ι → β) : code x = weavePi (fun i => code (x i)) := rfl

end OAI.MathematicalPhysics.NewtonianGravity.NC
