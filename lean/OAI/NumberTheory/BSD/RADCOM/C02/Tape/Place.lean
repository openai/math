module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.NF
public import OAI.NumberTheory.RankCircuits.Place

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.RankCircuits Module NumberField

/-- Fields for packets. -/
structure FieldOK (F : NF) : Prop where
  gal : IsGalois ℚ F
  imag : ∃ i : F, i ^ 2 = -1

variable (F : NF)

/-- Normalized place weight (we use all embeddings). -/
abbrev weight (_ : FinPlace F) := (finrank ℚ F : ℝ)⁻¹

lemma weight_pos (v : FinPlace F) : 0 < weight F v :=
  inv_pos.mpr (Nat.cast_pos.mpr finrank_pos)

def over (p : Nat.Primes) : Finset (FinPlace F) :=
  Finset.univ.map (.sigmaMk p)

@[simp] lemma mem_over {p} (v : FinPlace F) : v ∈ over F p ↔ v.1 = p := by
  constructor
  · intro h
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h
    rfl
  · rintro rfl
    exact Finset.mem_map.mpr ⟨v.2, Finset.mem_univ _, rfl⟩

lemma card_over (p) : (over F p).card = finrank ℚ F := by
  rw [over, Finset.card_map, Finset.card_univ]
  exact Embeddings.card ..

lemma nonempty_over (p) : (over F p).Nonempty := by
  rw [← Finset.card_pos, card_over]; exact finrank_pos

lemma weight_over (p) : ∑ v ∈ over F p, weight F v = 1 := by
  simp [weight, card_over, finrank_pos.ne']

abbrev Local (A : Finset Nat.Primes) := {v : FinPlace F // v.1 ∈ A}

abbrev localWeight (A) (v : Local F A) := weight F v

lemma local_finite (A) : Finite (Local F A) := by
  classical
  exact (Finset.finite_toSet (A.biUnion (over F))).subset
    (fun v hv => Finset.mem_biUnion.mpr ⟨v.1, hv, by simp⟩) |>.to_subtype

lemma local_nonempty {A : Finset Nat.Primes} (h : A.Nonempty) : Nonempty (Local F A) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨v,hv⟩ := nonempty_over F p
  exact ⟨⟨v, (mem_over F v).mp hv ▸ hp⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Tape
