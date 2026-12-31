module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cat
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
import OAI.NumberTheory.Langlands.PlacesRestrict

/-! # Two supplements on physical reading input

Binary activation included; activation absolute under enlarging the coefficient field.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
open _root_.NumberField

variable {F K : GField} {L : Type}

lemma PairActive.of_bool_difference {y : L → 𝓞 F}
    (h : ∀ v : FinPlace F, ∃ (B : Type) (e : (B × Bool) ≃ L),
      ∀ b : B, v.toPlace.abv ((y (e (b,true)) : F) - y (e (b,false))) = 1) :
    PairActive y := by
  intro v
  obtain ⟨B,e,he⟩ := h v
  refine ⟨fun i => e ((e.symm i).1, !(e.symm i).2),fun i => by simp,?_⟩
  intro i
  obtain ⟨⟨b,k⟩,rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply, ← v.abv_int_lt_one_iff]
  change ¬ v.toPlace.abv ((y (e (b,k)) : F) - y (e (b,!k))) < 1
  cases k
  · rw [← neg_sub, map_neg_eq_map, Bool.not_false, he]
    exact lt_irrefl _
  · rw [Bool.not_true, he]
    exact lt_irrefl _

/-- In particular, binary activation at embeddings inducing the places as in H1.5 suffices. -/
theorem PairActive.of_binary_embeddings {y : L → 𝓞 F}
    (h : ∀ v : FinPlace F, ∃ (ι : F →+* Cp v.p)
        (_hi : ∀ x : F, ‖ι x‖ = v.toPlace.abv x)
        (B : Type) (e : (B × Bool) ≃ L) (y₀ : B → Cp v.p) (u : Cp v.p),
      ‖u‖ = 1 ∧
      ∀ b : B, ι (y (e (b,false))) = y₀ b ∧ ι (y (e (b,true))) = y₀ b + u) :
    PairActive y := by
  apply of_bool_difference
  intro v
  obtain ⟨ι,hι,B,e,y₀,u,hu,h₀⟩ := h v
  exact ⟨B,e, fun b => by rw [← hι, map_sub, (h₀ b).2, (h₀ b).1, add_sub_cancel_left, hu]⟩

lemma pairActive_over_iff (y : L → 𝓞 F) (i : F →+* K) :
    PairActive (fun x => RingOfIntegers.mapRingHom i (y x)) ↔ PairActive y := by
  simp only [PairActive, ← map_sub, ← FinPlace.mem_restrict]
  symm
  apply (FinPlace.restrict_surjective i).forall

def Reading.enlargeTo (r : Reading) (h : r.F ≤ K) : Reading :=
  { r with
    F := K
    y := fun x => RingOfIntegers.mapRingHom (GField.incl h) (r.y x)
    active := (pairActive_over_iff ..).mpr r.active }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
