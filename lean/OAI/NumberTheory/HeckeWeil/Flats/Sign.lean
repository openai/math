module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire
public import Mathlib.Basic.Sign.Basic

/-! Circuit encoding and rules on signs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

def signEquiv : SignType ≃ Option Bool where
  toFun
    | .zero => none
    | .neg => some true
    | .pos => some false
  invFun
    | none => .zero
    | some true => .neg
    | some false => .pos
  left_inv := by intro s; cases s <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

instance : Bus SignType := .equiv signEquiv
instance : Finite (Pin SignType) := inferInstanceAs (Finite (Pin (Option Bool)))
instance : Ready SignType := .equiv signEquiv

@[oom_hint] theorem width_sign : width SignType = 2 := by
  change width (Option Bool) = _
  oom

@[oom_hint] theorem card_sign : Nat.card SignType = 3 := by
  rw [Nat.card_congr signEquiv]
  oom

lemma Gates.truth {α β : Type} [Finite α] [Bus α] [Finite (Pin α)] [Bus β] [Finite (Pin β)]
    (f : α → β) : Gates f (64 * (1 + Nat.card α) * (width β + width α)) := by
  wire; oom

@[wire_rule] lemma Gates.neg_sign : Gates (fun s : SignType => -s) 65536 :=
  (truth _).le (by oom)

@[wire_rule] lemma Gates.mul_sign :
    Gates (fun p : SignType × SignType => p.1 * p.2) 65536 :=
  (truth _).le (by oom)

lemma Gates.prod_sign_aux {ι : Type} (t : Finset ι) :
    Gates (fun f : ι → SignType => ∏ i ∈ t, f i) (65536 * t.card) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, mul_zero]
    wire; oom
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    wire [ih]; oom

@[wire_rule] lemma Gates.prod_sign {ι : Type} [Finite ι] (t : Finset ι) :
    Gates (fun f : ι → SignType => ∏ i ∈ t, f i) (65536 * Nat.card ι) := by
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card]
  exact (prod_sign_aux t).le (Nat.mul_le_mul_left _ t.card_le_univ)

theorem cast_sign_prod {R ι : Type*} [CommRing R] (t : Finset ι) (f : ι → SignType) :
    ((∏ i ∈ t, f i : SignType) : R) = ∏ i ∈ t, (f i : R) :=
  map_prod SignType.castHom f t

end OAI.NumberTheory.HeckeWeil.Flats
