module

public import OAI.NumberTheory.Langlands.AG.SupCarries
public import OAI.NumberTheory.Langlands.AG.TestBasis

/-!
# Glueing supported operations on a basis
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace SupOp
open Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable [BMLaws (Space k)] [CycleAPI k]
variable {X : Space k} {s : Set X.Pt}
variable {P : Space k → Prop}

lemma ext_basis (hs : IsClosed s) (hp : TestBasis P) {a b : SupOp s}
    (e : ∀ (T : Space k) (u : T ⟶ X), P T → pull u rfl a = pull u rfl b) :
    a = b := by
  have h := Carries.of_closed hs
  apply hp.ext h.rep
  intro T U u v p sq ht
  apply (h.base sq).bijective_send.injective
  rw [h.send_base sq rfl,h.send_base sq rfl,Carries.send_self hs,Carries.send_self hs]
  exact e T u ht

/-- Compatible choices on a basis, described as a predicate (e.g., the value
isn't canonical syntactically). -/
lemma glue_basis (hs : IsClosed s) (hp : TestBasis P)
    (R : ∀ (T : Space k) (u : T ⟶ X), SupOp (ptMap u ⁻¹' s) → Prop)
    (ex : ∀ (T : Space k) (u : T ⟶ X), P T → ∃ a, R T u a)
    (comp : ∀ (T L : Space k) (u : T ⟶ X) (f : L ⟶ T),
      P T → P L → ∀ a b, R T u a → R L (f ≫ u) b →
        ∃ e, pull f e a = b) :
    ∃ a : SupOp s, ∀ (T : Space k) (u : T ⟶ X), P T → R T u (pull u rfl a) := by
  have h := Carries.of_closed hs
  let S : Op.Spec (incl s) :=
    fun {T _ u _ _} sq b => P T ∧ R T u ((h.base sq).send b)
  have co : S.Compatible := by
    rintro L _ T _ u _ _ sq f _ _ sq' b a ⟨ht,ha⟩ ⟨hl,hb⟩
    obtain ⟨e,w⟩ := comp T L u f ht hl _ _ ha hb
    have h' := h.base (sq'.paste_horiz sq)
    apply h'.bijective_send.injective
    rw [(h.base sq).send_base sq' e h']
    exact w
  have en : S.Enough := by
    apply co.enough hp
    intro T _ u _ _ sq ht
    obtain ⟨a,ha⟩ := ex T u ht
    obtain ⟨b,rfl⟩ := (h.base sq).bijective_send.surjective a
    exact ⟨b,ht,ha⟩
  refine ⟨S.glue,fun T u ht => ?_⟩
  let sq := EO.change u (rfl : ptMap u ⁻¹' s = _)
  obtain ⟨a,ha⟩ := ex T u ht
  have wa : S sq a := by
    constructor
    · exact ht
    · rw [show (h.base sq).send a = a from Carries.send_self (h.base sq).closed a]
      exact ha
  rw [pull_eq _ _ sq, en.solution h.rep sq wa]
  exact ha

end SupOp
end OAI.NumberTheory.Langlands.AG
