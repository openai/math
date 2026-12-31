module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Voyage
public import OAI.NumberTheory.Langlands.WireSys.AttainOpposed
public import OAI.NumberTheory.Langlands.WireSys.Model

/-!
# Voyage via secant in Step, on categories of intervals
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open scoped Ac Topology
open FundamentalCurve WireSys Filter

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [T.ProductLaws]
         (L : T.Lock) (J : Type) [Finite J]

/-- Using an arithmetic wire system in both orientations, as full rank categories. -/
structure Plenary {N : Ac} [Tensor N] (S : WireSys N) : Prop where
  attained : S.Attained
  independent : S.Independent

section
variable {N : Ac.{0}} [Tensor N] {S : WireSys N}

theorem Plenary.two_sides (h : Plenary S) :
    S.op.Attained ∧ S.op.Independent := by
  have := h.attained; have := h.independent
  exact ⟨S.attained_opposed, inferInstance⟩

theorem Plenary.model [HasWireRealizations.{0}] (h : Plenary S) :
    Nonempty S.Model ∧ Nonempty S.op.Model := by
  have := h.independent
  exact ⟨inferInstance, inferInstance⟩

end

theorem plenary :
    Plenary (L.prod J) ∧ Plenary (T.prod J) ∧ Plenary L.unary ∧ Plenary T.unary := by
  have a : T.unary.Attained := (T.axis ()).attained (fun _ p _ => T.axis_surjective () p)
  exact ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
    ⟨L.unary_attained, inferInstance⟩, ⟨a, (T.axis ()).independent⟩⟩

variable {T L J}
variable {I : Type} {U : UFrame I} {z : I → J → T.Z}
  {S : WireSys B.R.N} {e : L.unary.Emb S} {f : (L.prod J).Junction (fun _ : I => S)}

variable [HasWireExtensions.{0}] [Serre.Available.{0}]

/-- The secant *itself* is realized over wires by passage into Step of the
unary model. Its square places; use `Voyage.via` for the reading relation. -/
theorem Voyage.platform (h : Voyage U z e f)
    (m : (L.prod J).Model) (a : L.unary.Model) :
    ∃ s : WireSquare m.wire (a.diagonal U),
      Places U z (a.diagonalUL U) (s.cut.comp m.cut) := by
  obtain ⟨g,hg,-⟩ := h.places (a.diagonalUL U)
  obtain ⟨s,hs⟩ := m.lift g
  exact ⟨s, hs.symm ▸ hg⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
