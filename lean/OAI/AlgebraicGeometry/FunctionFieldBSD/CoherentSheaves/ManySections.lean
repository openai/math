module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Generated
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SectionScalar
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-! # Globally generated bundles have at least rank-many sections -/

open _root_.AlgebraicGeometry CategoryTheory Module

namespace OAI.NumberTheory.Transcendence.ModSh

variable {k : Type} [Field k] {X : Scheme.{0}} {M : X.Mod}

public lemma Generated.finrank_le_h (h : M.Generated) (hm : M.FP)
    (π : X ⟶ Sp k) [IsProper π] (x : X) :
    finrank (X.𝒪 x) (M x) ≤ M.h π 0 := by
  have : Nontrivial (X.𝒪 x) := inferInstanceAs (Nontrivial (X.Os x))
  let := M.sectionScalar π
  have := hm.finite_sections π
  let b := finBasis k M.Sections
  let v i := b i x ()
  have span : Submodule.span (X.𝒪 x) (Set.range v) = ⊤ := by
    generalize hk : Submodule.span (X.𝒪 x) (Set.range v) = P
    have hP : ⊤ ≤ P.comap (M.evalScalar π x) := by
      rw [← b.span_eq, Submodule.span_le, Set.range_subset_iff, ← hk]
      exact fun i => Submodule.subset_span (Set.mem_range_self i)
    rw [eq_top_iff, ← generated_iff_sections.mp h x, Submodule.span_le, Set.range_subset_iff]
    exact fun s => hP (Submodule.mem_top (x := s))
  have hr := finrank_range_le_card (R := X.𝒪 x) v
  rw [Set.finrank, span, finrank_top, Fintype.card_fin] at hr
  exact hr.trans_eq (finrank_sections π M)

public lemma Generated.rank_le_h (h : M.Generated) [Nonempty X] {r : ℕ}
    (hm : M.VBOfRank r) (π : X ⟶ Sp k) [IsProper π] : r ≤ M.h π 0 := by
  inhabit ↥X
  have : Nontrivial (X.𝒪 default) := inferInstanceAs (Nontrivial (X.Os default))
  exact (hm.finrank default).symm.trans_le (h.finrank_le_h hm.vb.fp π default)

end OAI.NumberTheory.Transcendence.ModSh
