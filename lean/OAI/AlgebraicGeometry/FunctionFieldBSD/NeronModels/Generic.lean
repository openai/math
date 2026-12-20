module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Base
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-! Helpers for generic point and places. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

variable (B : Base)

instance : Flat B.η.hom :=
  inferInstanceAs (Flat (B.X.fromSpecStalk (genericPoint B.X)))

instance : Mono B.η.hom :=
  inferInstanceAs (Mono (B.X.fromSpecStalk (genericPoint B.X)))

theorem support_eta : B.η.support = genericPoint B.X :=
  Scheme.pt.support_ptOs ..

theorem η_apply (x : Sp B.K) : B.η.hom x = genericPoint B.X := by
  rw [Subsingleton.elim x (closedPoint B.K)]
  exact B.support_eta

lemma le_generic (x : B.X) : x ≤ genericPoint B.X :=
  (genericPoint_spec B.X).specializes trivial

theorem V.ne_generic {B : Base} (v : B.V) : v.x ≠ genericPoint B.X := by
  intro e
  have h : IsMax v.x := e ▸ (fun x _ => B.le_generic x)
  have := Order.coheight_eq_zero.mpr h
  simp [v.coheight] at this

theorem generic_or_v (x : B.X) :
    x = genericPoint B.X ∨ ∃ v : B.V, x = v.x := by
  rcases eq_or_ne (Order.coheight x) 0 with h|h
  · exact .inl ((Specializes.antisymm ((Order.coheight_eq_zero.mp h)
      (B.le_generic x)) (B.le_generic x)).eq)
  right
  have m : IsMin x := by
    have e : Order.height x + Order.coheight x = 1 := by
      rw [← B.π.rdim_eq, B.rdim, Nat.cast_one]
    apply Order.height_eq_zero.mp
    apply le_zero_iff.mp
    apply (ENat.add_le_add_iff_right (k := 1) (by simp)).mp
    rw [zero_add]
    exact le_trans (add_le_add le_rfl (Order.one_le_iff_ne_zero.mpr h)) e.le
  refine ⟨⟨x, isClosed_of_closure_subset ?_⟩,rfl⟩
  intro y hy
  have le : y ≤ x := specializes_iff_mem_closure.mpr hy
  exact (Specializes.antisymm (m le) le).eq

namespace V
variable {B} (v : B.V)

def uniformizer : v.O := (IsDiscreteValuationRing.exists_irreducible _).choose

lemma irreducible_uniformizer : Irreducible v.uniformizer :=
  (IsDiscreteValuationRing.exists_irreducible _).choose_spec

lemma span_uniformizer : Ideal.span {v.uniformizer} = maximalIdeal v.O :=
  ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
    v.irreducible_uniformizer).symm

end V
end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
