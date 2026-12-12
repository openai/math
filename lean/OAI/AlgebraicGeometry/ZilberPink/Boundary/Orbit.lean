module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomain

/-!
# Reduced seats from orbits

Construct the homogeneous space data required in Pink's definition as the
orbit of the input Hodge structure, with quotient topology.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix Set Topology

variable {G : QGrp}

namespace Orbit

scoped instance action : MulAction G (Hodge G) where
  smul g h :=
    { hom := (MulAut.conj g).toMonoidHom.comp h.hom
      regular := (regular_const.mul h.regular).mul regular_const }
  one_smul h := Hodge.ext <| MonoidHom.ext fun s => by
    change 1 * h s * 1⁻¹ = h s; simp
  mul_smul g g' h := Hodge.ext <| MonoidHom.ext fun s => by
    change (g*g') * h s * (g*g')⁻¹ = g * (g' * h s * g'⁻¹) * g⁻¹
    simp [mul_assoc]

variable (h : Hodge G) (U : Subgroup (GL G.n ℂ))

abbrev orbit := MulAction.orbit (G.plus U) h

abbrev base : orbit h U := ⟨h, MulAction.mem_orbit_self h⟩

abbrev top : TopologicalSpace (orbit h U) :=
  TopologicalSpace.coinduced (fun g : G.plus U => g • base h U) inferInstance

lemma quotient (x : orbit h U) :
    letI := top h U
    IsQuotientMap (fun g : G.plus U => g • x) := by
  let := top h U
  have hx : IsQuotientMap (fun g : G.plus U => g • base h U) :=
    ⟨⟨rfl⟩, fun y => MulAction.exists_smul_eq _ _ y⟩
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq (G.plus U) (base h U) x
  simp only [← mul_smul]
  exact hx.comp (Homeomorph.mulRight g).isQuotientMap

/-- Data for reduced orbit construction. -/
structure Input : Prop where
  conn : G.Conn
  closedU : ZClosed (U : Set (GL G.n ℂ))
  ratU : DefinedOver ℚ (U : Set (GL G.n ℂ))
  normalU : G.sub ≤ Subgroup.normalizer (U : Set (GL G.n ℂ))
  leU : U ≤ G.W
  good : h.Good U
  throughU : G.Through U ⊥
  throughV : G.Through G.W U

variable {h U}

/- Keep semireducible (but transparent for implicit arguments) so
`TopologicalSpace d.datum.X` etc synthesize via `Datum.top`. -/
@[implicit_reducible] def Input.datum (d : Input h U) : Datum where
  P := G
  conn := d.conn
  U := U
  closedU := d.closedU
  ratU := d.ratU
  normalU := d.normalU
  leU := d.leU
  X := orbit h U
  transitive := MulAction.exists_smul_eq _
  h := Subtype.val
  equivariant _ _ _ := rfl
  finite y := (finite_singleton y).preimage Subtype.val_injective.injOn
  good := ⟨base h U, d.good⟩
  throughU := d.throughU
  throughV := d.throughV
  top := top h U
  quotient := quotient h U

/-- Reduced seat with group G, subgroup U and base point h. -/
@[implicit_reducible] def Input.seat (d : Input h U) : PointedDomain where
  D := d.datum
  p := base h U

lemma Input.inj (d : Input h U) : Function.Injective d.seat.D.h :=
  Subtype.val_injective

end Orbit
end OAI.AlgebraicGeometry.ZilberPink.Pink
