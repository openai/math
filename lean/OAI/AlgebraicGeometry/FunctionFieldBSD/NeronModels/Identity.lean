module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Spec
public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.GroupSections

/-!
# Connected-fiber model

Identity component of the Néron model. Gives a smooth good group with a
mapping property for homomorphisms, whose global sections realize a
finite-index subgroup of the rational points.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

lemma pt_idpt {S : Scheme.{0}} {R : Type} [CommRing R] (p : Sp R ⟶ S) :
    p.pt (Sp.pt (RingHom.id R)) = (⟨p⟩ : S.pt R) := by
  ext1; change Sp.map _ ≫ _ = _
  simp

/-- Restrict a global section to a point. -/
def secEval {S : Scheme.{0}} {R : Type} [CommRing R] {A : AGp (Sp R)}
    {G : AGp S} {p : Sp R ⟶ S} (a : AGp.Cart p A G) :
    Sec G (𝟙 _) →+ A.ratPt :=
  (a.pt (pt_idpt p)).symm.toAddMonoidHom.comp (Sec.atPt _ (Scheme.pt.pt_id _))

structure IdentityModel (B : Base) {A : AGp (Sp B.K)} (N : NeronModel B.η.hom A) where
  G : AGp B.X
  good : G.Good
  qp : IsQuasiProjective G.alg.π
  ι : G ⟶ N.G
  imm : IsOpenImmersion ι.alg.hom
  cart : AGp.Cart B.η.hom A G
  comm : cart.Comm N.cart (𝟙 A) ι
  extendHom {C : AGp (Sp B.K)} {H : AGp B.X}
    (c : AGp.Cart B.η.hom C H) (h : H.Good) (f : C ⟶ A) :
    ∃! g : H ⟶ G, c.Comm cart f g
  injective : Function.Injective (secEval cart)
  cokFinite : Finite (A.ratPt ⧸ (secEval cart).range)
  liftCart {T : Scheme.{0}} {j : T ⟶ B.X} {H : AGp T} (h : H.Good)
    (a : AGp.Cart j H N.G) :
    ∃ b : AGp.Cart j H G, b.Comm a (𝟙 H) ι

class NeronIdentity : Prop where
  nonempty (B : Base) {A : AGp (Sp B.K)} (a : A.AbVar)
    (N : NeronModel B.η.hom A) : Nonempty (IdentityModel B N)

end OAI.AlgebraicGeometry.FunctionFieldBSD
