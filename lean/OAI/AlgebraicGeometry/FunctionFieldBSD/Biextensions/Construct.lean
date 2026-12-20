module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Pic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.NumberTheory.Transcendence.Geo.Proj.Vector

/-!
# Constructing biextensions on abelian schemes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory _root_.AlgebraicGeometry

variable {k : Type} [CommRing k] [IsLocallyNoetherian (Sp k)]

lemma Solid.of_appTop {X : AGp (Sp k)}
    (h : Function.Surjective X.alg.π.appTop) : Solid X where
  tie c := by
    obtain ⟨⟨a,ha⟩, rfl⟩ := (Coupon.ofFrame_bijective _).surjective c
    have reg : X.alg.X.RegOn ((⊤ : X.alg.X.Opens) : Set _) a := fun y _ => (ha y).scheme
    obtain ⟨u,hu⟩ := h reg.sectionOf
    intro R _ _ s x
    have hx (x : X.pt s) :
        x.val.eval a = Sp.global.symm (s.hom.appTop u) := by
      have ha' : a.val = X.alg.X.rawOf ⊤ reg.sectionOf := funext (fun y => by
        rw [Scheme.rawOf_apply _ _ (show y ∈ (⊤ : X.alg.X.Opens) from trivial), reg.germOs_sectionOf])
      have p : x.val.hom ≫ X.alg.π = s.hom := congrArg Scheme.pt.hom x.property
      rw [ha', ← hu, x.val.eval_rawOf_appLE ⊤ le_rfl, Scheme.Hom.appLE_top,
        ← p, Scheme.Hom.comp_appTop]
      rfl
    exact Ink.val_injective ((hx x).trans (hx 0).symm)

variable [RigidTheory]

lemma solidFamily_abVar : SolidFamily (AbVar (S := Sp k)) :=
  ⟨fun h => Solid.of_appTop (RigidTheory.appTop h).surjective, AbVar.prod⟩

variable {X Y X' Y' : AGp (Sp k)}

lemma exists_biext (hx : X.AbVar) (hy : Y.AbVar)
    {P : Bi X Y} (h : IsBi X Y P) :
    ∃ B : Biext X Y, B.pic = P :=
  solidFamily_abVar.exists_biext hx hy h

lemma exists_bend (hx : X.AbVar) (hy : Y'.AbVar)
    {B : Biext X Y} {C : Biext X' Y'} {f : X ⟶ X'} {g : Y' ⟶ Y}
    (h : B.pic.pull (𝟙 X) g = C.pic.pull f (𝟙 Y')) :
    Nonempty (SBend B C f g) :=
  solidFamily_abVar.exists_bend hx hy h

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
