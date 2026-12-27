module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Paint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TunnelUnit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBigLimit
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit
import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat BSD.P4.Rect

namespace BSD.P4.Canvas

variable {M : Type} [Finite M]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section Sketch
open FaceBig

variable {B : Type*} [Category* B] [Abelian B] [HasProducts.{0} B] [AB4StarOfSize.{0} B]
  {I : Type} [LinearOrder I] {X Y Z : Sketch I M B}

private lemma cochain_ses (s : Set I)
    {U V W : Finset I ⥤ B} (f : U ⟶ V) (g : V ⟶ W)
    (h : ∀ i, IsSES (f.app i) (g.app i)) :
    IsSES (over (𝟭 B) (Set.Subset.refl s) (X := U) f)
      (over (𝟭 B) (Set.Subset.refl s) (X := V) g) := by
  erw [over_id _ f, over_id _ g, res_id, res_id, Category.id_comp, Category.id_comp]
  exact FaceBig.ses s f g fun i => h i.val

private lemma sketch_ses (s : Set I) (f : X.Over Y (𝟭 B)) (g : Y.Over Z (𝟭 B))
    (hb : IsSES f.b g.b) (hv : ∀ i, IsSES (f.v.app i) (g.v.app i)) :
    IsSES (f.chain (Set.Subset.refl s)) (g.chain (Set.Subset.refl s)) := by
  have h := cochain_ses s (show X.V ⟶ Y.V from f.v) (show Y.V ⟶ Z.V from g.v) hv
  apply IsSES.of_f
  intro i
  match i with
  | .negSucc j => exact h.f (.negSucc j)
  | .ofNat (j+1) => exact h.f (.ofNat (j+1))
  | .ofNat 0 =>
    exact IsSES.of_isColimit
      (biproduct.isColimit (fun _ : M => X.base))
      (biproduct.isColimit (fun _ : M => Y.base))
      (biproduct.isColimit (fun _ : M => Z.base))
      (Discrete.natTrans (fun _ => f.b)) (Discrete.natTrans (fun _ => g.b))
      (fun _ => hb) (fun i => f.chain_slot _ i.as) (fun i => g.chain_slot _ i.as)

end Sketch

namespace Paint

universe v

variable {p : Cfg} [fl : Flooring p] {s : Set ℝ}
  {C D : Type*} [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
  (X Y Z : Paint p M s C)

public lemma map_ses (f : X.ink ⟶ Y.ink) (g : Y.ink ⟶ Z.ink)
    (h : ∀ i, IsSES (f.app i) (g.app i)) :
    IsSES (X.map Y f (Set.Subset.refl s)) (Y.map Z g (Set.Subset.refl s)) := by
  have : AB4StarOfSize.{0} (PIP C) := AB4Star.of_AB5Star _
  refine sketch_ses s (X.traceOver Y (Tunnel.id C) f) (Y.traceOver Z (Tunnel.id C) g) ?_ ?_
  · change IsSES ((Tunnel.id C).put (X := X.ink.paper) (f.app .base))
      ((Tunnel.id C).put (X := Y.ink.paper) (g.app .base))
    rw [Tunnel.put_id, Tunnel.put_id]
    exact (h .base).map PIP.const
  · exact (X.valid .main).vhom_ses (Y.valid .main) (Z.valid .main)
      (f.pigment .main) (g.pigment .main) (fun _ => h _)

private def isoPost (F : Tunnel C D) :
    (F.pip.mapHomologicalComplex _).obj X.chain ≅ (X.post F.base).chain :=
  have := X.iso_over (X.post F.base) F (𝟙 _) (Clear.of_isIso s (𝟙 _))
  asIso (X.over (X.post F.base) F (𝟙 _) (Set.Subset.refl s))

private lemma natural {F G : Tunnel C D} (f : F ⟶ G) :
    (isoPost X F).inv ≫ (f.pip.mapHomologicalComplex _).app X.chain =
      (X.post F.base).map (X.post G.base) (X.ink.whisker f.base)
        (Set.Subset.refl s) ≫ (isoPost X G).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
  let t := X.ink.whisker f.base
  exact (X.over_nat (X.post G.base) f t (𝟙 _) (Set.Subset.refl s)
      (fun _ => Category.comp_id _)).trans
    (X.over_map (X.post F.base) (X.post G.base) F (𝟙 _) t t
      (Set.Subset.refl s) (Set.Subset.refl s) (fun _ => Category.id_comp _)).symm

public lemma chain_test {F G H : Tunnel C D} (f : F ⟶ G) (g : G ⟶ H)
    (h : ∀ i, IsSES (f.base.app (X.ink.obj i)) (g.base.app (X.ink.obj i))) :
    IsSES ((f.pip.mapHomologicalComplex _).app X.chain)
      ((g.pip.mapHomologicalComplex _).app X.chain) :=
  ((X.post F.base).map_ses (X.post G.base) (X.post H.base)
    (X.ink.whisker f.base) (X.ink.whisker g.base) h).of_iso
    (isoPost X F).symm (isoPost X G).symm (isoPost X H).symm
    (natural X f) (natural X g)

end Paint

end BSD.P4.Canvas

end OAI.NumberTheory.BirchSwinnertonDyer
