module

public import OAI.NumberTheory.Langlands.DG.Control
public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.Price.HalfComplete
import Mathlib.CategoryTheory.HomCongr

/-!
# Promoting from seeds

`Promotes` is the promotion principle used in `Ladder` to lift retracts
and crossings, and established from price-controlled sequence presentations
in `Rung`.

Given a category A of seeds and a functor J to (the homotopy category
of) C, we test enhancement-level transformations of bounded functors
from C to D by restricting to A (with directly complete prices on
both C and D). We require this to be a bijection onto
**ordinary** natural transformations on seeds, under the hypothesis of
no negative Ext from seed images (by the first functor) to seed images
(by the second functor). Compare `DG.Control.bijective`, which has no
price hypothesis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open CategoryTheory DG

variable {A : Type} [Category.{0} A]
variable {C D : DGCat.{0}} [Stable C] [Stable D]

/-- The seeds control enhanced transformations of bounded functors
(in the case of no negative Ext between the seed images). -/
structure Promotes (J : A ⥤ C.Obj) (P : Price C.triCat) : Prop where
  dc : P.DirectComplete
  bijective {D : DGCat.{0}} [Stable D] {Q : Price D.triCat} (qc : Q.DirectComplete)
      {F G : Enh C D} (f : P.MapBounded Q F.h) (g : P.MapBounded Q G.h)
      (n : ∀ a b, D.NoNeg (F.ob (J.obj a)) (G.ob (J.obj b))) :
    Function.Bijective (onGen J (F := F) (G := G))

namespace Promotes

variable {J : A ⥤ C.Obj} {P : Price C.triCat} (pro : Promotes J P)
variable {Q : Price D.triCat} (qc : Q.DirectComplete)
variable {F G : Enh C D} (f : P.MapBounded Q F.h) (g : P.MapBounded Q G.h)
variable (n : ∀ a b, D.NoNeg (F.ob (J.obj a)) (G.ob (J.obj b)))

include pro qc f g n

lemma uniq {u v : F ⟶ G} (e : ∀ a, atV u (J.obj a) = atV v (J.obj a)) : u = v :=
  (pro.bijective qc f g n).1 (NatTrans.ext (funext e))

lemma lift (d : ∀ a, F.ob (J.obj a) ⟶ G.ob (J.obj a))
    (nat : ∀ {a b} (k : a ⟶ b), F.h.map (J.map k) ≫ d b = d a ≫ G.h.map (J.map k)) :
    ∃ u : F ⟶ G, ∀ a, atV u (J.obj a) = d a := by
  obtain ⟨u, e⟩ := (pro.bijective qc f g n).2 ⟨d, fun _ _ => nat⟩
  exact ⟨u, fun a => congrArg (fun x => x.app a) e⟩

lemma liftIso (d : ∀ a, F.ob (J.obj a) ≅ G.ob (J.obj a))
    (nat : ∀ {a b} (k : a ⟶ b),
      F.h.map (J.map k) ≫ (d b).hom = (d a).hom ≫ G.h.map (J.map k)) :
    ∃ u : F ≅ G, ∀ a, atV u.hom (J.obj a) = (d a).hom := by
  obtain ⟨u, eu⟩ := pro.lift qc f g n (fun a => (d a).hom) nat
  obtain ⟨v, ev⟩ := pro.lift qc g f (fun a b => (n a b).of_iso (d a) (d b).symm)
    (fun a => (d a).inv)
    (fun k => by rw [Iso.eq_inv_comp, ← Category.assoc, ← nat, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])
  refine ⟨⟨u, v, ?_, ?_⟩, eu⟩
  · refine pro.uniq qc f f (fun a b => (n a b).of_iso (Iso.refl _) (d b).symm) fun a => ?_
    rw [atV_comp, eu, ev, Iso.hom_inv_id, atV_id]
  · refine pro.uniq qc g g (fun a b => (n a b).of_iso (d a) (Iso.refl _)) fun a => ?_
    rw [atV_comp, ev, eu, Iso.inv_hom_id, atV_id]

end Promotes

lemma Promotes.iso {J J' : A ⥤ C.Obj} {P : Price C.triCat} (pro : Promotes J P)
    (i : J ≅ J') : Promotes J' P where
  dc := pro.dc
  bijective {D} _ {Q} qc {F G} f g n := by
    have b := pro.bijective qc f g (fun a c =>
      (n a c).of_iso (F.h.mapIso (i.app a).symm) (G.h.mapIso (i.app c).symm))
    let e := Iso.homCongr (Functor.isoWhiskerRight i F.h) (Functor.isoWhiskerRight i G.h)
    suffices onGen J' (F := F) (G := G) = e ∘ onGen J by
      rw [this]
      exact e.bijective.comp b
    funext α
    refine NatTrans.ext (funext fun a => ?_)
    change atV α (J'.obj a) = F.h.map (i.inv.app a) ≫ atV α (J.obj a) ≫ G.h.map (i.hom.app a)
    rw [atV_nat_assoc, ← G.h.map_comp, Iso.inv_hom_id_app, G.h.map_id]
    exact (Category.comp_id _).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
