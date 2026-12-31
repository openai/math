module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick

/-!
# Evaluating coupon comparisons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Cache DG CategoryTheory


set_option backward.isDefEq.lazyProjDelta false
variable {M : Type} {X Y Z T : DGCat.{0}}

/-- The information wanted when comparing after evaluation on a raw presentation. -/
structure Quill (n : Nick M X Y) (j : Enh T X) (r : Nick M T Y) where
  atSeed (v : T.Obj) : n.eval (j.ob v) ≅ r.eval v
  nat {v w : T.Obj} (f : v ⟶ w) :
    n.src.h.map (j.h.map f) ≫ (atSeed w).hom.src =
      (atSeed v).hom.src ≫ r.src.h.map f

namespace Quill

variable {n : Nick M X Y} {j : Enh T X} {r : Nick M T Y}

@[instance_reducible] def make (i : n.pre j ≅ r) : Quill n j r where
  atSeed v :=
    Row.isoMk (isoV (Row.srcIso i) v) (isoV (Row.tgtIso i) v)
      (fun m => by
        have h := congrArg (atV · v) (i.hom.comm m)
        rw [atV_comp, atV_comp] at h
        change atV (preMap j (n.cash m)) v ≫ _ = _ at h
        rw [atV_preMap] at h
        exact h)
  nat f := by
    have h := atV_nat i.hom.src f
    change (n.src.comp j).h.map f ≫ _ = _ at h
    rw [DGCat.Obj.comp_h_map] at h
    exact h

@[instance_reducible] def post (q : Quill n j r) (F : Enh Y Z) :
    Quill (n.post F) j (r.post F) where
  atSeed v :=
    Row.isoMk (F.h.mapIso (Row.srcIso (q.atSeed v)))
      (F.h.mapIso (Row.tgtIso (q.atSeed v))) (fun m => by
        change atV (postMap F (n.cash m)) (j.ob v) ≫ F.h.map (q.atSeed v).hom.tgt =
          F.h.map (q.atSeed v).hom.src ≫ atV (postMap F (r.cash m)) v
        rw [atV_postMap, atV_postMap, ← F.h.map_comp, ← F.h.map_comp]
        exact congrArg F.h.map ((q.atSeed v).hom.comm m))
  nat {v w} f := by
    change (F.comp n.src).h.map (j.h.map f) ≫ F.h.map (q.atSeed w).hom.src =
      F.h.map (q.atSeed v).hom.src ≫ (F.comp r.src).h.map f
    rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map, ← F.h.map_comp, ← F.h.map_comp]
    exact congrArg F.h.map (q.nat f)

@[instance_reducible] def whisk (n : Nick M X Y) (P : Enh Z X)
    {a : Z.Obj} {b : X.Obj} (i : P.ob a ≅ b) :
    (n.pre P).eval a ≅ n.eval b :=
  Row.isoMk (n.src.h.mapIso i) (n.tgt.h.mapIso i) (fun m => by
    change atV (preMap P (n.cash m)) a ≫ _ = _
    rw [atV_preMap]
    exact (atV_nat (n.cash m) i.hom).symm)

@[instance_reducible] def atCarrier (q : Quill n j r)
    (P : Enh Z X) {a : Z.Obj} {v : T.Obj} (i : P.ob a ≅ j.ob v) :
    (n.pre P).eval a ≅ r.eval v :=
  whisk n P i ≪≫ q.atSeed v

theorem slip (q : Quill n j r) (P : Enh Z X)
    {a b : Z.Obj} {v w : T.Obj}
    (i : P.ob a ≅ j.ob v) (k : P.ob b ≅ j.ob w)
    (f : a ⟶ b) (g : v ⟶ w)
    (h : P.h.map f ≫ k.hom = i.hom ≫ j.h.map g) :
    (n.pre P).src.h.map f ≫ (q.atCarrier P k).hom.src =
      (q.atCarrier P i).hom.src ≫ r.src.h.map g := by
  change (n.src.comp P).h.map f ≫ n.src.h.map k.hom ≫ (q.atSeed w).hom.src =
    (n.src.h.map i.hom ≫ (q.atSeed v).hom.src) ≫ _
  rw [DGCat.Obj.comp_h_map, ← Category.assoc, ← n.src.h.map_comp, h, n.src.h.map_comp,
    Category.assoc, q.nat, Category.assoc]

end Quill
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
