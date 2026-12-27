module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Coherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector

/-!
# Vector compatibility of Day associator and left unitor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.P2
namespace BSD.SharedCat
universe h

section
variable {A B C D E G : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Category* G]
    [Preadditive A] [Preadditive B] [Preadditive C]
    [Preadditive D] [Preadditive E] [Preadditive G]
    [HasVectors A] [HasVectors B] [HasVectors C]
    [HasVectors D] [HasVectors E] [HasVectors G]



structure VecAssoc (m : BiAdd A B D) (n : BiAdd B C E)
    (s : BiAdd D C G) (t : BiAdd A E G)
    [Vec.Prod m] [Vec.Prod n] [Vec.Prod s] [Vec.Prod t] extends m.Assoc n s t where
  agree {x y z} (u : Vec x) (v : Vec y) (w : Vec z) :
    (Vec.prod s (Vec.prod m u v) w).ap (app x y z).hom =
      Vec.prod t u (Vec.prod n v w)

structure VecLeft (m : BiAdd A B C) [Vec.Prod m] (j : B ⥤ C) [Vec.Push j] where
  iso : m.left (vunit _) ≅ j
  agree {y} (v : Vec y) :
    (Vec.prod m Vec.one v).ap (iso.hom.app y) = Vec.push j v

end

variable {A B C D E G : Type*} [Category.{h} A] [Category.{h} B] [Category.{h} C]
    [Category.{h} D] [Category.{h} E] [Category.{h} G]
    [Preadditive A] [Preadditive B] [Preadditive C]
    [Preadditive D] [Preadditive E] [Preadditive G]
    [HasVectors A] [HasVectors B] [HasVectors C]
    [HasVectors D] [HasVectors E] [HasVectors G]

private lemma repone :
    Vec.push (reps A) Vec.one = Vec.one :=
  Vec.ext ((reps _).map_id _)

private lemma fromone {x : Obj A} (u : Vec x) :
    u = (Vec.push (reps A) Vec.one).ap u.hom := by rw [repone, Vec.ap_one]; rfl

variable {m : BiAdd A B D} {n : BiAdd B C E}
    {s : BiAdd D C G} {t : BiAdd A E G}
    [Vec.Prod m] [Vec.Prod n] [Vec.Prod s] [Vec.Prod t]
    {j : B ⥤ D} [j.Additive] [Vec.Push j]

set_option backward.isDefEq.respectTransparency false in

def VecLeft.day (a : VecLeft m j) : VecLeft m.day (Obj.change j) where
  iso := m.dayLeftReps (vunit _) ≪≫ Obj.changeIso a.iso
  agree {y} v := by
    let b := m.dayLeftReps (vunit _) ≪≫ Obj.changeIso a.iso
    have hb : b.hom.app (vunit _) = (reps _).map (a.iso.hom.app (vunit _)) :=
      Category.id_comp _

    have hx : (Vec.prod m.day Vec.one (Vec.push (reps B) Vec.one)).ap
        (b.hom.app (vunit _)) = Vec.push (Obj.change j) (Vec.push (reps B) Vec.one) := by
      erw [← repone (A:=A), Obj.vec_day_reps, hb, Vec.push_ap, a.agree, Obj.vec_change_reps]
    have hn : m.day.map (𝟙 (vunit _)) v.hom ≫ b.hom.app y =
        b.hom.app (vunit _) ≫ (Obj.change j).map v.hom :=
      b.hom.naturality v.hom
    rw [fromone v, ← Vec.ap_id (Vec.one (A:=Obj A)), ← Vec.prod_ap, ← Vec.ap_comp,
      hn, Vec.ap_comp, hx, Vec.push_ap]

private lemma leftNest (m : BiAdd A B D) (s : BiAdd D C G)
    [Vec.Prod m] [Vec.Prod s] {x y z} (u : Vec x) (v : Vec y) (w : Vec z) :
    Vec.prod s.day (Vec.prod m.day (Vec.push (reps _) u) (Vec.push (reps _) v)) (Vec.push (reps _) w)
    = Vec.push (reps _) (Vec.prod s (Vec.prod m u v) w) := by
  rw [Obj.vec_day_reps]
  exact Obj.vec_day_reps s _ _

private lemma rightNest (n : BiAdd B C E) (t : BiAdd A E G)
    [Vec.Prod n] [Vec.Prod t] {x y z} (u : Vec x) (v : Vec y) (w : Vec z) :
    Vec.prod t.day (Vec.push (reps _) u) (Vec.prod n.day (Vec.push (reps _) v) (Vec.push (reps _) w))
    = Vec.push (reps _) (Vec.prod t u (Vec.prod n v w)) := by
  rw [Obj.vec_day_reps]
  exact Obj.vec_day_reps t _ _

def VecAssoc.day (a : VecAssoc m n s t) :
    VecAssoc m.day n.day s.day t.day where
  toAssoc := a.toAssoc.day
  agree u v w := by
    rw [fromone u, fromone v, fromone w, ← Vec.prod_ap, ← Vec.prod_ap,
      ← Vec.ap_comp, a.toAssoc.day.naturality, Vec.ap_comp,
      ← Vec.prod_ap, ← Vec.prod_ap]
    apply congrArg (Vec.ap _)
    rw [leftNest,rightNest]
    exact (Vec.push_ap (reps G) (Vec.prod s (Vec.prod m Vec.one Vec.one) Vec.one)
      (a.app (vunit _) (vunit _) (vunit _)).hom).trans
      (congrArg (Vec.push (reps _)) (a.agree ..))

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
