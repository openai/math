module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Port
public import OAI.NumberTheory.Langlands.Stock.Fuse.FusePull

/-!
# Admixing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}


abbrev pigment : x.Ws.Fuse (rainbow p) := p.add.pull x.t

abbrev hum (n : (warehouse p).Move) : (Brine.store S U).Move :=
  U.map (fun _ => Prod.snd) n

lemma hum_cls (n : I → Slots.Move p.κ × S.Move) :
    hum p (U.cls n) = U.cls (fun i => (n i).2) := U.map_cls ..

lemma pigment_move (n : (warehouse p).Move) (f : x.Ws.arr X Y) :
    (pigment p).map (x.Ws.stored.move (hum p n) f) =
      (rainbow p).stored.move n ((pigment p).map f) := by
  obtain ⟨a,rfl⟩ : ∃ a, n = U.cls a := ⟨_, UFrame.Germ.eq_cls_rep n⟩
  rw [hum_cls]
  refine (congrArg (pigment p).map (x.W.pull_move x.t f _)).trans ?_
  exact (p.add_move (fun i => (a i).1) _ f).symm.trans (p.Z.pull_move x.t _ _).symm

lemma pigment_file (k : ℕ ↪ ℕ) (f : x.Ws.arr X Y) :
    (pigment p).map f = file p k ((pigment p).map f) := by
  have e : hum p (fileMove p k) = 1 := hum_cls ..
  rw [file, ← pigment_move,e,Stored.move_one]

lemma pigment_glitter (k : ℕ ↪ ℕ) (i : DyeIndex) (f : x.Ws.arr X Y) :
    glitter p k i ((pigment p).map f) = (pigment p).map f :=
  (congrArg (fun f : (rainbow p).arr X Y => file p k f) (p.perm_fix i f)).trans (pigment_file ..).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
