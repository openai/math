module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pigment

/-!
# Recoloring the coefficients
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


open Press
variable (n : ℕ ↪ ℕ) (i : DyeIndex)

abbrev tic := (p.perm i).seq (p.Z.moving (fileMove p n))
abbrev tick := Recipe.fuse (tic p n i)

lemma tick_add : (add p).seq (tick p n i) = add p := by
  refine congrArg (Recipe.mk _) ?_
  funext _ _ f
  exact (congrArg (p.Z.stored.move (fileMove p n)) (p.perm_fix i f)).trans
    ((p.add_move (fun _ => .serial n) (fun _ => 1) f).trans (congrArg p.add.map
      (x.W.stored.move_one f)))

lemma tick_glitter (f : (rainbow p).arr X Y) :
    (tick p n i).map f = glitter p n i f :=
  (p.Z.pull_move x.t (sheen p i f) _).symm

lemma tick_wr (f : (rainbow p).arr X Y) (Z) :
    (tick p n i).map ((rainbow p).A.wr f Z) =
      (rainbow p).A.wr (glitter p n i f) Z := by
  rw [← tick_glitter]
  exact ((tic p n i).pull x.t).map_wr f Z

variable [Db.Law]

abbrev tock := (tick p n i).stir
abbrev tickFit : (tick p n i).Fit (tock p n i) :=
  letI := p.sound
  (tick p n i).dye (Recipe.lawful_fuse _)
abbrev ticked (X) := sig ((tickFit p n i).cmp X)

lemma tickMark : Mark (tick p n i) (tock p n i) (ticked p n i) :=
  mark _

local notation "T" => tock p n i

def Links (w) :=
  Fits w ((T).comp (plain p)) (plain p) ∧ ∀ X k a, Fits k (x.W.wearing X) a →
    ticked p n i X * push T (added p X * push (plain p) k) * vertex a w =
      added p X * push (plain p) k

lemma ticking : ∃ w, Links p n i w := by
  have h := (addMark p).trans (tickMark p n i)
  rw [tick_add] at h
  obtain ⟨w,f,k⟩ := h.compare (addMark p)
  refine ⟨w,f,fun X u a r => ?_⟩
  rw [map_mul, ← Brand.push_comp, ← mul_assoc, mul_assoc, naturality f r, ← mul_assoc]
  exact congrArg (· * _) (k X)

lemma tockDisplay : (gold p).Display (gold p) (tock p n i).h := by
  let := p.sound
  exact Pace.one.mp (Pace.of_shows
    ((tickFit p n i).shows one_pos (fun _ => (one_mul _).symm)))


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
