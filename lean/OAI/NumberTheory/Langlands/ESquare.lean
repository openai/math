module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Retract
public import OAI.NumberTheory.Langlands.Stalks.Unpack
public import OAI.NumberTheory.Langlands.TFun.TIso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI

/-!
# Germ returns via category of germs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Stalks Filter

variable {I : Type} {l : Filter I} {R S T : Arith}


abbrev eFiber (l : Filter I) (R : Arith) : TFun (Fixed l R.C) (Fixed l R.G) :=
  Stalks.map fun _ => R.ηT

structure ESquare (l : Filter I) (R S : Arith) where
  c : TFun R.C (Fixed l S.C)
  g : TFun R.G (Fixed l S.G)
  fiber : TI (c.seq (eFiber l S)) (R.ηT.seq g)
  exactC : c.Exact
  exactG : g.Exact
  rank (P) : ∀ᶠ i in l, S.rank (g P i) = R.rank P
  deg (X) : ∀ᶠ i in l, S.deg (c X i) = R.deg X
  bundle (X : R.C) [IsBundle X] : ∀ᶠ i in l, IsBundle (c X i)
  tilt (A : R.Bundle) (x : ℝ) : ∀ᶠ i in l, ∀ [IsBundle (c A.obj i)],
    (Bundle.of (c A.obj i)).tiltSup [] x = A.tiltSup [] x

namespace ESquare

@[instance_reducible]
def eMap (e : ESquare l R S) : EMap l R S where
  c := unpack e.c
  g := unpack e.g
  exactC := unpack_exact e.exactC
  exactG := unpack_exact e.exactG
  fiber X := rep (e.fiber.app X).hom
  iso_fiber X := (shows _).isIso (e.fiber.app X).hom_isIso

  fiber_nat f := Rep.eq (((shows (e.c.map f)).map fun _ => S.ηT).seq (shows _))
    ((shows _).seq (shows _)) (e.fiber.natural f)
  fiber_mul X Y := by
    have h : Rep ((eFiber l S).mul (e.c X) (e.c Y)).hom (fun _ => (S.ηT.mul ..).hom) := rfl
    refine Rep.eq (h.seq (((shows _).map fun _ => S.ηT).seq (shows _)))
      (((shows _).tensor (shows _)).seq ((shows _).seq (shows _))) ?_
    erw [← Mor.seq_assoc]
    exact e.fiber.mul X Y
  fiber_unit := by
    have h : Rep (eFiber l S).unit.hom (fun _ => S.ηT.unit.hom) := rfl
    refine Rep.eq (h.seq (((shows _).map fun _ => S.ηT).seq (shows _)))
      ((shows _).seq (shows _)) ?_
    erw [← Mor.seq_assoc]
    exact e.fiber.unit
  rank := e.rank
  deg := e.deg
  bundle := e.bundle
  tilt := e.tilt

@[instance_reducible]
def ret {m : Map R S} (e : ESquare l S R)
    (j : TI (m.cT.seq e.c) (constant l R.C)) (k : TI (m.gT.seq e.g) (constant l R.G))
    (h : ∀ X, (e.fiber.app _).hom ≫ₐ e.g.map (m.fiber.app X).hom ≫ₐ (k.app _).hom =
      (eFiber l R).map (j.app X).hom) : ERet l m where
  toEMap := e.eMap
  backC := Unback.back j
  backG := Unback.back k
  isoC := Unback.iso j
  isoG := Unback.iso k
  naturalC := Unback.natural j
  naturalG := Unback.natural k
  mulC := Unback.mul j
  mulG := Unback.mul k
  unitC := Unback.unit j
  unitG := Unback.unit k
  back_fiber X := Rep.eq ((shows _).seq ((shows _).seq (shows _)))
    ((shows _).map fun _ => R.ηT) (h X)

open TFun.TIso

def cell (e : ESquare l S T) (m : Map R S) :
    TI ((m.cT.seq e.c).seq (eFiber l T)) (R.ηT.seq (m.gT.seq e.g)) :=
  (assoc ..).trans <| (e.fiber.pre m.cT).trans <|
    (assoc ..).symm.trans <| (m.fiberTI.post e.g).trans (assoc ..)

theorem cell_app (e : ESquare l S T) (m : Map R S) (X) :
    ((e.cell m).app X).hom =
    (e.fiber.app _).hom ≫ₐ e.g.map (m.fiber.app X).hom := by
  simp [cell, TMap.fiberTI]
  rfl

@[instance_reducible]
def pre (e : ESquare l S T) (m : Map R S) (h : m.Strong) : ESquare l R T where
  c := m.cT.seq e.c
  g := m.gT.seq e.g
  fiber := e.cell m
  exactC := by intro _ _ _ _ _ q; exact e.exactC (m.exactC q)
  exactG := by intro _ _ _ _ _ q; exact e.exactG (m.exactG q)
  rank P := (e.rank _).mono fun _ a => a.trans (m.rank_eq P)
  deg X := (e.deg _).mono fun _ a => a.trans (m.deg_eq X)
  bundle X _ := e.bundle (m.c X)
  tilt A x := (e.tilt (m.bundle A) x).mono fun _ a _ => a.trans (h A [] x)

end ESquare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.Stalks

open scoped Ac

variable {I : Type} {A B : Ac.{0}} [Tensor A] [Tensor B]

def constTI (l : Filter I) (s : TFun A B) :
    TI ((constant l A).seq (map fun _ => s)) (s.seq (constant l B)) where
  app _ := .refl _
  natural _ := (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  mul X Y := G.all fun _ => by
    change ((s.mul X Y).hom ≫ₐ s.map (aid _)) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ (s.mul X Y).hom
    simp
  unit := G.all fun _ => by
    change (s.unit.hom ≫ₐ s.map (aid _)) ≫ₐ aid _ = aid _ ≫ₐ s.unit.hom
    simp

end OAI.NumberTheory.Langlands.Stalks
