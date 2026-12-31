module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Tors
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.L
public import OAI.NumberTheory.Langlands.LocalExactBL
public import OAI.NumberTheory.Langlands.ImageMap
import OAI.NumberTheory.Langlands.AF.LocalExact.LocalExactBLScales
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Extension on bounded local categories -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
open scoped Ac

variable {R S : Arith} (m : Map R S)
variable {v : Place R} {w : Place S} (h : m.place v = w)
variable [v.Central] [w.Central]

def formalAI : AI (v.formalF.seq (m.localExact h).fb) (m.bundleAF.seq w.formalF) where
  app := m.formalIso h
  natural f := m.formalObjIso_nat h (R.obj.map f)

def formalBdAI : AI (v.formalBd.seq (m.localExact h).bf) (m.bundleAF.seq w.formalBd) where
  app A := (bd _).iso (m.formalIso h A)
  natural {A B} f := by
    change (m.localExact h).bmap ((bd _).map _) ≫ₐ (bd _).map _ =
      (bd _).map _ ≫ₐ (bd _).map _
    erw [AF.LocalExact.bmap_bd, ← AF.map_seq, ← AF.map_seq]
    exact congrArg (bd _).map ((m.formalAI h).natural f)

@[instance_reducible] def onL : AF v.L w.L := (m.formalBdAI h).imageF

theorem onL_atL {A B : R.B} (f : Mor A B) :
    (m.onL h).map (v.atL.map f) = w.atL.map (m.bundleAF.map f) :=
  (m.formalBdAI h).imageF_map f

def boundedAI : AI (v.bounded.seq (m.localExact h).bf) ((m.onL h).seq w.bounded) :=
  (m.formalBdAI h).imageAI

theorem onL_faithful : (m.onL h).Faithful := by
  intro X Y f g e
  apply v.formalBd.fromImage_faithful
  apply (m.localExact h).bf_faithful (m.onTors_scales h).faithful_one
  have a := (m.boundedAI h).natural f
  have b := (m.boundedAI h).natural g
  apply ((m.boundedAI h).app Y).hom_isIso.cancel_right.mp
  exact a.trans ((congrArg (fun u ↦ _ ≫ₐ w.bounded.map u) e).trans b.symm)

open BF

private theorem bound_congr {C : Ac} [Abel C] [Tau C]
    {A A' B B' : FB C} (a : IsoA A A') (b : IsoA B B')
    {f : Mor (bd C A) (bd C B)} {g : Mor (bd C A') (bd C B')}
    (e : f ≫ₐ (bd C).map b.hom = (bd C).map a.hom ≫ₐ g) (t : ℝ) :
    Bound g t ↔ Bound f t := by
  constructor
  · intro k
    have r := ((bound_bd a.hom).seq k).seq (bound_bd b.inv)
    rw [← e,Mor.seq_assoc, ← AF.map_seq] at r
    simpa using r
  · intro k
    have r := (bound_bd a.inv).seq (k.seq (bound_bd b.hom))
    rw [e, ← Mor.seq_assoc, ← AF.map_seq] at r
    simpa using r

theorem onL_hasBound {X Y : v.L} (f : Mor X Y) (t : ℝ) :
    w.HasBound ((m.onL h).map f) t ↔ v.HasBound f t :=
  (bound_congr (m.formalIso h _) (m.formalIso h _) ((m.boundedAI h).natural f) t).trans
    ((m.localExact h).bmap_bound (m.onTors_scales h) _ t)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
