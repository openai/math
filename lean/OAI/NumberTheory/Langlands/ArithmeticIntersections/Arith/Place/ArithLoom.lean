module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow
import OAI.NumberTheory.Langlands.Length.LengthBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.Length.Integral

import OAI.NumberTheory.Langlands.TensorPP.PPBasic

public import OAI.NumberTheory.Langlands.FullSub.FullSubExact

public import OAI.NumberTheory.Langlands.Transverse.Loom.Window.FlatLoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Formal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedFormal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope

/-! # Arithmetic tail windows satisfy profile-reading hypotheses -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
open Transverse

variable {R : Arith} (v : Place R) (d : ℝ)

@[expose] public section

abbrev rf := R.obj.seq (v.tailT d)

@[implicit_reducible] def rp {X : R.B} :
    (v.rf d).pp.pred X ≃o (v.redPP (-d) 0).pred X :=
  v.forgetSb

def loom : Loom R.B v.Tors where
  F := v.rf d
  pp := {
    cyl Y _ S := (v.rp d).symm ((v.redTensor (-d) 0).cyl Y (v.rp d S))
    cyl_top Y _ := (v.rp d).injective ((v.redTensor (-d) 0).cyl_top Y)
    cyl_bot Y _ := (v.rp d).injective ((v.redTensor (-d) 0).cyl_bot Y)
    cyl_sup Y _ U V :=
      (v.rp d).injective ((v.redTensor (-d) 0).cyl_sup Y (v.rp d U) (v.rp d V))
    cyl_inf Y _ U V :=
      (v.rp d).injective ((v.redTensor (-d) 0).cyl_inf Y (v.rp d U) (v.rp d V))
    cyl_map Y _ _ f U :=
      (v.rp d).injective ((v.redTensor (-d) 0).cyl_map Y f (v.rp d U))
    cyl_pre Y _ _ f U :=
      (v.rp d).injective ((v.redTensor (-d) 0).cyl_pre Y f (v.rp d U))
    cyl_assoc U Y Z :=
      (v.rp d).injective ((v.redTensor (-d) 0).cyl_assoc (v.rp d U) Y Z)
    cyl_unit U :=
      (v.rp d).injective ((v.redTensor (-d) 0).cyl_unit (v.rp d U))
    cyl_nat g U := (v.redTensor (-d) 0).cyl_nat g (v.rp d U)
  }

end


private theorem roll {X : R.B} (U : Sb ((v.loom d).F X)) :
    ∃ B, ∃ f : Mor B X, U = ((v.loom d).F.map f).range := by
  obtain ⟨B,f,h⟩ := v.red_roll d X (v.rp d U)
  refine ⟨B,f,?_⟩
  rw [← Mor.push_top]; exact (v.rp d).injective h.symm

def joint (X Y : R.B) :
    IsoA ((v.loom d).F X ⊗ₒ (v.loom d).F Y) ((v.loom d).F (X ⊗ₒ Y)) :=
  v.torsSub.liftIso ((v.tailST d).mul _ _)

theorem joint_nat {X X' Y Y' : R.B} (f : Mor X X') (g : Mor Y Y') :
    (v.loom d).F.map f ⊗ₐ (v.loom d).F.map g ≫ₐ (v.joint d _ _).hom =
      (v.joint d _ _).hom ≫ₐ (v.loom d).F.map (f ⊗ₐ g) :=
  (v.tailST d).mul_nat (R.obj.map f) (R.obj.map g)

theorem joint_range {X X' Y Y' : R.B} (f : Mor X X') (g : Mor Y Y') :
    (v.joint d X' Y').hom.push
      (((v.loom d).F.map f).range.tensor ((v.loom d).F.map g).range)
      = ((v.loom d).F.map (f ⊗ₐ g)).range := by
  rw [← Mor.range_tensor,← Mor.range_seq,joint_nat,(v.joint d _ _).hom_epic.range_seq]

private theorem joint_cyl (X Y : R.B) (U : Sb ((v.loom d).F X)) :
    (v.loom d).cyl Y U = (v.joint d X Y).hom.push (U.tensor ⊤) := by
  obtain ⟨B,f,rfl⟩ := roll v d U
  have h := (v.loom d).pp.cyl_map Y f ⊤
  rw [TensorPP.cyl_top] at h
  change (v.loom d).cyl Y (((v.loom d).F.map f).push ⊤) = ((v.loom d).F.map _).push ⊤ at h
  rw [Mor.push_top,Mor.push_top] at h
  rw [h, ← joint_range,AF.map_aid,Mor.range_aid]

private theorem joint_lcyl (X Y : R.B) (U : Sb ((v.loom d).F Y)) :
    (v.loom d).lcyl X U = (v.joint d X Y).hom.push ((⊤ : Sb _).tensor U) := by
  obtain ⟨B,f,rfl⟩ := roll v d U
  have h := (v.loom d).pp.lcyl_map X f ⊤
  rw [TensorPP.lcyl_top] at h
  change (v.loom d).lcyl X (((v.loom d).F.map f).push ⊤) = ((v.loom d).F.map _).push ⊤ at h
  rw [Mor.push_top,Mor.push_top] at h
  rw [h, ← joint_range,AF.map_aid,Mor.range_aid]

attribute [local instance] SlopeWork.bound

public theorem loom_bound (e : v.Eval) : e.length.DepthBounded := inferInstance

public theorem profile_local (e : v.Eval) (X : v.Tors) :
    e.length.profile X = e.slope (v.forget X) := by
  funext t
  rw [Eval.slope,← SlopeWork.compat, ((e.length.hasDerivWithinAt_h X (le_max_right t 0)).mono
    Set.Ioi_subset_Ici_self).derivWithin (uniqueDiffWithinAt_Ioi _)]
  simp

variable [SlopeTensor R]

private theorem separation : Depths.Separating (Eval.length (v := v)) where
  nonempty := by infer_instance
  sep {X S T} h k := by
    have a : (Langlands.len v.Tors).sb S = (Langlands.len v.Tors).sb T := by
      change v.len (v.forget S.obj) = v.len (v.forget T.obj)
      rw [← v.integral_len (v.forget_local _),← v.integral_len (v.forget_local _)]
      congr 1; funext e; exact k e
    by_contra n
    exact ((len_faithful v.Tors).sb_strictMono X (lt_of_le_of_ne h n)).ne a
  law i := {
    tensor X Y t := by
      rw [profile_local,profile_local,profile_local]
      exact i.slope_tensor _ _ _
    kill {X Y d} hx := by
      have aux (X : v.Tors) : Depths.Killed d X ↔ v.Killed (max d 0) (v.forget X) := by
        rw [killed_forget _ (le_max_right ..)]
        rcases le_total 0 d with hd|hd
        · rw [max_eq_left hd]
        · unfold Depths.Killed
          rw [max_eq_right hd,Depths.D_nonpos hd,Depths.D_nonpos le_rfl]
      exact (aux _).mpr (((aux _).mp hx).tensor_right (v.forget Y))
  }

private theorem linear (X : R.Bundle) (i : v.Eval) (t : ℝ) :
    i.length.h ((v.loom d).F X) t = max (min t d) 0 * X.rank := by
  rw [SlopeWork.compat]
  change i.trace (v.reduce (-d) 0 X.obj) _ = _
  rw [i.trace_reduce,i.trace_bundle,zero_sub,neg_neg,mul_comm]

public theorem loom_window (hd : 0 < d) : (v.loom d).Window d Eval.length where
  pos := hd
  sep := separation v
  flat X i := {
    killed := (v.killed_forget hd.le _).mp (v.killed_tail hd.le (R.obj X))
    linear := ⟨_, linear v d X i⟩
  }
  tensor X Y := ⟨joint ..,joint_cyl v d X Y,joint_lcyl v d X Y⟩

public theorem loom_profile (hd : 0 < d) (i : v.Eval) (X : R.Bundle) :
    i.length.profile ((v.loom d).F X) 0 = X.rank := by
  rw [i.length.profile_of_linear (linear v d X i),max_self,ite_eq_left hd]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
open scoped Ac

variable {R : Arith} (v : Place R) (a b : ℝ)

public def shunt (X : R.B) :
    Sb ((v.loom (b-a)).F X) ≃o Sb (v.red a b X) :=
  (v.rp (b-a)).trans (v.translate (by simp [width]) (R.obj X))

variable {X Y : R.B}

public theorem shunt_map (f : Mor X Y) (U : Sb ((v.loom (b-a)).F X)) :
    v.shunt a b _ (((v.loom _).F.map f).push U) =
      ((v.red a b).map f).push (v.shunt a b _ U) :=
  v.translate_push _ (R.obj.map f) (v.rp (b-a) U)

public theorem shunt_cyl (Y : R.B) (U : Sb ((v.loom (b-a)).F X)) :
    v.shunt a b _ ((v.loom _).cyl Y U) =
      (v.redTensor a b).cyl Y (X := X) (v.shunt a b _ U) := by
  obtain ⟨B,f,rfl⟩ := roll v _ U
  rw [← Mor.push_top, Transverse.Loom.cyl_push,shunt_map,shunt_map,
    show (v.loom _).cyl Y (X := B) ⊤ = ⊤ from (v.loom _).pp.cyl_top _,map_top,map_top]
  have h := (v.redTensor a b).cyl_map Y f ⊤
  rw [TensorPP.cyl_top] at h
  exact h.symm

public theorem shunt_slope [TraceKit R] (e : v.Eval) (U : Sb ((v.loom (b-a)).F X)) :
    e.slope (v.shunt a b _ U).obj = e.length.profile U.obj := by
  let S : Sb (v.red (-(b-a)) 0 X) := v.rp (b-a) U
  have h : (v.forget.map U.incl).range = S.incl.range := by
    rw [Sb.range_incl]
    change v.forget.sub _ = _
    rw [forget_sub]; rfl
  let j := Mor.Monic.iso (f := v.forget.map U.incl) U.incl_monic S.incl_monic h
  have tr : e.trace (v.shunt a b _ U).obj = e.trace (v.forget U.obj) := by
    funext t
    let L := v.lineBundle (b - 0)
    have l : L.rank = 1 := R.rank_unit
    let f : IsoA (v.shunt a b _ U).obj (L.obj ⊗ₒ S.obj) :=
      (v.translateObjIso (c := a) (d := b) (by simp [width])
        (add_sub_cancel 0 b) S).trans (tBraid _ _)
    rw [e.trace_iso f,e.trace_tensor_bundle,l,one_mul,e.trace_iso j]
  rw [profile_local]
  funext t
  simp only [Eval.slope,tr]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
