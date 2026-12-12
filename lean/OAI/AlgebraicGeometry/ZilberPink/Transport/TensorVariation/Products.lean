module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.TupleVariation
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Horizontal
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization
import OAI.NumberTheory.Transcendence.Groups.RSys.Block
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex

/-!
Combining veneers on product geometry.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec
open VariationTuple Filter
open scoped Kronecker
variable {O P : VariationTuple}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open FormalFlags

private lemma good {P : Pairing n} {F : ModuleFlag ℂ n} (h : P.Positive F) : F.Good := by
  obtain ⟨_,_,fr⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive h
  rw [← fr.framed_eq]; exact ModuleFlag.frame_good fr.isUnit _

namespace Smooth

private lemma extB (p q : Pairing n) (Q : p.Q = q.Q) (L : p.L = q.L) : p = q := by
  cases p; cases q; congr

private lemma dg (B : Pairing n) (g : GL n ℂ) (h : B.Q = g.val) :
    B.dual.Q = (glDual g).val := by
  rw [glDual_val,GeneralLinearGroup.coe_inv, ← h]; rfl

lemma dual_dual (x : Smooth n) : x.dual.dual = x := by
  refine Smooth.ext (OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.dualF_dualF _) (extB x.B.dual.dual _ ?_ rfl) rfl
  let g := x.B.isUnit.unit
  rw [dg _ _ (dg _ g rfl)]
  rfl

lemma dual_unit : (unit n).dual = unit n := by
  refine Smooth.ext ?_ (extB (Pairing.unit n).dual _ ?_ rfl) (map_one glDual)
  · simpa using! OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.dualF_jump 0
  rw [dg _ 1 rfl,map_one]; rfl

lemma dual_sum (x : Smooth n) (y : Smooth m) :
    (x.sum y).dual = x.dual.sum y.dual := by
  refine Smooth.ext (OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.dualF_plus ..)
    (extB (x.B.sum _).dual (x.B.dual.sum _) ?_ rfl) (glDual_glSum ..)
  let g := x.B.isUnit.unit
  let h := y.B.isUnit.unit
  rw [dg _ (glSum (g,h)) rfl, glDual_glSum, glSum_val, ← dg x.B g rfl, ← dg y.B h rfl]
  rfl

lemma dual_tensor (x : Smooth n) (y : Smooth m) (hx : x.Regular) (hy : y.Regular) :
    (x.tensor y).dual = x.dual.tensor y.dual := by
  refine Smooth.ext (OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.dualF_tensor (good hx.positive) (good hy.positive))
    (extB (x.B.tensor _).dual (x.B.dual.tensor _) ?_ rfl) (glDual_glTens ..)
  let g := x.B.isUnit.unit
  let h := y.B.isUnit.unit
  rw [dg _ (glTens (g,h)) rfl, glDual_glTens, glTens_val, ← dg x.B g rfl, ← dg y.B h rfl]
  rfl

end Smooth

namespace TensorPresentation
variable (V : TensorPresentation O n)

private lemma on (g : GL n ℂ) (F : Filtration n) (i) :
    push g.val F i = glSub g (F i) := (glSub_eq_map ..).symm

def dual : TensorPresentation O n where
  B := V.B.dual
  F x := OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.dualF (V.F x)
  tr p := glDual (V.tr p)
  shift e := glDual (V.shift e)
  continuous_tr := continuous_glDual.comp V.continuous_tr
  tr_then p q := by rw [V.tr_then,map_mul]
  tr_sail p a := by rw [V.tr_sail p a,map_one]
  tr_shift e := by rw [V.tr_shift,integer,map_glDual]
  isom e := by
    rw [integer,map_glDual]
    exact (V.isom e).glDual
  flag e := by
    rw [V.flag e,integer,map_glDual]
    funext i
    rw [on,OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.dualF,on,dotPerp_glSub]; rfl
  positive x := (V.positive x).dual
  horizontal f z h a :=
    by exact (V.horizontal f z h a).dual (.of_forall fun _ => (good (V.positive _)).anti)

lemma Hit.dual [Current] {V : TensorPresentation O n} {φ s τ x} (h : V.Hit φ s τ x) :
    V.dual.Hit φ s τ x.dual := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨f,Smooth.ext rfl rfl (map_glDual ..).symm⟩

end TensorPresentation

namespace VariationTuple

def join (O P : VariationTuple) : VariationTuple where
  J := O.J ⊕ P.J
  t := Sum.elim O.t P.t

def Mark.pair (x : O.Mark) (y : P.Mark) : (O.join P).Mark :=
  fun | .inl j => x j | .inr j => y j

lemma pair_cp : O.cp.pair P.cp = (O.join P).cp :=
  funext (by rintro (_|_) <;> rfl)

lemma Cheap.pair {x : O.Mark} {y : P.Mark} {k} (hx : O.Cheap x k) (hy : P.Cheap y k) :
    (O.join P).Cheap (x.pair y) k := fun | .inl j => hx j | .inr j => hy j

lemma Step.pair {x x' : O.Mark} {y y' : P.Mark} (hx : O.Step x x') (hy : P.Step y y') :
    (O.join P).Step (x.pair y) (x'.pair y') := fun | .inl j => hx j | .inr j => hy j

lemma Along.pair {φ} {x x' : O.Mark} {y y' : P.Mark} (hx : O.Along φ x x') (hy : P.Along φ y y') :
    (O.join P).Along φ (x.pair y) (x'.pair y') := fun | .inl j => hx j | .inr j => hy j

def RayLift.pair {φ s τ} (x : O.RayLift φ s τ) (y : P.RayLift φ s τ) :
    (O.join P).RayLift φ s τ := fun | .inl j => x j | .inr j => y j

variable {x y : (O.join P).Mark} {φ : ℂ →+* ℂ}

abbrev Mark.l (x : (O.join P).Mark) : O.Mark := fun j => x (.inl j)
abbrev Route.l (p : (O.join P).Route x y) : O.Route x.l y.l := fun j => p (.inl j)
lemma Along.l (e : (O.join P).Along φ x y) : O.Along φ x.l y.l := fun j => e (.inl j)

abbrev Mark.r (x : (O.join P).Mark) : P.Mark := fun j => x (.inr j)
abbrev Route.r (p : (O.join P).Route x y) : P.Route x.r y.r := fun j => p (.inr j)
lemma Along.r (e : (O.join P).Along φ x y) : P.Along φ x.r y.r := fun j => e (.inr j)

private lemma restrictRoutes {x y : O.Mark} {J : Type} (f : J → O.J) :
    Continuous (fun p : O.Route x y => fun j => p (f j)) :=
  continuous_pi fun _ => continuous_apply _

private lemma cl : Continuous (fun p : (O.join P).Route x y => p.l) :=
  restrictRoutes (x:=x) (y:=y) Sum.inl
private lemma cr : Continuous (fun p : (O.join P).Route x y => p.r) :=
  restrictRoutes (x:=x) (y:=y) Sum.inr

end VariationTuple

namespace TensorPresentation
variable (V : TensorPresentation O n) (W : TensorPresentation P m)

private lemma pl (g : GL n ℂ) (h : GL m ℂ) (F : ModuleFlag ℂ n) (G : ModuleFlag ℂ m) :
    ModuleFlag.plus (push g.val F) (push h.val G) = push (glSum (g,h)).val (F.plus G) := by
  ext i v
  rw [ModuleFlag.mem_plus,on,on,on,mem_glSub,mem_glSub,mem_glSub,glSum_inv_val,
    fromBlocks_mulVec,ModuleFlag.mem_plus]
  simp

def sum : TensorPresentation (O.join P) (n ⊕ m) where
  B := V.B.sum W.B
  F x := ModuleFlag.plus (V.F x.l) (W.F x.r)
  tr p := glSum (V.tr p.l,W.tr p.r)
  shift e := glSum (V.shift e.l,W.shift e.r)
  continuous_tr := by
    exact continuous_glSum.comp
      ((V.continuous_tr.comp cl).prodMk (W.continuous_tr.comp cr))
  tr_then p q := by
    rw [← map_mul,Prod.mk_mul_mk,← V.tr_then,← W.tr_then]
    rfl
  tr_sail p s := by
    rw [V.tr_sail p.l (fun j => s (.inl j)),W.tr_sail p.r (fun j => s (.inr j))]
    exact map_one _
  tr_shift e := by
    rw [integer,map_glSum,← V.tr_shift,← W.tr_shift]
    rfl
  isom e := by rw [integer,map_glSum]; exact (V.isom e.l).sum (W.isom e.r)
  flag e := by
    rw [V.flag e.l,W.flag e.r,integer,map_glSum]
    exact pl ..
  positive x := (V.positive _).sum (W.positive _)
  horizontal f z h a := by
    have v := V.horizontal (fun x => (f x).l) z
      (continuousAt_pi.mpr fun j => continuousAt_pi.mp h (.inl j)) (fun j => a (.inl j))
    have w := W.horizontal (fun x => (f x).r) z
      (continuousAt_pi.mpr fun j => continuousAt_pi.mp h (.inr j)) (fun j => a (.inr j))
    exact v.sum w

lemma Hit.sum [Current] {V : TensorPresentation O n} {W : TensorPresentation P m} {φ s τ x y}
    (v : V.Hit φ s τ x) (w : W.Hit φ s τ y) :
    (V.sum W).Hit φ s τ (x.sum y) := by
  obtain ⟨f,rfl⟩ := v
  obtain ⟨g,rfl⟩ := w
  exact ⟨f.pair g,Smooth.ext rfl rfl (map_glSum _ (V.tr f.route) (W.tr g.route)).symm⟩

def tensor : TensorPresentation (O.join P) (n × m) where
  B := V.B.tensor W.B
  F x := ModuleFlag.tensor (V.F x.l) (W.F x.r)
  tr p := glTens (V.tr p.l,W.tr p.r)
  shift e := glTens (V.shift e.l,W.shift e.r)
  continuous_tr := by
    exact continuous_glTens.comp
      ((V.continuous_tr.comp cl).prodMk (W.continuous_tr.comp cr))
  tr_then p q := by
    rw [← map_mul,Prod.mk_mul_mk,← V.tr_then,← W.tr_then]
    rfl
  tr_sail p s := by
    rw [V.tr_sail p.l (fun j => s (.inl j)),W.tr_sail p.r (fun j => s (.inr j))]
    exact map_one _
  tr_shift e := by
    rw [integer,map_glTens,← V.tr_shift,← W.tr_shift]
    rfl
  isom e := by rw [integer,map_glTens]; exact (V.isom e.l).tensor (W.isom e.r)
  flag e := by
    rw [V.flag e.l,W.flag e.r,integer,map_glTens]
    exact (ModuleFlag.map_tensor ..).symm
  positive x := (V.positive _).tensor (W.positive _)
  horizontal f z h a := by
    have v := V.horizontal (fun x => (f x).l) z
      (continuousAt_pi.mpr fun j => continuousAt_pi.mp h (.inl j)) (fun j => a (.inl j))
    have w := W.horizontal (fun x => (f x).r) z
      (continuousAt_pi.mpr fun j => continuousAt_pi.mp h (.inr j)) (fun j => a (.inr j))
    exact v.tensor w (.of_forall fun _ => V.positive _) (.of_forall fun _ => W.positive _)

lemma Hit.tensor [Current] {V : TensorPresentation O n} {W : TensorPresentation P m} {φ s τ x y}
    (v : V.Hit φ s τ x) (w : W.Hit φ s τ y) :
    (V.tensor W).Hit φ s τ (x.tensor y) := by
  obtain ⟨f,rfl⟩ := v
  obtain ⟨g,rfl⟩ := w
  exact ⟨f.pair g,Smooth.ext rfl rfl (map_glTens _ (V.tr f.route) (W.tr g.route)).symm⟩

end TensorPresentation

end OAI.AlgebraicGeometry.ZilberPink.Transport
