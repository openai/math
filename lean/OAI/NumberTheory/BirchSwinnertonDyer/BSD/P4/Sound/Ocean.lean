module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Controlled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Sea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Acoustic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalDisc

/-!
# The adic realization on depth over raw matrices

Base change to lattice streams. The acoustic property and singleton
square are stated using coefficient evaluations; this is via the
natural iso identifying evaluation at cyc(m) with reduction modulo m.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Sound
open P2 P3.Vol SharedCat Depth Log

variable (R : Realization) (p : Nat.Primes)

abbrev RawDepth := RCat R.W.tameA .H

/-- The coefficient evaluations, indexed by precision. -/
abbrev powerEval : ℕᵒᵖ ⥤ Raw R.A ⥤ R.sat.RAb :=
  powerTower p ⋙ R.eval

abbrev ferry : RawDepth R ⥤ LatDepth R.sat :=
  (R.W.evalA_rembed (b := true) (fun _ => R.W_isControlled)).functor .H

/-- Integral realization, precision tower version. -/
abbrev streamTower : RawDepth R ⥤ ℕᵒᵖ ⥤ R.sat.RAb :=
  ferry R ⋙ latTower R.sat p

lemma flat_streamTower (X : RawDepth R) : Adic.FlatTower p.val ((streamTower R p).obj X) :=
  flat_latTower _ p _

/-- Integral adic realization. -/
abbrev ocean : RawDepth R ⥤ R.sat.RAb := streamTower R p ⋙ lim

instance : (ocean R p).Additive :=
  inferInstanceAs (ferry R ⋙ sea R.sat p).Additive

abbrev streamAt (n : ℕᵒᵖ) : RawDepth R ⥤ R.sat.RAb :=
  (streamTower R p).flip.obj n

lemma ferry_core_subsingleton (X : Raw R.A) :
    Subsingleton ((ferry R).obj ((RCat.core R.W.tameA .H).obj X)).ι :=
  inferInstanceAs (Subsingleton Unit)

attribute [local instance] ferry_core_subsingleton

structure Speakers where
  acoustic (n) : Acoustic ((powerEval R p).obj n) (streamAt R p n)
  square {m n} (u : m ⟶ n) :
    (acoustic m).Square (acoustic n)
      ((powerEval R p).map u) ((streamTower R p).flip.map u)
  core_red (X : Raw R.A) (n : ℕᵒᵖ) :
    (acoustic n).core.hom.app X = (R.redIso (p.val ^ n.unop) X).inv ≫
      ((spray R.sat p).solo ((ferry R).obj ((RCat.core R.W.tameA .H).obj X)) ()).hom.app n

section

private abbrev reduced (n : ℕᵒᵖ) :=
  R.evalDisc ⋙ Adic.Red.functor (p.val ^ n.unop)

private abbrev compareRed (n : ℕᵒᵖ) : (powerEval R p).obj n ≅ reduced R p n :=
  (R.evalRedIso _).symm

private abbrev reducedMap {m n : ℕᵒᵖ} (u : m ⟶ n) :
    reduced R p m ⟶ reduced R p n where
  app _ := Adic.Red.restrict (pow_dvd_pow _ (leOfHom u.unop)) _
  naturality _ _ _ := Adic.Red.map_restrict ..

private lemma compare_square {m n : ℕᵒᵖ} (u : m ⟶ n) :
    (compareRed R p m).hom ≫ reducedMap R p u =
      (powerEval R p).map u ≫ (compareRed R p n).hom := by
  rw [← cancel_epi (compareRed R p m).inv, Iso.inv_hom_id_assoc,
    ← cancel_mono (compareRed R p n).inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  exact NatTrans.ext (funext fun X => R.restrict_redIso (pow_dvd_pow _ (leOfHom u.unop)) X)

private abbrev preAcoustic (n : ℕᵒᵖ) : Acoustic (reduced R p n) (streamAt R p n) where
  listen X := ((spray _ p).iso ((ferry R).obj X)).app n
  plays f := (spray _ p).plays ((ferry R).map f) n

private lemma pre_square {m n : ℕᵒᵖ} (u : m ⟶ n) :
    (preAcoustic R p m).Square (preAcoustic R p n)
      (reducedMap R p u) ((streamTower R p).flip.map u) :=
  fun X => (((spray _ p).iso ((ferry R).obj X)).hom.naturality u).symm

opaque speakers : Speakers R p := {
  acoustic n := (preAcoustic R p n).pre (compareRed R p n)
  square u := (pre_square R p u).pre _ _ _ (compare_square R p u)
  core_red X n := by
    rw [Acoustic.core_hom]
    simp only [Acoustic.pre, Iso.trans_hom, scaleIso]
    erw [pin_scale_assoc, Spray.solo_hom]
    rfl
}

end

/-- Acoustic identification at finite precision. -/
abbrev streamAcoustic (n : ℕᵒᵖ) : Acoustic ((powerEval R p).obj n) (streamAt R p n) :=
  (speakers R p).acoustic n

lemma stream_square {m n : ℕᵒᵖ} (u : m ⟶ n) :
    (streamAcoustic R p m).Square (streamAcoustic R p n)
      ((powerEval R p).map u) ((streamTower R p).flip.map u) :=
  (speakers R p).square u

instance (n) : (streamAt R p n).Additive :=
  inferInstanceAs (streamTower R p ⋙ (evaluation _ _).obj n).Additive

instance (n) : ((powerEval R p).obj n).Additive :=
  inferInstanceAs (R.eval.obj ((powerTower p).obj n)).Additive

private abbrev coreApp (X : Raw R.A) :
    (powerEval R p).flip.obj X ≅
      (streamTower R p).obj ((RCat.core R.W.tameA .H).obj X) :=
  NatIso.ofComponents (fun n => (streamAcoustic R p n).core.app X)
    (fun u => ((stream_square R p u).core X).symm)

/-- Precision towers identify on singleton depth sequences. -/
def streamCore :
    (powerEval R p).flip ≅ RCat.core R.W.tameA .H ⋙ streamTower R p :=
  NatIso.ofComponents (coreApp R p) (fun f =>
    NatTrans.ext (funext fun n => (streamAcoustic R p n).core.hom.naturality f))

lemma streamCore_hom (X : Raw R.A) (n : ℕᵒᵖ) :
    ((streamCore R p).hom.app X).app n = (streamAcoustic R p n).core.hom.app X := by rfl

/-- The core identification matches the one on lattice depth via reduction. -/
lemma streamCore_red (X : Raw R.A) (n : ℕᵒᵖ) :
    ((streamCore R p).hom.app X).app n = (R.redIso (p.val ^ n.unop) X).inv ≫
      ((spray R.sat p).solo ((ferry R).obj ((RCat.core R.W.tameA .H).obj X)) ()).hom.app n :=
  (streamCore_hom R p X n).trans ((speakers R p).core_red X n)

end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
