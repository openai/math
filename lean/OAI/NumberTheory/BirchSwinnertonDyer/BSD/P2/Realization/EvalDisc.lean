module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalDisc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.AdicIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Evaluation, discrete realizations, and denominators
-/

namespace BSD.P2.Realization
open Log P3 P3.CoeffMod P3.Vol SharedCat

variable (R : Realization)

lemma integral_evalLat : Lat.IntegralFunctor R.evalLat :=
  Lat.integral_evalRaw R.W.actA R.W.integral_actA

abbrev evalDisc := Lat.discFunctor R.evalLat R.integral_evalLat

abbrev discFrame (X : Raw R.A) : Raw.Frame R.W.actDisc X :=
  Lat.discFrame R.W.actA R.W.integral_actA X

variable {X Y : Raw R.A}

lemma discFrame_map (f : X ⟶ Y) :
    (R.discFrame X).map (R.discFrame Y) f = R.evalDisc.map f :=
  Lat.discFrame_map R.W.actA R.W.integral_actA f

lemma matches_Z (a : R.A) :
    (R.W.actDisc a).coeHom ≫ 𝟙 _ = 𝟙 _ ≫ (R.act EW.Z a).coeHom := by
  rw [Category.comp_id,Category.id_comp, act_Z]
  rfl

def discIso (X : Raw R.A) :
    (R.evalLat.obj X).disc ≅ (R.eval.obj EW.Z).obj X :=
  (R.discFrame X).transportIso (R.evalFrame EW.Z X) (.refl _) (fun _ _ => R.matches_Z _)

@[reassoc]
lemma incl_discIso (i : X.shape) :
    (R.discFrame X).incl i ≫ (R.discIso X).hom = (R.evalFrame EW.Z X).incl i :=
  ((R.discFrame X).incl_transport (R.evalFrame EW.Z X) (𝟙 _)
    (fun _ _ => R.matches_Z _) i).trans (Category.id_comp _)

@[reassoc]
lemma discIso_proj (i : X.shape) :
    (R.discIso X).hom ≫ (R.evalFrame EW.Z X).proj i = (R.discFrame X).proj i :=
  ((R.discFrame X).transport_proj (R.evalFrame EW.Z X) (𝟙 _)
    (fun _ _ => R.matches_Z _) i).trans (Category.comp_id _)

@[reassoc]
lemma discIso_natural (f : X ⟶ Y) :
    (R.evalLat.map f).disc (R.integral_evalLat f) ≫ (R.discIso Y).hom =
      (R.discIso X).hom ≫ (R.eval.obj EW.Z).map f := by
  change R.evalDisc.map f ≫ _ = _
  rw [← R.discFrame_map]
  exact Raw.Frame.transport_natural _ _ (R.evalFrame EW.Z X) (R.evalFrame EW.Z Y)
    (𝟙 _) (fun _ _ => R.matches_Z _) (fun _ _ => R.matches_Z _) f (fun _ _ => R.matches_Z _)

def evalDiscIso : R.evalDisc ≅ R.eval.obj EW.Z :=
  NatIso.ofComponents R.discIso R.discIso_natural

variable (m : ℕ)

def redIso (X : Raw R.A) :
    Adic.Red m (R.evalLat.obj X).disc ≅ (R.eval.obj (cyc m)).obj X :=
  (Adic.Red.functor m).mapIso (R.discIso X) ≪≫ adicIso (R.eval.flip.obj X) m

@[reassoc]
lemma mk_redIso (X : Raw R.A) :
    Adic.mk m _ ≫ (R.redIso m X).hom =
      (R.discIso X).hom ≫ (R.eval.map (toCyc m)).app X := by
  change _ ≫ Adic.Red.map m _ ≫ _ = _
  rw [Adic.Red.mk_map_assoc]
  congr 1; exact mk_adicIso (R.eval.flip.obj X) m

@[reassoc]
lemma redIso_natural (f : X ⟶ Y) :
    Adic.Red.map m ((R.evalLat.map f).disc (R.integral_evalLat f)) ≫ (R.redIso m Y).hom =
      (R.redIso m X).hom ≫ (R.eval.obj (cyc m)).map f := by
  rw [← cancel_epi (Adic.mk m _), Adic.Red.mk_map_assoc, R.mk_redIso m Y,
    R.discIso_natural_assoc, (R.eval.map _).naturality, R.mk_redIso_assoc m X]

def evalRedIso :
    R.evalDisc ⋙ Adic.Red.functor m ≅ R.eval.obj (cyc m) :=
  NatIso.ofComponents (R.redIso m) (R.redIso_natural m)

@[reassoc]
lemma restrict_redIso {m n : ℕ} (h : m ∣ n) (X : Raw R.A) :
    Adic.Red.restrict h _ ≫ (R.redIso m X).hom =
      (R.redIso n X).hom ≫ (R.eval.map (CoeffMod.cast h)).app X := by
  rw [← cancel_epi (Adic.mk n _), Adic.Red.mk_restrict_assoc, R.mk_redIso,
    R.mk_redIso_assoc, ← NatTrans.comp_app, ← R.eval.map_comp, toCyc_cast]

theorem erk_eval_denom [NeZero m] (f : X ⟶ Y) :
    erk ((R.eval.obj (cyc m)).map f) = ((m : ℚ)⁻¹ • R.evalLat.map f).denom := by
  rw [← erk_epi_comp (R.redIso m X).hom, ← R.redIso_natural, erk_comp_mono]
  exact Lat.Hom.erk_red_map _ _ _ (NeZero.pos _)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
