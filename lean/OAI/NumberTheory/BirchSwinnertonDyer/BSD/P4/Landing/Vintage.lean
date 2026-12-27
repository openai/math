module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Chime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalDisc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties

/-!
# Finite-place calibration

The finite realization agrees with the matrix of tower operators on
ordinary adic realizations, via calibration on source and target from
integral raws.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 P3 Vol Sound Shore Log SharedCat

set_option maxHeartbeats 30000

variable {R : Realization} (p : Nat.Primes)

/-- Calibration on an integral raw. -/
abbrev mount (X : Raw R.A) : (R.evalLat.obj X).adic p ≅ berg p X :=
  (flotilla R p).calibration.iso _ (fitEval R X)

namespace Vintage

/-! ## From core unit to integral realization -/

variable (X : Raw R.A)

def trail : (R.evalLat.obj X).unit p ≅ (power R p).obj X :=
  starSolo R p X ≪≫ ((opening R p).app X).symm

@[reassoc]
lemma trail_open :
    (trail p X).hom ≫ (opening R p).hom.app X = (starSolo R p X).hom := by
  rw [trail, Iso.trans_hom, Iso.symm_hom, assoc]
  erw [Iso.inv_hom_id, comp_id]

lemma trail_shell :
    (trail p X).hom ≫ (shell p X).i = (R.evalLat.obj X).unitι p ≫ (mount p X).hom := by
  refine (trail_open_assoc p X ((dolphin R p).moor.tie.app (hullCore R X))).trans ?_
  exact ((dolphin R p).solo X).symm

lemma trail_π (n : ℕᵒᵖ) :
    (trail p X).hom ≫ sampleπ p X n =
      Adic.Hat.π p (R.evalLat.obj X).disc n.unop ≫ (R.redIso (p.val ^ n.unop) X).hom := by
  let Y := Stow.lower (Keel.solo .H _ (fitEval R X))
  have red : ((heartCurrents R p).hom.app X).app n =
      (R.redIso (p.val ^ n.unop) X).inv ≫ ((spray R.sat p).solo Y ()).hom.app n :=
    streamCore_red R p X n
  erw [← cancel_mono (((heartCurrents R p).hom.app X).app n), assoc, ← opening_π,
    trail_open_assoc, red, assoc, Iso.hom_inv_id_assoc]
  exact seaSolo_π p Y () n

@[reassoc]
lemma dense_π (n : ℕᵒᵖ) :
    Adic.ι p (R.evalLat.obj X).disc ≫ (trail p X).hom ≫ sampleπ p X n =
      (R.discIso X).hom ≫ (R.eval.map (CoeffMod.toCyc (p.val ^ n.unop))).app X := by
  erw [trail_π, Adic.Hat.ι_π_assoc, R.mk_redIso]

/-! ## Coordinate arrows on integral realization -/

def inc (i : X.shape) : R.W.unit p ⟶ (power R p).obj X :=
  Adic.Hat.map p ((R.discFrame X).incl i) ≫ (trail p X).hom

def proj (i : X.shape) : (power R p).obj X ⟶ R.W.unit p :=
  (trail p X).inv ≫ Adic.Hat.map p ((R.discFrame X).proj i)

lemma inc_π (i : X.shape) (n : ℕᵒᵖ) :
    inc p X i ≫ sampleπ p X n =
      R.fcπ p n.unop ≫ (R.evalFrame ((powerTower p).obj n) X).incl i := by
  have h : Adic.Separated p.val ((sampleAt R p n).obj X) :=
    Adic.separated_of_killed n.unop (CoeffMod.map_char (R.eval.flip.obj X) _)
  refine h.hat_ext ?_
  erw [inc, assoc, Adic.Hat.ι_map_assoc, dense_π,
    R.incl_discIso_assoc, R.eval_incl_map, R.ι_fcπ_assoc]
  rfl

lemma proj_π (i : X.shape) (n : ℕᵒᵖ) :
    proj p X i ≫ R.fcπ p n.unop =
      sampleπ p X n ≫ (R.evalFrame ((powerTower p).obj n) X).proj i := by
  have h : Adic.Separated p.val (R.Wmod (p.val ^ n.unop)) :=
    Adic.separated_of_killed n.unop (CoeffMod.map_char R.coeff _)
  rw [← cancel_epi (trail p X).hom, proj, assoc, Iso.hom_inv_id_assoc]
  refine h.hat_ext ?_
  refine (Adic.Hat.ι_map_assoc p _ _).trans ?_
  refine ((R.discFrame X).proj i ≫= R.ι_fcπ p _).trans ?_
  refine Eq.symm <| (dense_π_assoc p X n _).trans ?_
  refine ((R.discIso X).hom ≫= R.eval_map_proj _ i).trans ?_
  exact R.discIso_proj_assoc i _

@[reassoc]
lemma inc_shell (i : X.shape) :
    R.W.unitι p ≫ (Lat.evalIncl R.W.actA X i).adic p ≫ (mount p X).hom =
      inc p X i ≫ (shell p X).i := by
  rw [inc, assoc, trail_shell]
  exact Lat.unitι_adic_assoc p _
    (Lat.integral_evalIncl_of_integral _ R.W.integral_actA _ _) _

lemma proj_shell (i : X.shape) :
    (shell p X).i ≫ (mount p X).inv ≫ (Lat.evalProj R.W.actA X i).adic p =
      proj p X i ≫ R.W.unitι p := by
  rw [← cancel_epi (trail p X).hom, ← assoc, trail_shell, assoc, Iso.hom_inv_id_assoc,
    proj, assoc, Iso.hom_inv_id_assoc]
  exact Lat.unitι_adic p _ (Lat.integral_evalProj ..)

/-! ## Finite realization -/

variable {X} {Y : Raw R.A}

lemma powerFi_entry (f : bell p X ⟶ bell p Y) (i : X.shape) (j : Y.shape) :
    inc p X i ≫ powerFi p f ≫ proj p Y j = (R.fci p (f.matrix j i)).coeHom := by
  refine R.fcπ_ext p fun n => ?_
  rw [assoc, assoc, proj_π p Y j (.op n), R.fci_π]
  erw [← assoc (powerFi p f), powerFi_π,
    assoc (sampleπ p X _), ← assoc (inc p X i), inc_π, assoc (R.fcπ p _)]
  exact R.fcπ p n ≫= rawFiMap_entry p (.op n) f i j

lemma clang_entry (f : bell p X ⟶ bell p Y) (i : X.shape) (j : Y.shape) :
    (Lat.evalIncl R.W.actA X i).adic p ≫ (mount p X).hom ≫ clang p f ≫
      (mount p Y).inv ≫ (Lat.evalProj R.W.actA Y j).adic p =
    (R.fc p (f.matrix j i)).coeHom := by
  refine Frac.hom_ext (Frac.isLocal_obj _ _) ?_
  rw [R.unitι_fc, inc_shell_assoc,
    ← assoc _ (clang p f), clang_shell, assoc, proj_shell, ← powerFi_entry, assoc, assoc]

end Vintage

open Preadditive

variable {X Y : Raw R.A}

/-- Finite realization, via calibration, has the prescribed coordinates. -/
lemma bridgeF_entry (f : X.finite p ⟶ Y.finite p) (i : X.shape) (j : Y.shape) :
    (Lat.evalIncl R.W.actA X i).adic p ≫ (mount p X).hom ≫ bridgeF p f ≫
      (mount p Y).inv ≫ (Lat.evalProj R.W.actA Y j).adic p =
    (R.fc p (f.matrix j i)).coeHom := by
  obtain ⟨m, hm, g, hg⟩ := peal_clear p f
  have : IsIso (m • 𝟙 (R.W.adic p)) :=
    (Frac.isLocal_none_iff _).mp ((R.W.pc_unit p).complete.local_frac p.prop) _ hm
  rw [← cancel_mono (m • 𝟙 (R.W.adic p)), comp_nsmul, comp_nsmul, comp_id, comp_id,
    ← comp_nsmul, ← comp_nsmul, ← nsmul_comp,
    ← clang_eq p hg, Vintage.clang_entry]
  change (R.fc p ((peal p g).matrix j i)).coeHom = _
  rw [hg, Proj.Hom.entry_nsmul, map_nsmul]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
