module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.FrobLayers
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PushSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Jet

/-! Jet layer lemmas for carriers along paths. -/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Path

open Endpoint

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} (R : P.Path)
variable {j m : ℕ}

lemma reg_jetT (j : ℕ) : (1 : (R.Jet j).Line).Reg (R.jetT j) := by
  simpa only [map_one] using R.reg_t.pull (R.jetι j)

lemma layers (hj : 0 < j)
    {M : ((R.jetF j).D m).Mod} (hM : M.VB) :
    ModSh.IterExt ((M.pb (R.closedD hj m)).fwd (R.closedD hj m)) j M := by
  apply (hM.powFlat_scalar R.powFlat_jetD).iterExt hj _ (R.hyp_closedD hj m)
  simpa only [map_one] using (R.reg_jetT j).pull ((R.jetF j).ι m)

variable [Fact (ringChar k).Prime] (q : ℕ)
local notation "p" => ringChar k

@[reassoc] lemma closed_jetFrob (hj : 0 < j) :
    R.closed (mul_pow_pos' hj q) ≫ R.jetFrob q j =
      P.X.iterateFrobenius p (P.π.charP p) q ≫ R.closed hj := by
  rw [← cancel_mono (R.jetι j), Category.assoc, Scheme.thickFrob_ι,
    closed_jetι_assoc, Category.assoc, closed_jetι]
  exact Scheme.iterateFrobenius_naturality ..

@[reassoc] lemma closedD_jetFrobD (hj : 0 < j) (m : ℕ) :
    R.closedD (mul_pow_pos' hj q) (m * p ^ q) ≫ R.jetFrobD q j m =
      P.frobD q m ≫ R.closedD hj m := by
  rw [← cancel_mono ((R.jetF j).ι m), Category.assoc, jetFrobD_ι,
    (R.closedDSq _ _).w_assoc, closed_jetFrob, Category.assoc, (R.closedDSq _ _).w,
    Scheme.thickFrob_ι_assoc]

lemma layers_frobD (hj : 0 < j)
    {M : ((R.jetF (j * p ^ q)).D (m * p ^ q)).Mod} (hM : M.VB) :
    ModSh.IterExt (((M.pb (R.closedD (mul_pow_pos' hj q) _)).fwd (P.frobD q m)).fwd
      (R.closedD hj m)) (j * p ^ q) (M.fwd (R.jetFrobD q j m)) := by
  have hf : Topology.IsClosedEmbedding (R.jetFrobD q j m) :=
    Scheme.isClosedEmbedding_over (R.X.thickFrob_isClosedEmbedding ..) (R.jetFrobD_ι q j m)
  exact ((R.layers (mul_pow_pos' hj q) hM).fwd_closed hf).equiv_layer
    ((ModSh.fwdComp ..).trans ((ModSh.fwdCongr _ (R.closedD_jetFrobD q hj m)).trans
      (ModSh.fwdComp ..).symm))

lemma layers_jetFrob (hj : 0 < j)
    {M : (R.Jet (j * p ^ q)).Mod} (hM : M.VB) :
    ModSh.IterExt ((M.pb (R.closed (mul_pow_pos' hj q))).fwd
      (P.X.iterateFrobenius p (P.π.charP p) q)) (p ^ q)
      ((M.fwd (R.jetFrob q j)).pb (R.closed hj)) := by
  apply (hM.powFlat_scalar R.powFlat_jet).fwd_layer_induction hM.fp.qc (R.reg_jetT _)
    (R.X.thickFrob_isClosedEmbedding ..) (R.hyp_closed _) (R.hyp_closed hj)
    (R.closed_jetFrob q hj).symm (R.X.thickFrob_rawMap ..)
    (pow_pos (Fact.out : Nat.Prime p).pos q) (Nat.le_mul_of_pos_left _ hj) (ModSh.IterExt _)
  · exact fun e h => h.equiv e
  · exact ModSh.IterExt.add
  · intro i _
    rw [map_one, one_zpow, ModSh.twist_one]
    exact .refl _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Path
