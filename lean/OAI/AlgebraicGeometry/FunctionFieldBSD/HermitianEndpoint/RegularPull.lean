module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundEval
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPull
import Mathlib.Data.Int.Interval
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundTensor

/-!
# Regularity under a fixed pullback

Unlike `regular_pull`, we index here by a fixed map and fixed
regularity. The polarizations need not be related in any way.
Same resolution proof.
-/

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle.Polarized
open ModSh

variable {X Y : Scheme.{0}} {L : X.Line} {K : Y.Line}

public lemma regular_pull_fixed (pol : L.Polarized) (pol' : K.Polarized)
    (f : Y ⟶ X) (b : ℤ) :
    ∃ C : ℤ, ∀ {M : X.Mod}, M.VB → M.Regular L b → (M.pb f).Regular K C := by
  have := pol'.noetherian
  obtain ⟨A, _, res⟩ := pol.regular_resolution (QC.dimBound Y)
  choose D _ reg using fun a : ℤ => (((L ^ (-a)).vb.pb f).fp.exists_regular pol')
  obtain ⟨C, hC⟩ := ((Set.finite_Icc b (b + A)).image D).exists_le
  refine ⟨C, ?_⟩
  intro M v r
  -- As in BoundPull
  refine (res v.fp r).regular v (fun N => N.pb f)
    (fun h => (h.pb f).fp.qc) (fun s _ _ h => ⟨_, _, s.pb h f⟩) ?_
  intro a ha n
  exact (Regular.pi fun _ => (reg a).mono (hC _ ⟨a, ha, rfl⟩)).of_equiv (pbPi _ f).symm

public lemma regular_twist_pull (pol : L.Polarized) (pol' : K.Polarized)
    (f : Y ⟶ X) (b : ℤ) :
    ∃ C : ℤ, ∀ (A : X.Line), A.toMod.Regular L b →
      ∀ {M : Y.Mod} {d : ℤ}, M.QC → M.Regular K d →
        (M.twist (f.lineMap A)).Regular K (d + C) := by
  obtain ⟨C, cp⟩ := pol.regular_pull_fixed pol' f b
  obtain ⟨D, _, t⟩ := pol'.regular_tensor
  refine ⟨C + D, ?_⟩
  intro A h M d q r
  rw [← add_assoc, add_comm d]
  exact (t (f.lineMap A).vb ((cp A.vb h).of_equiv (pbLine ..)) q r).of_equiv
    (M.tensorTwist _)

end OAI.NumberTheory.Transcendence.LineBundle.Polarized
