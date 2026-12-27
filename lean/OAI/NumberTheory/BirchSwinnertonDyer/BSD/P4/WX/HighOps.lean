module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PositiveOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RollWorks

/-!
# Inverting bead ascent at the height price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat Bead _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec) (V : Primary)

abbrev beadRollOp (i : W.α) :
    WOp (W.beadPlus r V s.hi i) (W.beadPlus r V s.lo i) :=
  .rollFee (.plus V) r s.lo s.hi V.height

theorem bead_works_height :
    W.station.Works .glob (V.height • (W.beadCut h r s).val) (W.beadRollOp r s V) := by
  rw [W.coe_beadCut_one]
  exact W.works_height h (.plus V) r (c := fun _ => s.lo) (d := fun _ => s.hi)
    (Lin.const ..) (Lin.const ..) (.inl fun _ => (Letter.before_plus ..).mpr s.lt.le)

abbrev beadRollHigh :
    Sat (W.XG (.clear _) (W.beadPlus r V s.hi))
      (W.XG (.clear _) (W.beadPlus r V s.lo)) (V.height • (W.beadCut h r s).val) :=
  W.station.evalX _ (W.beadRollOp r s V)

theorem beadAscSat_inverted_high :
    (W.beadAscSat r s V).InvertedBy (W.beadRollHigh h r s V) :=
  (W.bead_works_cutoff h r s V).invertedBy (W.bead_works_height h r s V)
    (add_nonneg le_rfl (nsmul_nonneg (W.beadCut h r s).prop _))
    (by simp [beadCutoffOp,beadRollOp])
    (by simp [beadCutoffOp,beadRollOp])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
