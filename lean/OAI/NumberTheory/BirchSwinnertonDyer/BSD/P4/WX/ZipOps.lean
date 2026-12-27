module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PositiveOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure

/-!
# The two-way zipper with shifted prices

Ambient operations. In particular ascent vanishes on a simple bead
if the weights are strictly positive; its shifted version can survive,
and will be used together with the down arrow.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Bead

variable {C : Context} (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec) (V : Primary)

@[expose] public noncomputable section

abbrev zipUp (m : ℕ) (i : W.α) :
    WOp (W.beadPlus r V s.lo i) (W.beadPlus r V s.hi i) :=
  .rollFee (.plus V) r s.hi s.lo m

abbrev zipDown (n : ℕ) (i : W.α) :
    WOp (W.beadPlus r V s.hi i) (W.beadPlus r V s.lo i) :=
  .rollFee (.plus V) r s.lo s.hi n

end

variable (l : W.Loose (.clear _))

include l

public theorem works_zipUp (m : ℕ) {k : ℤ} (w : V.obj.DRWeights m k) :
    W.station.Works .glob (-(m • (W.beadCut h r s).val)) (W.zipUp r s V m) := by
  rw [W.coe_beadCut_one]
  exact l.shift_up V r h s.lt.le m w

public theorem works_zipDown (n : ℕ) (w : V.obj.DRWeights 0 n) :
    W.station.Works .glob (n • (W.beadCut h r s).val) (W.zipDown r s V n) := by
  rw [W.coe_beadCut_one]
  exact l.shift_down V r h s.lt.le n w

include h

public theorem beadAsc_trivial (w : V.obj.DRWeights 0 0) :
    IsIso (W.beadAsc r s V) := by
  have d := W.works_zipDown h r s V l 0 (by simpa using w)
  rw [zero_smul] at d
  have u := W.bead_works_cutoff h r s V
  exact ⟨_, u.eval0_inv d (by simp [beadCutoffOp, zipDown]),
    d.eval0_inv u (by simp [zipDown])⟩

public theorem beadAsc_zero {k : ℤ} (w : V.obj.DRWeights 1 k) :
    QSlot.map [W.beadCut h r s] (W.beadAsc r s V) = 0 := by
  have u := W.works_zipUp h r s V l 1 (by simpa using w)
  rw [one_smul] at u
  have t : -(W.beadCut h r s).val ≤ 0 := neg_nonpos.mpr (W.beadCut h r s).prop
  let f : Sat (W.XG (.clear _) (W.beadPlus r V s.lo))
      (W.XG (.clear _) (W.beadPlus r V s.hi)) (-(W.beadCut h r s).val) :=
    W.station.evalX _ (W.zipUp r s V 1)
  have e : W.beadAscSat r s V = f.relax t :=
    ((W.bead_works_cutoff h r s V).eval_eq (u.relax t)
      (by simp [beadCutoffOp, zipUp])).trans (u.has.eval_relax t)
  rw [← beadAscSat_nat, ← Sat.nat_qslot, e, f.qslot_relax_eq_zero t (by simp)]
  rfl

public theorem beadInverted_low (w : V.obj.DRWeights 0 1) :
    (W.beadAscSat r s V).InvertedBy
      (W.station.evalX (W.beadCut h r s).val (W.zipDown r s V 1)) := by
  have d := W.works_zipDown h r s V l 1 (by simpa using w)
  rw [one_smul] at d
  exact (W.bead_works_cutoff h r s V).invertedBy d
    (add_nonneg le_rfl (W.beadCut h r s).prop)
    (by simp [beadCutoffOp, zipDown]) (by simp [beadCutoffOp, zipDown])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
