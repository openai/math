module

public import OAI.NumberTheory.BSD.C07.Local.Cube.Mixed

public import OAI.NumberTheory.BSD.C07.Local.Frob.API
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C12.Test.API
import OAI.NumberTheory.BSD.C03.Coord.Global
import OAI.NumberTheory.BSD.AG.Widths.Sq

/-!
# The common mixed entry

On the Frobenius module, evaluate H at positive diagonal widths.
Cut out the resulting two-by-two quaternionic matrix. Its off-diagonal
entry does not depend on widths and gives the trace.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Frob.Twin

open scoped Quaternion
open RankCircuits RankCircuits.EC ShaFiniteness Stage Obj Local

variable {S : ArithSys} {E : Geo} {P : S.A.Point} {p : Nat.Primes}
  {e : Pad p} {x z : Axis} (T : Twin S E P e x z)
  {R : Probes E P.D}

def coeff (R : Probes E P.D) : ℍ := (R.H T.Z 0).entry x z

theorem regular_Z : T.Z.Regular (P.pushKLin S.k) :=
  ⟨T.linear,(T.good zero_lt_one zero_lt_one).hasGood⟩

variable [EP.EulerAPI]

theorem volume_Z {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    T.Z.volEuler (diagW x z a b) = (p.val : ℝ) * a + b := by
  rw [T.Z.volEuler_eval (T.good ha hb),
    AdditiveInvariant.vol.iso (T.right ha hb),
    horizontal, P.vol_obj, Horiz.Z, S.coord.rank_obj, Horiz.rank_unarySpace _ S.coord.large,
    rightW]
  push_cast
  exact max_eq_left (by positivity)

variable (h : R.Rules (P.pushKLin S.k))
  (hx : x.div = true) (hz : z.div = true)

include h hx hz

theorem mixed {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    Mixed x z p.val (T.coeff R) (R.H T.Z (diagW x z a b)) := by
  have hw := (T.good ha hb).valid.2
  constructor
  · have h' := h.volEuler_add_smul_sq T.regular_Z hw (by simp) hx 1
    have e : diagW x z a b + x.sq = diagW x z (a+1) b := by
      rw [diagW, diagW, add_smul, one_smul, add_right_comm]
    rw [one_smul, e, T.volume_Z (by positivity) hb, T.volume_Z ha hb] at h'
    push_cast at h'
    linarith only [h']
  · have h' := h.volEuler_add_smul_sq T.regular_Z hw (by simp) hz 1
    have e : diagW x z a b + z.sq = diagW x z a (b+1) := by
      rw [diagW, diagW, add_smul, one_smul, add_assoc]
    rw [one_smul, e, T.volume_Z ha (by positivity), T.volume_Z ha hb] at h'
    push_cast at h'
    linarith only [h']
  · rw [show diagW x z a b = 0 + (a : ℝ) • x.sq + (b : ℝ) • z.sq by
      simp [Rat.cast_smul_eq_qsmul, diagW]]
    have rd := h.reads T.regular_Z
    change (R.H _ _).entry x z = _
    rw [(rd _).add_sq_entry_right (rd _), (rd 0).add_sq_entry (rd _)]
    rfl

theorem coeff_bound : ‖T.coeff R‖^2 ≤ (p.val : ℝ) :=
  (T.mixed h hx hz zero_lt_one zero_lt_one).bound
    (h.H_pos T.linear (T.good zero_lt_one zero_lt_one))

theorem coeff_re (cx : x.color = .E) (cz : z.color = .E) :
    2 * (T.coeff R).re = frobTrace E p := by
  have h16 : (0:ℚ) < 16 := by decide
  have hw := (T.good h16 h16).valid.2
  have hr : RealRowIn {x,z} .E (x.row - z.row) :=
    (RealRowIn.axis (by simp) cx hx).sub (.axis (by simp) cz hz)
  have hrow := (h.H_diag T.regular_Z hw hr).trans T.trace
  have hm := T.mixed h hx hz h16 h16
  rw [MarkRow.toQ_sub, Axis.toQ_row, Axis.toQ_row,
    QPair.diag_sub, hm.diagX, hm.diagZ, hm.off] at hrow
  linarith only [hrow]

end OAI.NumberTheory.BSD.C07.Frob.Twin
