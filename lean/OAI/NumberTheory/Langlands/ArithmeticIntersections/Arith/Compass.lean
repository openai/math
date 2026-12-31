module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompassAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PowerAPI
public import OAI.NumberTheory.Langlands.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Gate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pitch

/-!
# Closure step from tilt comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

theorem hasSponsor (R : Arith) [Rich R] [TileAPI] [Map.SpecAPI] : Nonempty (Sponsor R) := by
  obtain ⟨r⟩ := Rich.radix (R := R)
  obtain ⟨T,hT,s,hs⟩ := r.exists_sheet 1 1 zero_le_one zero_le_one
  have := (r.pitch_slot 1 s.V).isBundle
  let W := Bundle.of (r.slot 1 s.V)
  refine ⟨{
    spec := (Map.id R).specialization
    z := ⟨_,hT⟩
    one := s.slot_mass.trans (by rw [hs,mul_one])
    V := s.V
    W := W
    presentation := ⟨_,_,s.seq⟩
    len_V := hs
    rank_W := W.rank_eq_rk.trans ((r.rk_slot ..).trans hs)
    deg_W := (r.deg_slot ..).trans (by rw [hs,mul_one])
    tilt_W := ?_
  }⟩
  rw [W.tiltSup_call,(R.call_eq_zero_iff 1 W.obj).mpr (r.pitch_slot 1 s.V).le,
    EReal.coe_zero]

theorem ampNeutral (R : Arith) [Ready R] [PowerAPI] : AmpNeutral R := by
  intro X
  have h := Rich.compresses_nG R
  have := h.neBot
  obtain ⟨a,ha,b,⟨e⟩⟩ := ((batteryFilter.mass _).and (h.iso_some (Basy.gen X))).exists
  exact ⟨a,b,ha,⟨(tBraid ..).trans e⟩⟩

/-- Tilt comparison on ready systems implies all comparisons. -/
theorem compass_of_tilt [RichAPI] [TileAPI] [Map.SpecAPI] [PowerAPI]
    [EvalSimplex] [∀ R : Arith, SlopeTensor R]
    [GoodModelAPI] [Law.PortCriterion]
    (h : ∀ R : Arith, [Ready R] → R.TiltComparison) :
    CompassAPI where
  comparison R _ := by
    let s := (hasSponsor R).some
    exact ⟨h R, (h R).eval, (h R).external s.spec s.z s.one⟩
  escaped {I U R T L} _ _ {s} l :=
    l.external_of_sponsor l.portSurj_b (fun i => (hasSponsor _).some)
      (fun i => ampNeutral _) (by
        have : Ready T.based := RichAPI.ready T
        intro n; exact receptive_of_tilt (h T.based))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
