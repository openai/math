module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Geometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
import OAI.NumberTheory.Langlands.ModelProperties

/-!
# A lock-model placed in old generics

Compare `OldSeat`, for the full (unlocked) system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Lock}

/-- Placement compatible with lock-cut coordinates. -/
structure Seat (m : L.unary.Model) extends WireSquare m.wire (oldGen B.R) where
  compat : toWireSquare.cut.comp m.cut = L.ambient

namespace Seat

theorem nonempty [HasWireExtensions.{0}] (m : L.unary.Model) : Nonempty (Seat m) := by
  obtain ⟨s,h⟩ := m.lift (a := oldGen B.R) L.ambient
  exact ⟨⟨s,h⟩⟩

variable {m : L.unary.Model} (s : Seat m)

abbrev corner : Corner B.R m.wire where
  wire := .id _
  emb := s.emb
  iso := s.iso.copyEnds rfl ((oldGen_eq _).trans (TFun.id_seq _).symm)

include s in
theorem wire_scales : m.wire.Scales 1 :=
  (s.scales_iff _).mpr (AF.scales_one_iff.mpr ⟨B.R.exact_nGen, fun _ => rfl⟩)

theorem scan_cut {X : B.R.N} (p : L.unary.pred X) :
    s.cut (m.cut p) = L.ambient p := by
  rw [← s.compat]
  rfl

end Seat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut
