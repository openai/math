module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Valid.SkyLights
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Valid.Elm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Valid.Oak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdinaryMark
import OAI.NumberTheory.Langlands.Digit.MovesBound

/-!
# Joint Jensen, both node samples and node aggregate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Arith Measurements Reel Node _root_.Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

variable {E : Finset Nat.Primes} {g : Gala B E}
variable {p : E} {S : StudyOf p} {V : Region p}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

namespace Gala

namespace Show

open ArithmeticGeometry.Langlands

open Digit Selection

variable {u : BX.Basis} {h : g.d.U = u.U} {a' : Archive g.A}
variable (w : Show s T h a a') (hv : S.Domain V)
variable [PeriodAPI]
include w hv

open Physical in
theorem register_phys (d t v) (D : ALab finiteKit) [PPower p D]
    {X : Ground p → DShell p D} (hx : MovesOn S V X) :
    let c := (((phys T h d).swatch.tape.run t).casting p).niche v
    Marking.Registers (marquee s T h a') S V
      (A := (phys T h d).swatch.stage.row t (u.atlas v D.lab)) (fun z => digit c D (X z)) := by
  have m : (phys T h d).marking ≤ marquee s T h a' :=
    le_trans (b := banner s T h a')
      (le_sup_of_le_left (le_sup_of_le_right (le_iSup (fun d => (phys T h d).marking) d)))
      (banner_le s T h a')
  have r := (w.physical d).swatch
  exact (r.tape.register r.stage t ((stencil_valid T).multi u.atlas) p.2 hv
    (Stencil.Multi.mk v _ (Motion.mk D X hx))).mono (m p)

open Physical in
omit [PeriodAPI] in
theorem still_phys [PacketAPI] [CatalystAPI] [Pricing] [Digit.RowAPI] [EvalRank]
    (d t v) (D : ALab finiteKit) [PPower p D]
    {X : Ground p → DShell p D} (hx : MovesOn S V X) :
    let c := (((phys T h d).swatch.tape.run t).casting p).niche v
    ∀ z, pt z ∈ V → ∀ᶠ y in 𝓝 z, digit c D (X y) = digit c D (X z) := by
  intro c z hz
  have hy : ∀ᶠ y in 𝓝 z, pt y ∈ V := continuous_pt.continuousAt (hv.isOpen.mem_nhds hz)
  filter_upwards [hy, hx.presented.locallyConstant hv.sub hv.isOpen hz] with y hy he
  have m := voice (w.valid.daylight h d p.2 t v) D
  have e := m.iso (hx.isShell hy) (hx.isShell hz)
  rw [physical_dSq_zero_of_eqOn (hx.isShell hy) he, mul_zero] at e
  simpa using e

variable [PacketAPI] [Digit.RowAPI] [CueAPI] [LightsAPI]

open Ordinary

theorem register_ord (o : BX.Frame u) (t) (D : o.val.replica) [∀ i, PPower p (D.seq i)]
    {X : Ground p → OShell p (fun i => D.seq i)}
    (hx : WideMovesOn o.val.digitScale S V X) :
    let c := ((ord s T h o).tape.run t).casting p
    Marking.Registers (marquee s T h a') S V
      (A := (ord s T h o).stage.row t D.obj.lab) (fun z => digit c D (X z)) := by

  have m : (ord s T h o).mark (strong o) ≤ marquee s T h a' :=
    le_trans (b := banner s T h a')
      (le_sup_of_le_right (le_iSup (fun o => (ord s T h o).mark (strong o)) o))
      (banner_le s T h a')
  have r := w.ordinary o
  have q := LightsAPI.quiet (w.valid.lights hv) hv.isOpen hv.sub (o.val.finiteRate D) hx
  exact (r.tape.register r.stage t (strong_valid o _ _) p.2 hv
    (MotionPlus.mk D X hx q)).mono (m p)

/-- Local constancy on a disk, for the ordinary branch class including
the T:Jensen inputs (see interpretation of motion syntax). -/
theorem still_ord [ReadingGlow] [BoxBranchAPI] [EvalRank]
    (o : BX.Frame u) (t) (D : o.val.replica) [∀ i, PPower p (D.seq i)]
    {X : Ground p → OShell p (fun i => D.seq i)}
    (hx : BranchMovesOn o.val.digitScale S V X) :
    let c := ((ord s T h o).tape.run t).casting p
    ∀ z, pt z ∈ V → ∀ᶠ y in 𝓝 z, digit c D (X y) = digit c D (X z) := by
  intro c z hz
  have hy : ∀ᶠ y in 𝓝 z, pt y ∈ V := continuous_pt.continuousAt (hv.isOpen.mem_nhds hz)
  have q := LightsAPI.still (w.valid.lights hv) hv.isOpen hv.sub (o.val.finiteRate D) hx
  have valid {z} := WideMovesOn.valid (.inr hx) (z := z)
  have d := voice ((w.valid.matinee_ord h o).stage t p.2) D
  filter_upwards [hy, q z hz] with y hy le
  suffices dist (digit c D (X y)) (digit c D (X z)) ^ 2 = 0 by simpa
  exact le_antisymm ((d.iso (valid hy) (valid hz)).le.trans
    (mul_nonpos_of_nonneg_of_nonpos t.prop.le le)) (sq_nonneg _)


end Show
end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

