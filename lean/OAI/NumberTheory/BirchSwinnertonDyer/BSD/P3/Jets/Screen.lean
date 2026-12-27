module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Sector.SectorPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.LineFit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealRegular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run.RunAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Map

/-!
# Fixed unary screen at p: slot and jets

Durations D, d, etc. are in **valuation** units (change by log p
versus global slot durations).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open _root_.CategoryTheory CategoryTheory Limits
open TopologicalSpace
open SharedCat P2 Marker

/-- Screen settings; duration can vary. -/
structure Screen (_R : Realization) (p : Nat.Primes) where
  x : ℝ
  n : ℕ
  /-- Pole in global units. -/
  h : ℝ
  U : Clopens (PhasePlace p)

/-- Conversion back to global duration units. -/
def lapse (p : Nat.Primes) (t : ℝ) := t * Real.log p.val

theorem log_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.prop.one_lt)

theorem lapse_mono (p : Nat.Primes) : Monotone (lapse p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right h (log_pos p).le

@[simp] theorem lapse_zero (p) : lapse p 0 = 0 := zero_mul _
@[simp] theorem lapse_add (p x y) : lapse p (x+y) = lapse p x + lapse p y := add_mul ..

namespace Screen

variable {R : Realization} [R.World] {p : Nat.Primes}
variable (S : Screen R p) {D d : ℝ}

abbrev m : ℕ := p.val ^ S.n
abbrev sect : Sector := ⟨.finite (ratPlace p), S.U⟩
abbrev T := R.theatre S.x S.m
abbrev run := S.T.run S.sect

abbrev V (D : ℝ) := S.run.slot S.h (lapse p D)

/-- Weight in local units. -/
def wt := Real.log p.val * S.run.weight

theorem wt_nonneg : 0 ≤ S.wt := mul_nonneg (log_pos p).le S.run.weight_nonneg

theorem lapse_posPart (p x) : (lapse p x)⁺ = lapse p x⁺ := by
  rw [posPart_def, posPart_def, (lapse_mono p).map_max, lapse_zero]

theorem len_V (D) : len (S.V D) = D⁺ * S.wt := by
  rw [V, Run.len_slot, wt]
  change (lapse p D)⁺ * _ = _
  rw [lapse_posPart, lapse, mul_assoc]

/-- Project along a slot. -/
abbrev image (D) : Subobject (S.run.L S.h) → Subobject (S.V D) :=
  S.run.image (lapse p D)

abbrev tail (D d : ℝ) := S.image D (S.run.tail S.h (lapse p d))

abbrev short (h : d ≤ D) : S.V D ⟶ S.V d := S.run.short _ (lapse_mono p h)

theorem tail_anti (D) : Antitone (S.tail D) :=
  fun _ _ h => S.run.image_mono _ (S.run.tail_anti _ (lapse_mono p h))

theorem tail_zero (D) : S.tail D 0 = ⊤ := by
  rw [tail, lapse_zero, Run.tail_eq_top _ _ le_rfl, image, Run.image_top]

theorem tail_D (D) : S.tail D D = ⊥ := S.run.image_tail ..

theorem tail_eq (h : d ≤ D) : S.tail D d = kernelSubobject (S.short h) := by
  rw [tail, ← Run.cyl_bot, image, Run.image_cyl_longer _ (lapse_mono p h), Subobject.pull_bot]

abbrev sheet (D : ℝ) : Pane (.finite (ratPlace p)) := S.sect.pane S.h (lapse p D)

open Log
abbrev test := RawOver.forget (R.palette.atSet {S.x}) ⋙ R.bitTest S.m

theorem map_move_short (h : d ≤ D) :
    S.test.map ((S.sheet D).move (S.sheet d) (R.sWire S.x)) = S.short h :=
  Pane.map_move S.test (R.binary_sWire S.x)
    (S.sect.canMove_zero le_rfl (sub_le_sub_left (lapse_mono p h) _))

abbrev wire := S.T.W
abbrev read (D : ℝ) := S.T.read S.sect S.h (lapse p D)

theorem map_read {q} (hq : S.sect.At q S.h) (D : ℝ) :
    S.test.map ((S.sheet D).read (R.sWire S.x) q) = S.read D q :=
  Pane.map_read S.test (R.binary_sWire S.x) (hq.matches _).fits

lemma regular (u : Ori) (a) : S.T.Regular (u.index a) :=
  R.regular _ _ _ Pencil.line_fit

/-- Jet subobject. -/
abbrev jet (D) (u : Ori) (a t) :=
  S.image D (S.T.laurent S.sect S.h (u.index a) t)

/-! ## Sector subdivision -/

@[instance_reducible] def sub (U : Clopens (PhasePlace p)) : Screen R p := { S with U }

abbrev project (D) (U) : S.V D ⟶ (S.sub U).V D :=
  (S.sheet D).move ((S.sub U).sheet D) S.wire.toFunctor

variable {U : Clopens (PhasePlace p)}

omit [R.World] in
lemma trim_eq (D U) :
    (S.sheet D).trim U = (S.sub (S.U ⊓ U)).sheet D :=
  Pane.trim_trim _ S.U U

omit [R.World] in
lemma canMove (D) (h : U ≤ S.U) :
    (S.sheet D).CanMove 0 ((S.sub U).sheet D) := by
  simpa only [S.trim_eq, inf_eq_right.mpr h] using (S.sheet D).canMove_trim U

lemma map_project (D) (h : U ≤ S.U) :
    S.test.map ((S.sheet D).move ((S.sub U).sheet D) (R.sWire S.x)) = S.project D U :=
  Pane.map_move S.test (R.binary_sWire S.x) (S.canMove D h)

lemma project_short (le : d ≤ D) (h : U ≤ S.U) :
    S.project D U ≫ (S.sub U).short le = S.short le ≫ S.project d U := by
  have t := sub_le_sub_left (lapse_mono p le) S.h
  exact (Pane.move_move S.T.binary (S.canMove D h)
    ((S.sub U).sect.canMove_zero le_rfl t)).trans
    (Pane.move_move S.T.binary (S.sect.canMove_zero le_rfl t) (S.canMove d h)).symm

abbrev piece (F : Level) (z : S.sect.places F) := S.sub (S.sect.piece F z).U

abbrev projectPiece (D F z) : S.V D ⟶ (S.piece F z).V D := S.project _ _

theorem partition (D) {F} (hs : S.sect.pole.AtLevel F) :
    Partition (S.projectPiece D F) :=
  S.T.partition_read (p := (S.sheet D).τ) (d := fun _ => lapse p D)
    (S.sect.piece_apart F)
    (fun z x hx => S.sect.pane_τ S.h (lapse p D) x (S.sect.piece_sub hs z hx))
    (by rw [← Finset.mul_sum, S.sect.sum_piece_width hs, Pane.width_τ,
      sheet, Sector.pane_depth, Pole.width_smul])

lemma tail_bot (le : D ≤ d) : S.tail D d = ⊥ :=
  bot_unique ((S.tail_anti D le).trans (S.tail_D _).le)

end Screen

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
