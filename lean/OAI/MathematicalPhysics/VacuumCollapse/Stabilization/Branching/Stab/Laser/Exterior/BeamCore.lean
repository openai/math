module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Lilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspRoll
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Exterior raw phases and amplitudes

Input screen for the oscillatory part of the exterior WKB expansion (Hl).
The phases and amplitudes themselves move with the slot chart. Here are
the raw data from which they will be read. We use a *linear* screen.
The amplitudes have infinitesimal aperture; for the phases (where we will
solve the eikonal on a definite size aperture) the infinitesimal
constraint is omitted.

In particular we record explicitly the limit phase and a two-component
signal on the label plane. This makes transparent the condition at the
red that the leading data be of the incoming, polarised type, while still
allowing them to depend on the parameters of a family.

See `Board.phaseRaw`, `Board.ampRaw` and `Board.flashRaw`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra SmoothBranching.Stab.Laser.Next SmoothBranching.Stab.Laser.Ray
open scoped ContDiff Real
open scoped SmoothBranching.FastInstances

set_option genInjectivity false
set_option genSizeOf false

/-- Phase inputs: a correction to the phase in the frozen coordinates,
and its limit on the incoming lane. -/
abbrev PhRaw (n : ℕ) := Scalar × (Fin n → Label → ℝ)

/-- Amplitude inputs: remainder (with a decay gain at the tip),
and the two channels of incoming data. -/
abbrev AmpRaw (n : ℕ) := Carrier × (Fin n → Label × ℝ → V 2)

/-- Full inputs for the fast part. -/
abbrev FlashRaw (n : ℕ) := PhRaw n × AmpRaw n

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ordinary continuous zero-mean angular mode. -/
structure Chime (f : ℝ → F) : Prop where
  per : Function.Periodic f (2 * π)
  continuous : Continuous f
  mean : circleMean f = 0

theorem Chime.stable : Screen.Stable (Chime (F := F)) where
  zero := ⟨fun _ => rfl, continuous_const, circleMean_zero⟩
  add h k := ⟨h.per.add k.per, h.continuous.add k.continuous,
    (circleMean_add h.continuous k.continuous).trans (by rw [h.mean, k.mean, add_zero])⟩
  smul r _ h := ⟨fun t => congrArg (r • ·) (h.per t), h.continuous.const_smul r,
    (circleMean_smul ..).trans (by rw [h.mean, smul_zero])⟩

namespace Board

variable {θ : Turf} (B : Board θ)

/-- The fundamental sleeve, expressed in ray coordinates `y`, with time
`y 0` and label `Label.unpack y`. -/
def sleeve (i : Fin B.count) (s : Half) (w : ℝ) : Set Sp :=
  {y | B.fleet.size (Label.unpack y) < w ∧ B.fleet.Pass i s (Label.unpack y) (y 0) ∧
    B.fleet.map i y ∈ B.E}

def rayD (y : Sp) : ℝ := B.tag.r.d 0 (y 0)

def rayFee (z : ℂ) (p : ℝ) (y : Sp) : ℝ := B.fee z y * (B.rayD y) ^ p

def beamGain (_ : Board θ) : ℝ := 0.2 * θ.α

/-! ## Phase screen -/

structure PhaseRule (pin : Bool) (z : ℂ) (p : PhRaw B.count) : Prop where
  support {x} : x ∈ B.E → x ∉ B.rays 11 → p.1 x = 0
  trim (i l) : 11 ≤ B.fleet.size l → p.2 i l = 0
  pinned : (pin = true ∨ ‖z‖ ≠ 1) → p.2 = 0

def phaseTail (p : PhRaw B.count) (i : Fin B.count) (s : Half) (y : Sp) : ℝ :=
  p.1 (B.fleet.map i y) - match s with
    | .back => p.2 i (Label.unpack y)
    | .out => 0

/-- Phase screen for one channel: all-order estimates on the limit
data; and on the sleeve for the error in its extension. -/
def phaseTrack (pin : Bool) (z : Hy ℂ) : Screen (PhRaw B.count) :=
  (Screen.require (B.PhaseRule pin z)).and <|
    .all fun i =>
      ((Screen.window (.unit Set.univ)).pull (fun p => p.2 i)).and <|
        .all fun s =>
          (Screen.window (.flat (B.sleeve i s 12) (B.rayFee z B.beamGain))).pull
            (fun p => B.phaseTail p i s)

/-- Phase screen: the two channels together must have echo factor `z`.
Pinned phases have zero limit correction. -/
def phaseRaw (pin : Bool) (z : Hy ℂ) : Screen (Duo (PhRaw B.count)) :=
  ((B.phaseTrack pin z).tup Bool).and
    (.require fun p => Repeats z (tx B.P 0) B.E (fun i => (p i).1))

/-! ## Amplitude screen -/

def beamRemainder : ℝ := B.tag.r.m + B.beamGain

structure Duty (w : ℝ) (a : AmpRaw B.count) : Prop where
  field {x} : x ∈ B.E → x ∉ B.rays w → ∀ t, a.1 (x, t) = 0
  signal (i l) : w ≤ B.fleet.size l → ∀ t, a.2 i (l, t) = 0

structure AmpRule (silent : Bool) (z : ℂ) (a : AmpRaw B.count) : Prop where
  duty : B.Duty 1 a
  silent' : (silent = true ∨ z ≠ 1) → a.2 = 0
  field (x) : Chime (fun t => a.1 (x, t))
  signal (i l) : Chime (fun t => a.2 i (l, t))

def ampTail (a : AmpRaw B.count) (i : Fin B.count) : Carrier :=
  fun w => a.1 (B.fleet.map i w.1, w.2)

/-- Analogous one-channel tests. The field component of the raw
amplitude already denotes a remainder, so there's no subtraction in the
test. The support constraint here is at fixed aperture. -/
def ampTrack (silent : Bool) (z : Hy ℂ) : Screen (AmpRaw B.count) :=
  (Screen.require (B.AmpRule silent z)).and <|
    .all fun i =>
      ((Screen.window (.unit Set.univ)).pull (fun a => a.2 i)).and <|
        .all fun s =>
          (Screen.window (.flat (padded (B.sleeve i s 12))
            (fun w => B.rayFee z B.beamRemainder w.1))).pull (fun a => B.ampTail a i)

def weakAmp (silent : Bool) (z : Hy ℂ) : Screen (Duo (AmpRaw B.count)) :=
  ((B.ampTrack silent z).tup Bool).and
    (.require fun a => Repeats z (tx B.P 0, 0) (padded B.E) (fun i => (a i).1))

def thinDuty : Screen (AmpRaw B.count) :=
  .each fun n => B.Duty (1 / (n + 1))

/-- Full amplitude screen: add infinitesimal aperture. -/
def ampRaw (silent : Bool) (z : Hy ℂ) : Screen (Duo (AmpRaw B.count)) :=
  (B.weakAmp silent z).and (B.thinDuty.tup Bool)

/-! ## Total screen -/

def weakFlash (pin silent : Bool) (z : Hy ℂ) : Screen (Duo (FlashRaw B.count)) :=
  ((B.phaseRaw pin z).pull (fun f i => (f i).1)).and
    ((B.weakAmp silent z).pull (fun f i => (f i).2))

def flashRaw (pin silent : Bool) (z : Hy ℂ) : Screen (Duo (FlashRaw B.count)) :=
  ((B.phaseRaw pin z).pull (fun f i => (f i).1)).and
    ((B.ampRaw silent z).pull (fun f i => (f i).2))

/-! ## Validity -/

private theorem add0 {R : Type} [AddZeroClass R] {x y : R}
    (hx : x = 0) (hy : y = 0) : x + y = 0 := by
  rw [hx, hy, add_zero]

private theorem smul0 {R : Type} [AddCommMonoid R] [Module ℝ R] (c : ℝ) {x : R}
    (hx : x = 0) : c • x = 0 := by
  rw [hx, smul_zero]

variable {B}

theorem PhaseRule.stable {pin : Bool} {z : ℂ} :
    Screen.Stable (B.PhaseRule pin z) where
  zero := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  add h k :=
    ⟨fun a b => add0 (h.support a b) (k.support a b),
     fun _ _ a => add0 (h.trim _ _ a) (k.trim _ _ a),
     fun a => add0 (h.pinned a) (k.pinned a)⟩
  smul c _ h :=
    ⟨fun a b => smul0 c (h.support a b),
     fun _ _ a => smul0 c (h.trim _ _ a),
     fun a => smul0 c (h.pinned a)⟩

theorem Duty.stable {w} : Screen.Stable (B.Duty w) where
  zero := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  add h k :=
    ⟨fun a b t => add0 (h.field a b t) (k.field a b t),
     fun _ _ a t => add0 (h.signal _ _ a t) (k.signal _ _ a t)⟩
  smul c _ h :=
    ⟨fun a b t => smul0 c (h.field a b t),
     fun _ _ a t => smul0 c (h.signal _ _ a t)⟩

theorem AmpRule.stable {silent : Bool} {z : ℂ} :
    Screen.Stable (B.AmpRule silent z) where
  zero := ⟨Duty.stable.zero, fun _ => rfl,
    fun _ => Chime.stable.zero, fun _ _ => Chime.stable.zero⟩
  add h k :=
    ⟨Duty.stable.add h.duty k.duty, fun a => add0 (h.silent' a) (k.silent' a),
     fun x => Chime.stable.add (h.field x) (k.field x),
     fun i l => Chime.stable.add (h.signal i l) (k.signal i l)⟩
  smul c _ h :=
    ⟨Duty.stable.smul c h.duty, fun a => smul0 c (h.silent' a),
     fun x => Chime.stable.smul c (h.field x),
     fun i l => Chime.stable.smul c (h.signal i l)⟩

variable (B)
variable (pin silent : Bool) (z : Hy ℂ)

theorem phaseTail_linear (i : Fin B.count) (s : Half) :
    IsLinearMap ℝ (fun p => B.phaseTail p i s) where
  map_add x y := by
    funext u
    cases s with
    | back => exact add_sub_add_comm ..
    | out => simp [phaseTail]
  map_smul c x := by
    funext u
    cases s with
    | back => exact (smul_sub c _ _).symm
    | out => simp [phaseTail]

theorem phaseTrack_valid : (B.phaseTrack pin z).Valid :=
  .and (.require (.of_forall PhaseRule.stable)) <|
    .all fun i =>
      .and (.pull .window (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩)) <|
        .all fun s => .pull .window (.of_forall (B.phaseTail_linear i s))

theorem phaseRaw_valid : (B.phaseRaw pin z).Valid := by
  refine .and (B.phaseTrack_valid ..).tup (.require (.of_forall ?_))
  intro
  have h := Repeats.stable (R := ℝ) z (tx B.P 0) B.E
  exact ⟨h.zero, fun x y => h.add x y, fun c _ x => h.smul c x⟩

theorem ampTrack_valid : (B.ampTrack silent z).Valid :=
  .and (.require (.of_forall AmpRule.stable)) <|
    .all fun _ =>
      .and (.pull .window (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩)) <|
        .all fun _ => .pull .window (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩)

theorem weakAmp_valid : (B.weakAmp silent z).Valid := by
  refine .and (B.ampTrack_valid ..).tup (.require (.of_forall ?_))
  intro
  have h := Repeats.stable (R := EAlg.Ten ℝ) z (tx B.P 0, 0) (padded B.E)
  exact ⟨h.zero, fun x y => h.add x y, fun c _ x => h.smul c x⟩

theorem ampRaw_valid : (B.ampRaw silent z).Valid :=
  .and (B.weakAmp_valid ..) (.tup (.each fun _ => .of_forall Duty.stable))

theorem weakFlash_valid : (B.weakFlash pin silent z).Valid :=
  .and
    (.pull (B.phaseRaw_valid ..) (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
    (.pull (B.weakAmp_valid ..) (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩))

theorem flashRaw_valid : (B.flashRaw pin silent z).Valid :=
  .and
    (.pull (B.phaseRaw_valid ..) (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
    (.pull (B.ampRaw_valid ..) (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩))

/-! ## Working with the screen -/

variable {B pin silent z} {β : Budget} {A : Hy ℝ}

theorem phaseRaw_ok {p : Hy (Duo (PhRaw B.count))} :
    (B.phaseRaw pin z).Ok β A p ↔
      (∀ i, (B.phaseTrack pin z).Ok β A (p i)) ∧
      Ev (Repeats z (tx B.P 0) B.E (fun i => (p i).1)) :=
  Screen.ok_and.trans (and_congr Screen.ok_tup Screen.ok_require)

theorem weakAmp_ok {a : Hy (Duo (AmpRaw B.count))} :
    (B.weakAmp silent z).Ok β A a ↔
      (∀ i, (B.ampTrack silent z).Ok β A (a i)) ∧
      Ev (Repeats z (tx B.P 0, 0) (padded B.E) (fun i => (a i).1)) :=
  Screen.ok_and.trans (and_congr Screen.ok_tup Screen.ok_require)

theorem phaseRaw_dup {p : Hy (Duo (PhRaw B.count))}
    (h : (B.phaseRaw pin 1).Ok β A p) (i : Bool) :
    (B.phaseRaw pin 1).Ok β A (fun _ => p i) := by
  obtain ⟨h, e⟩ := phaseRaw_ok.mp h
  exact phaseRaw_ok.mpr ⟨fun _ => h i, e.mono fun u x hx =>
    turns_one.mpr fun _ => turns_one.mp (u x hx) i⟩

theorem ampRaw_dup {a : Hy (Duo (AmpRaw B.count))}
    (h : (B.ampRaw silent 1).Ok β A a) (i : Bool) :
    (B.ampRaw silent 1).Ok β A (fun _ => a i) := by
  obtain ⟨w, d⟩ := Screen.ok_and.mp h
  obtain ⟨w, e⟩ := weakAmp_ok.mp w
  exact Screen.ok_and.mpr
    ⟨weakAmp_ok.mpr ⟨fun _ => w i, e.mono fun u x hx =>
      turns_one.mpr fun _ => turns_one.mp (u x hx) i⟩,
     Screen.ok_tup.mpr fun _ => Screen.ok_tup.mp d i⟩

theorem flashRaw_ok {f : Hy (Duo (FlashRaw B.count))} :
    (B.flashRaw pin silent z).Ok β A f ↔
      (B.phaseRaw pin z).Ok β A (fun i => (f i).1) ∧
      (B.ampRaw silent z).Ok β A (fun i => (f i).2) :=
  Screen.ok_and.trans (and_congr Screen.ok_pull Screen.ok_pull)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Hy (Set X)} {f : Hy (X → Duo (FlashRaw B.count))}

theorem flashRaw_familyOk :
    (B.flashRaw pin silent z).FamilyOk β A U f ↔
      (B.phaseRaw pin z).FamilyOk β A U (fun p i => (f p i).1) ∧
      (B.ampRaw silent z).FamilyOk β A U (fun p i => (f p i).2) :=
  Screen.familyOk_and.trans (and_congr Screen.familyOk_pull Screen.familyOk_pull)

theorem weak_of_flash (h : (B.flashRaw pin silent z).FamilyOk β A U f) :
    (B.weakFlash pin silent z).FamilyOk β A U f :=
  ⟨⟨h.hi.1, h.hi.2.1⟩, h.lo.left.and h.lo.right.left⟩

abbrev WeakFlashStd (B : Board θ) (pin silent : Bool) (z : ℂ) (U : Set X)
    (f : X → Duo (FlashRaw B.count)) :=
  (B.weakFlash pin silent z).FamilyOk .base 1 U f

theorem weak_flash_std (h : (B.weakFlash pin silent z).FamilyOk β A U f) :
    Ev (B.WeakFlashStd pin silent z U f) :=
  h.lo.mono fun hh => ⟨hh, .of_forall hh⟩

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
