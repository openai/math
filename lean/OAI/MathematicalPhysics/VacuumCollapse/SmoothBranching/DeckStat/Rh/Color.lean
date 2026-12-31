module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Masks

/-!
# Colors of the weld

Here we work out the profiles for the welding of each disk;
initially all formulas at one fixed index (no asymptotics). Colors are the
plane-wave degrees of freedom. The two stories, *disk* and *fresh*,
have independent colors. Each uses 9 input polarizations and two
mirror signs. Within a color, the correlation of all amplitudes
is through that one degree of freedom; this is why there is a single
weight for all computations with these profiles.

* `Desk`: the background for the raw reports on a disk
* `Slate`: both desks and setups
* `label` (a field of `Spot`): story, sign and polarization.
  The first sign (false) always refers to an actual positive
  cone contribution, except in fresh colors of the future disk,
  where it refers to the mirror. This convention is because
  the same fresh wave has opposite signs on the two disks.
* `strength`, `note`: the desired profiles are this factor
  times the ordinary plane profiles. In fresh colors, gain uses
  the *label* sign, not the local cone sign!

* See `raw_fan`, `render_fan` for the fan identities for raw
  and desired spectra. Both signs, each a weighted sum of outer
  products from the nine inputs. The weld uses the means computed
  in the quadrature section (`pulse_reply`, `toll`).
* In NSA (`Craft`): make the fresh waves at the prescribed
  profiles; also make final rotation microlocally.
* Run the welding machine: `Console.Ok.run`. The two disks linked
  by a common packet. Disk waves (given; construction later)
  yield a Weld, with both exact blending (`Mix`) and profiles (`Light`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat Filter Constraint Stat.Rf CEFE Plane
open Constraint.Change (Jet)
open CEFE.Wave (Pol)
open Bichar (Met)
open PDE (reduce)
open Set
local notation "G4" => Mat 4 4

local notation "N" => Freq.N
local infixr:25 " ⟶ᵣ " => Line
local notation "M" => Mat 3 3

attribute [local irreducible] GBound
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

open scoped QuickFinite

open CEFE.Wave (polUnit)
open Ri (RawIx)

/-! ## At one index: profiles and identities -/

abbrev Key := Fin 3 × Fin 3

/-- One story in isolation. -/
abbrev Label := Bool × Key
abbrev Color := Duet.Tags Key

structure Desk where
  g : V 3 → G4
  dt : V 3 → G4
  stress : V 3 → G4
  response : V 3 → G4 ⟶ᵣ G4
  d : F.Ink
  long : F.Long

namespace Desk

variable (d : Desk)

def h (x : V 3) : M := sliceMetric (d.g x)

def weight (p : Spot Label) : ℝ :=
  d.d p.x (rev p.label.1 p.η) / den (d.h p.x) (rev p.label.1 p.η)

def noteAt (x η : V 3) (m : Bool) (k : Key) : Note :=
  ⟨m, polUnit k, d.long (x, rev m η)⟩

def raw (p : Spot Label) : RawIx → ℂ :=
  (d.noteAt p.x p.η p.label.1 p.label.2).raw (d.g p.x) p.η

end Desk

/-- Isolating disk colors. -/
def black (p : Spot Color) : ℝ :=
  if p.label.1 then 0 else 1

/-- Local sign. -/
def mirror (i : Side) (p : Spot Color) : Bool :=
  if p.label.1 && bias i then !p.label.2.1 else p.label.2.1

structure Slate extends Scene where
  desk : Side → Desk

namespace Slate

variable (s : Slate) (i : Side)

def w : Spot Color → ℝ :=
  Duet.join (s.desk i).weight (fun p => snow p.η)

def v : Spot Color → RawIx → ℂ :=
  Duet.join (s.desk i).raw Duet.voice

def inkMix : F.Ink :=
  fun x η => X s.P x ^ 2 * (s.desk i).d x η + Y s.P x ^ 2 * s.ink i x η

def strength (p : Spot Color) : ℝ :=
  if p.label.1 then Y s.P p.x * s.gain p.x (rev p.label.2.1 p.η)
  else X s.P p.x

def note (p : Spot Color) : Note :=
  (s.desk i).noteAt p.x p.η (mirror i p) p.label.2.2

/-! ### Disk wave -/

def metric (p : Spot Color) : G4 :=
  black p • (s.note i p).metric ((s.desk i).g p.x) p.η

def dt (p : Spot Color) : G4 :=
  black p • (s.note i p).dt ((s.desk i).g p.x) p.η

def diskForms (p : Spot Color) : Stack :=
  black p • (s.note i p).forms ((s.desk i).h p.x) p.η

def disk (p : Spot Color) : Stack :=
  black p • (s.note i p).coded ((s.desk i).h p.x) p.η

lemma disk_encode (p) :
    key ((s.desk i).h p.x) (s.diskForms i p) = s.disk i p := key_smul ..

/-! ### Fresh waves (past disk) -/

def modulator : Option Debit → Bill → ℝ
  | none => fun _ => 1
  | some l => fun v => l v

/-- Extra waves modulated for charge control. -/
def dial (l : Option Debit) (x η : V 3) : ℝ :=
  modulator l (src (s.H .past x) η) * s.gain x η

def level (l : Option Debit) (p : Spot Color) : ℝ :=
  if p.label.1 then s.dial l p.x (rev p.label.2.1 p.η) else 0

def wave (l : Option Debit) (p : Spot Color) : Stack :=
  s.level l p • (s.note .past p).coded (s.H .past p.x) p.η

def fresh (l : Option Debit) (p : Spot Color) : Stack :=
  Y s.P p.x • s.wave l p

lemma dial_none (x η) : s.dial none x η = s.gain x η :=
  one_mul _

lemma fresh_some (l) (p) :
    s.fresh (some l) p =
      l (src (s.H .past p.x) (rev p.label.2.1 p.η)) • s.fresh none p := by
  unfold fresh wave level
  rw [smul_comm (l _)]
  split
  · rw [s.dial_none, dial, mul_smul]; rfl
  · simp only [zero_smul, smul_zero]

lemma fresh_out (l) (x η) (m) (k) :
    s.fresh l ⟨x, η, false, m, k⟩ = 0 := by
  change Y s.P x • ((0:ℝ) • _) = 0
  rw [zero_smul, smul_zero]

lemma disk_out (x η) (m) (k) :
    s.disk i ⟨x, η, true, m, k⟩ = 0 := zero_smul ℝ _

lemma fresh_none (x η) (m) (k) :
    s.fresh none ⟨x, η, true, m, k⟩ =
      (Y s.P x * s.gain x (rev m η)) •
        ((s.desk .past).noteAt x η m k).coded (s.H .past x) η := by
  rw [← s.dial_none, mul_smul]
  rfl

/-! ### Welded profiles -/

def forms (p : Spot Color) : Stack :=
  s.strength p • (s.note i p).forms (s.H i p.x) p.η

def coded (p : Spot Color) : Stack :=
  s.strength p • (s.note i p).coded (s.H i p.x) p.η

def twist (p : Spot Color) : LorAlg :=
  s.strength p • (s.note i p).turn (s.H i p.x) p.η

def leg (p : Spot Color) : Sp3 (V 4) :=
  s.strength p • (s.note i p).leg (s.G i p.x) p.η

def spin (p : Spot Color) : Sp3 LorAlg :=
  s.strength p • (s.note i p).spin (s.G i p.x) p.η

def lifted (p : Spot Color) : F.CV F.State :=
  s.strength p • (s.note i p).lifted (sliceCoframe (s.G i p.x)) (s.I i p.x) p.η

lemma encode_forms (p) : key (s.H i p.x) (s.forms i p) = s.coded i p :=
  key_smul ..

lemma v_metric (p) (a b) :
    s.v i p (.inl (true, a, b)) = rad p.η * (s.metric i p a b : ℂ) := by
  rw [metric]
  rcases p with ⟨x, η, _|_, m, k⟩
  · simp only [black, Bool.false_eq_true, ↓reduceIte, one_smul]
    exact ((s.desk i).noteAt ..).raw_metric ..
  · simp only [black, ↓reduceIte, zero_smul, Matrix.zero_apply, Complex.ofReal_zero, mul_zero]
    rfl

lemma v_dt (p) (a b) :
    s.v i p (.inl (false, a, b)) = Complex.I * (s.dt i p a b : ℂ) := by
  rw [dt]
  rcases p with ⟨x, η, _|_, m, k⟩
  · simp only [black, Bool.false_eq_true, ↓reduceIte, one_smul]
    exact ((s.desk i).noteAt ..).raw_dt ..
  · simp only [black, ↓reduceIte, zero_smul, Matrix.zero_apply, Complex.ofReal_zero, mul_zero]
    rfl

structure Coherent : Prop where
  sound : s.Sound
  sliced (i : Side) (x) : Sliced ((s.desk i).g x)
  band (i : Side) (x) : Band ((s.desk i).d x)
  slice (i : Side) {x} (hx : X s.P x ≠ 0) : (s.desk i).h x = s.H i x
  gauge {x η} (hx : Y s.P x ≠ 0) (he : η ≠ 0) (v) :
    (s.desk .future).long (x, -η) v = -Plane.flip ((s.desk .past).long (x, η) v)

end Slate

/-- Change orientation from past to side i. -/
def orient : Side → Stack → Stack
  | .past => id
  | .future => swap

lemma orient_linear (i) : IsLinearMap ℝ (orient i) := by
  cases i
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨fun _ _ => Prod.ext rfl (neg_add ..), fun _ _ => Prod.ext rfl (smul_neg ..).symm⟩

lemma rev_not (m : Bool) (η : V 3) : rev (!m) η = -rev m η := by
  cases m; rfl; exact (neg_neg _).symm

namespace Slate.Coherent

variable {s : Slate} (hs : s.Coherent) (i : Side)
include hs

lemma room : Room s.P := hs.sound.room

lemma join (p : Spot Color) :
    X s.P p.x • s.disk i p + orient i (s.fresh none p) = s.coded i p := by
  rcases p with ⟨x, η, _|_, m, k⟩
  · rw [s.fresh_out, (orient_linear i).map_zero, add_zero]
    change X s.P x • (1:ℝ) • (s.note i _).coded ((s.desk i).h x) η =
      X s.P x • _
    rw [one_smul]
    by_cases hx : X s.P x = 0
    · rw [hx, zero_smul, zero_smul]
    rw [hs.slice i hx]
  · rw [s.disk_out, smul_zero, zero_add, s.fresh_none, (orient_linear i).map_smul]
    change _ = (Y s.P x * s.gain x (rev m η)) • (s.note i _).coded (s.H i x) η
    cases i
    · rfl
    change _ = _ • ((s.desk .future).noteAt x η (!m) k).coded (s.H .future x) η
    by_cases hx : Y s.P x = 0
    · rw [hx, zero_mul, zero_smul, zero_smul]
    by_cases he : rev m η = 0
    · rw [he, s.gain_zero, mul_zero, zero_smul, zero_smul]
    rw [hs.sound.H_common (hs.room.yard_gap (hs.room.Y_supp hx))]
    simp only [orient, Desk.noteAt, Note.coded, rev_not, note_flip (hs.gauge hx he), key_swap]

lemma near {p} (hp : s.strength p ≠ 0) :
    reach s.P p.x ≤ 11*s.P.R/40 := by
  rw [strength] at hp
  split at hp
  · exact (hs.room.Y_on (left_ne_zero_of_mul hp)).2.le
  · have hx := hs.room.X_on hp
    linarith only [hx, hs.room.gap, hs.room.D]

lemma turn_on {p} (hp : s.strength p ≠ 0) :
    turn s.P p.x = 1 := hs.room.turn_low (hs.near hp)

lemma lifted_plane [Plane.API] {p : Spot Color} (he : p.η ≠ 0) :
    s.lifted i p =
      rad p.η • F.enc (legLo (s.leg i p), (0:F.HiSp)) +
      Complex.I • F.enc ((0:F.LoSp), spinHi (s.spin i p)) := by
  rw [lifted, leg, spin, map_smul, map_smul]
  rw [← smul_zero (A := F.HiSp) (s.strength p), ← smul_zero (A := F.LoSp) (s.strength p),
      ← Prod.smul_mk, ← Prod.smul_mk, F.enc_smul, F.enc_smul,
      smul_comm (rad _), smul_comm Complex.I, ← smul_add]
  by_cases hp : s.strength p = 0
  · rw [hp, zero_smul, zero_smul]
  rw [hs.sound.physical i ((hs.near hp).trans (by linarith only [hs.room.R])),
      Note.lifted_plane _ (hs.sound.sliced i _) he]

end Slate.Coherent

/-! ### The weight identity

At each sign-polarization label, disk and fresh colors add up
to the ordinary plane weight for the mixed ink, when multiplied
by strength². This allows summing any quadratic expression
as for ordinary plane profiles.
-/

def toggle : Side → Bool → Bool
  | .past, m => m
  | .future, m => !m

section
variable (i : Side) (x η : V 3) (m : Bool) (k : Key)

lemma rev_toggle : rev (toggle i m) η = rev (bias i) (rev m η) := by
  cases i
  · rfl
  · exact rev_not m η

/-- Label for given local cone sign (disk). -/
def older : Spot Color := ⟨x, η, false, m, k⟩
/-- Label for given local cone sign (fresh). -/
def newer : Spot Color := ⟨x, η, true, toggle i m, k⟩

lemma Slate.note_older (s : Slate) :
    s.note i (older x η m k) = (s.desk i).noteAt x η m k := rfl

lemma Slate.note_newer (s : Slate) :
    s.note i (newer i x η m k) = (s.desk i).noteAt x η m k := by
  cases i <;> cases m <;> rfl

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma beam_pair (w : Spot Color → ℝ) (f : Spot Color → E) (i : Side) (x η)
    (g : Bool → Key → E)
    (h : ∀ m k, w (older x η m k) • f (older x η m k) +
      w (newer i x η m k) • f (newer i x η m k) = g m k) :
    Film.beam w f x η = ∑ j : Label, g j.1 j.2 := by
  simp only [← h, Finset.sum_add_distrib]
  rw [Film.beam, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1
  let e : Equiv.Perm Label := Function.Involutive.toPerm (fun j => (toggle i j.1, j.2)) (by
    rintro ⟨m, k⟩; cases i <;> cases m <;> rfl)
  exact (Equiv.sum_comp e (fun j => w ⟨x, η, true, j⟩ • f ⟨x, η, true, j⟩)).symm

/-- The plane weight for ink d. -/
def seat (h : M) (d : V 3 → ℝ) (m : Bool) (η : V 3) : ℝ :=
  d (rev m η) / den h (rev m η)

namespace Slate.Coherent

variable {s : Slate} (hs : s.Coherent) (i : Side) (x η : V 3)
include hs

lemma w_older (m) (k) (hx : X s.P x ≠ 0) :
    s.w i (older x η m k) = seat (s.H i x) ((s.desk i).d x) m η := by
  rw [← hs.slice i hx]; rfl

lemma w_newer (m) (k) :
    s.w i (newer i x η m k) * s.strength (newer i x η m k)^2 =
      Y s.P x ^ 2 * seat (s.H i x) (s.ink i x) m η := by
  change snow η * (Y s.P x * s.gain x (rev (toggle i m) η))^2 = _
  rw [mul_pow, mul_left_comm, rev_toggle, ← snow_rev m η]
  by_cases hx : Y s.P x = 0
  · rw [hx, sq, zero_mul, zero_mul, zero_mul]
  rw [hs.sound.gain_bias i hx]
  rfl

lemma w_mix (m) (k) :
    s.w i (older x η m k) * s.strength (older x η m k)^2 +
      s.w i (newer i x η m k) * s.strength (newer i x η m k)^2 =
      seat (s.H i x) (s.inkMix i x) m η := by
  rw [hs.w_newer]
  change _ * X s.P x ^ 2 + _ = _
  simp only [seat, inkMix, add_div, mul_div_assoc]
  by_cases hx : X s.P x = 0
  · rw [hx, sq, zero_mul, zero_mul, mul_zero]
  rw [hs.w_older _ _ _ _ _ hx, mul_comm]
  rfl

lemma beam (f : Spot Color → E) (q : Note → E)
    (hq : ∀ j, f ⟨x, η, j⟩ = s.strength ⟨x, η, j⟩ ^ 2 • q (s.note i ⟨x, η, j⟩)) :
    Film.beam (s.w i) f x η =
      ∑ j : Label, seat (s.H i x) (s.inkMix i x) j.1 η • q ((s.desk i).noteAt x η j.1 j.2) := by
  refine beam_pair _ _ i _ _
    (fun m k => seat (s.H i x) (s.inkMix i x) m η • q ((s.desk i).noteAt x η m k)) ?_
  intro m k
  rw [show f (older x η m k) = s.strength (older x η m k) ^ 2 • _ from hq _,
      show f (newer i x η m k) = s.strength (newer i x η m k) ^ 2 • _ from hq _]
  change _ • _ • q (s.note i (older x η m k)) + _ • _ • q (s.note i (newer i x η m k)) = _
  rw [s.note_older, s.note_newer, ← mul_smul, ← mul_smul, ← add_smul, hs.w_mix]

end Slate.Coherent
end

/-! ### Fan calculations -/

section
variable {J : Type}

def entry (a b : J) (v : J → ℂ) : ℂ := v a * conj (v b)

lemma entry_smul (a b : J) (r : ℝ) (v) :
    entry a b (r • v) = r^2 • entry a b v := by
  simp only [entry, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

lemma entry_star (a b : J) (v) : entry a b (star v) = conj (entry a b v) :=
  (map_mul (starRingEnd ℂ) (v a) (conj (v b))).symm

lemma fan_beam {K : Type} [Fintype K] (w : Spot K → ℝ) (v : Spot K → J → ℂ)
    (x η a b) : fan w v x η a b = cell • Film.beam w (fun p => entry a b (v p)) x η := rfl

variable (h : M) (d : V 3 → ℝ) (A : V 3 → Matrix J Key ℂ)

def sunny (η : V 3) : Matrix J J ℂ :=
  (cell * (d η / den h η)) • (A η * (A η)ᴴ)

def signed (η : V 3) (m : Bool) (k : Key) : J → ℂ :=
  revStar m (fun a => A (rev m η) a k)

lemma sunny_cell (η : V 3) (a b : J) :
    sunny h d A η a b =
      cell • ∑ k, seat h d false η • entry a b (signed A η false k) := by
  rw [sunny, Matrix.smul_apply, mul_smul, ← Finset.smul_sum]
  rfl

lemma sunny_pair (η : V 3) (a b : J) :
    sunny h d A η a b + conj (sunny h d A (-η) a b) =
      cell • ∑ j : Label, seat h d j.1 η • entry a b (signed A η j.1 j.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, smul_add, add_comm, sunny_cell, sunny_cell]
  congr 1
  simp only [Complex.real_smul, map_mul, map_sum, Complex.conj_ofReal, ← entry_star]
  rfl

end

lemma Desk.raw_fan [Plane.API] (d : Desk) (x η : V 3) (hg : Sliced (d.g x))
    {n : ℝ} (hn : n ≠ 0) :
    Ri.rawSymbol n d.g d.long d.d (x, n • η) =
      fan d.weight d.raw x η := by
  let A (p) := Ri.rawLift (d.g x) p (d.long (x, p))
  have E (p) : Ri.rawDay n d.g d.long d.d (x, n • p) =
      sunny (d.h x) (d.d x) A p := by
    simp only [Ri.rawDay, inv_smul_smul₀ hn, price_eq hg]
    rfl
  simp only [Ri.rawSymbol, ← smul_neg, E]
  ext a b : 2
  rw [fan_beam]
  exact sunny_pair _ _ A η a b

lemma Slate.Coherent.render_fan [Plane.API] {s : Slate} (hs : s.Coherent) (i : Side)
    (x η : V 3) {n : ℝ} (hn : n ≠ 0) :
    F.qInit n (fun y => (s.slab i).u (tx 0 y)) (s.desk i).long (s.inkMix i) (x, n • η) =
      fan (s.w i) (s.lifted i) x η := by
  let e := sliceCoframe (s.G i x)
  let A (p) := F.Lift e (s.I i x) true p ((s.desk i).long (x, p))
  have he : ((s.slab i).u (tx 0 x)).cof = sliceCoframe (s.G i x) :=
    (hs.sound.bottom i x).cof
  have E (p) :
      F.qDay n (fun y => (s.slab i).u (tx 0 y)) (s.desk i).long (s.inkMix i) (x, n • p) =
        sunny (s.H i x) (s.inkMix i x) A p := by
    simp only [F.qDay, F.qPos, inv_smul_smul₀ hn, he, price_eq (hs.sound.sliced i x)]
    rfl
  simp only [F.qInit, ← smul_neg, E]
  ext a b : 2
  rw [fan_beam, hs.beam i _ _ _ (fun u => entry a b (u.lifted e (s.I i x) η))]
  · exact sunny_pair _ _ A η a b
  intro j
  exact entry_smul ..

/-! ### Quadrature for the spark

Pulse of the joined profiles, disk alone, and response.
Use a common quadrature identity. The sum over colors will
already simplify pointwise before integration; thus we use
integrability only after this simplification.
-/

open MeasureTheory

section
variable [Change.API]

def flash (h : M) (η : V 3) (v : Stack) : Bill :=
  Cof.mill.burst (toH h) (tip η v)

lemma flash_smul (h : M) (η : V 3) (r : ℝ) (v : Stack) :
    flash h η (r • v) = r ^ 2 • flash h η v := by
  rw [flash, flash, tip_smul, burst_smul]

lemma flash_zero (h : M) (η : V 3) : flash h η 0 = 0 := by
  rw [flash, tip_zero, burst_zero]

def ticket (d : Desk) (x : V 3) (h : M) (η : V 3) (m : Bool) (k : Key) : Bill :=
  flash h η ((d.noteAt x η m k).coded h η)

def window (d : Desk) (x : V 3) (h : M) (f : V 3 → ℝ) (η : V 3) : Bill :=
  ∑ j : Label, seat h f j.1 η • ticket d x h η j.1 j.2

section
variable [Plane.API] [Wave.LiftAPI]
  (d : Desk) (x : V 3) {h : M} (hp : h.PosDef)
include hp

lemma sum_ticket {η} (he : η ≠ 0) (m : Bool) :
    ∑ k, ticket d x h η m k = (-(1/2):ℝ) • src h (rev m η) := by
  simp only [ticket, flash, Note.burst hp he, Desk.noteAt,
    ← Finset.sum_smul, Finset.sum_neg_distrib, sum_tone hp (rev_ne m he)]

lemma quadrature {f : V 3 → ℝ} (hf : Integrable fun η => f η • rate h η) :
    (∫ η, window d x h f η) = -dose h f := by
  let g (η) := f η • rate h η
  have row (η) (he : η ≠ 0) (m) :
      ∑ k, seat h f m η • ticket d x h η m k =
        (-(1/2):ℝ) • g (rev m η) := by
    rw [← Finset.smul_sum, sum_ticket d x hp he, smul_comm]
    simp only [seat, div_eq_mul_inv, mul_smul, g, rate]
  have pair : window d x h f =ᵐ[volume]
      fun η => (-(1/2):ℝ) • (g (-η) + g η) := by
    have H : ∀ᵐ (η : V 3) ∂volume, η ≠ 0 := by simp [ae_iff]
    filter_upwards [H] with η he
    rw [window, Fintype.sum_prod_type, Fintype.sum_bool, row _ he, row _ he, smul_add]; rfl
  have hm : MeasurePreserving (MeasurableEquiv.neg (V 3)) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    change Measure.map (fun η => -η) volume = volume
    simpa [abs_pow] using Measure.map_addHaar_smul (volume (α := V 3))
      (show (-1:ℝ) ≠ 0 by norm_num)
  have hm' : Integrable fun η => g (-η) := (hm.integrable_comp hf.1).mpr hf
  have e : (∫ η, g (-η)) = ∫ η, g η := hm.integral_comp' g
  rw [integral_congr_ae pair, integral_smul, integral_add hm' (show Integrable g from hf), e,
      ← two_smul ℝ, ← mul_smul, show -(1/2)*2 = (-1:ℝ) by norm_num, neg_one_smul]
  rfl

end

/-- The mixed spark for the linear response. -/
def double (h : M) (η : V 3) (u v : Stack) : Bill :=
  Cof.mill.mix (toH h) (tip η u) (tip η v)

lemma double_zero (h : M) (η : V 3) (u : Stack) : double h η u 0 = 0 := by
  rw [double, Press.mix, tip_zero, map_zero, map_zero, _root_.zero_apply, add_zero]

lemma double_flash (h : M) (η : V 3) (u : Stack) (r : ℝ) :
    double h η u (r • u) = (2*r) • flash h η u := by
  rw [double, Press.mix, tip_smul, map_smul, map_smul,
      _root_.smul_apply, mul_smul, two_smul]; rfl

end

def Valued (h : M) (f : V 3 → ℝ) (v : Bill) : Prop :=
  (Integrable fun η => f η • rate h η) ∧ (∫ η, f η • rate h η) = v

namespace Valued
variable {h : M} {f g : V 3 → ℝ} {u v : Bill}

lemma of_band (hp : h.PosDef) (hf : Band f) : Valued h f (dose h f) :=
  ⟨(hf.smul (clear_rate hp)).int, rfl⟩

lemma mul (hf : Valued h f u) (r : ℝ) :
    Valued h (fun η => r * f η) (r • u) := by
  simp only [Valued, mul_smul, integral_smul]
  exact ⟨hf.1.smul r, congrArg _ hf.2⟩

lemma add (hf : Valued h f u) (hg : Valued h g v) :
    Valued h (fun η => f η + g η) (u + v) := by
  simp only [Valued, add_smul]
  rw [integral_add hf.1 hg.1, hf.2, hg.2]
  exact ⟨hf.1.add hg.1, rfl⟩

lemma gram (hp : h.PosDef) (hf : Band f) (l : Debit) :
    Valued h (fun η => f η * l (src h η)) (Rh.gram h f l) := by
  simp only [Valued, mul_smul]
  exact ⟨(ContinuousLinearMap.apply ℝ Bill l).integrable_comp
    (hf.smul (clear_bond hp)).int, (gram_apply hp hf l).symm⟩

lemma integral [Plane.API] [Change.API] [Wave.LiftAPI] (hp : h.PosDef)
    (hf : Valued h f v) (d : Desk) (x : V 3) {p : V 3 → Bill}
    (e : ∀ η, p η = window d x h f η) : (∫ η, p η) = -v := by
  rw [funext e, quadrature _ _ hp hf.1, ← hf.2]; rfl

end Valued

namespace Slate

variable (s : Slate) (i : Side)

def owe (x : V 3) : Bill :=
  dose (s.H i x) ((s.desk i).d x)

def pulse (q : Spot Color → Bill) (x : V 3) : Bill :=
  ∫ η, Film.beam (s.w i) q x η

variable [Change.API]

def hit (a : Spot Color → Stack) (p : Spot Color) : Bill :=
  flash (s.H i p.x) p.η (a p)

def reply (l : Debit) (p : Spot Color) : Bill :=
  double (s.H .past p.x) p.η (s.coded .past p) (s.fresh (some l) p)

lemma reply_old (l) (x η m k) : s.reply l (older x η m k) = 0 := by
  rw [reply, older, s.fresh_out, double_zero]

lemma reply_new (l) (x η m k) :
    s.reply l (newer .past x η m k) =
      (2 * l (src (s.H .past x) (rev m η))) •
        s.strength (newer .past x η m k) ^ 2 •
          ticket (s.desk .past) x (s.H .past x) η m k := by
  have e : s.fresh none (newer .past x η m k) = s.coded .past (newer .past x η m k) :=
    s.fresh_none ..
  rw [reply, s.fresh_some, e, double_flash, coded, flash_smul]
  rfl

end Slate

namespace Slate.Coherent

variable {s : Slate} (hs : s.Coherent) (i : Side)
include hs

lemma owe (x) :
    Valued (s.H i x) ((s.desk i).d x) (s.owe i x) :=
  .of_band (hs.sound.pos i x) (hs.band i x)

lemma pay (x) :
    Valued (s.H i x) (s.ink i x) (s.pay i x) :=
  .of_band (hs.sound.pos i x) (hs.sound.band i x)

variable [Change.API] [Plane.API] [Wave.LiftAPI]

lemma pulse_coded (x) :
    s.pulse i (s.hit i (s.coded i)) x =
      -(X s.P x ^ 2 • s.owe i x + Y s.P x ^ 2 • s.pay i x) := by
  have h : Valued (s.H i x) (s.inkMix i x)
      (X s.P x ^ 2 • s.owe i x + Y s.P x ^ 2 • s.pay i x) :=
    ((hs.owe i x).mul _).add ((hs.pay i x).mul _)
  refine Valued.integral (hs.sound.pos i x) h (s.desk i) x fun η => ?_
  exact hs.beam i x η _ (fun u => flash (s.H i x) η (u.coded (s.H i x) η))
    fun _ => flash_smul ..

lemma pulse_disk {x} (hx : X s.P x ≠ 0) :
    s.pulse i (s.hit i (s.disk i)) x = -s.owe i x := by
  refine Valued.integral (hs.sound.pos i x) (hs.owe i x) (s.desk i) x fun η => ?_
  refine beam_pair _ _ i _ _ (fun m k =>
    seat (s.H i x) ((s.desk i).d x) m η • ticket (s.desk i) x (s.H i x) η m k) ?_
  intro m k
  rw [hs.w_older _ _ _ _ _ hx, hit, hit, newer, s.disk_out, flash_zero, smul_zero, add_zero]
  change _ • flash (s.H i x) η ((1:ℝ) • (s.note i _).coded ((s.desk i).h x) η) = _
  rw [one_smul, hs.slice i hx]
  rfl

lemma pulse_reply (l) (x) :
    s.pulse .past (s.reply l) x = s.scale x l := by
  rw [Scene.scale, _root_.smul_apply, neg_mul, neg_smul]
  let h := s.H .past x
  let f := s.ink .past x
  have hp : h.PosDef := hs.sound.pos .past x
  have hf : Band f := hs.sound.band .past x
  refine Valued.integral hp ((Valued.gram hp hf l).mul _) (s.desk .past) x fun η => ?_
  refine beam_pair _ _ .past _ _ (fun m k =>
    seat h (fun a => (2 * Y s.P x ^ 2) * (f a * l (src h a))) m η •
      ticket (s.desk .past) x h η m k) ?_
  intro m k
  rw [s.reply_old, s.reply_new, smul_zero, zero_add, smul_comm]
  rw [← mul_smul (s.w _ _), hs.w_newer, ← mul_smul]
  dsimp only [h, f, seat]
  congr 1
  ring

lemma toll [InitialAPI] [SecondAPI] (x) :
    s.pulse i (s.hit i (s.coded i)) x -
      X s.P x • s.pulse i (s.hit i (s.disk i)) x +
      (1 - X s.P x - Z s.P x) • Cof.mill.demand (s.a i) x =
      (X s.P x - X s.P x ^ 2) • (s.owe i x - s.pay i x) := by
  have h₁ : X s.P x • s.pulse i (s.hit i (s.disk i)) x =
      X s.P x • - s.owe i x := by
    by_cases hx : X s.P x = 0
    · rw [hx, zero_smul, zero_smul]
    rw [hs.pulse_disk i hx]
  have h₂ : (1 - X s.P x - Z s.P x) • Cof.mill.demand (s.a i) x =
      (1 - X s.P x - Z s.P x) • s.pay i x := by
    rcases le_total (reach s.P x) s.P.D with hx | hx
    · have hx' : reach s.P x ≤ 5*s.P.D/2 := by linarith only [hx, hs.room.D]
      rw [Z, hs.room.X_low hx', hs.room.Y_low hx']
      norm_num
    rcases le_total (reach s.P x) s.P.R with hy | hy
    · rw [hs.sound.demand_pay i ⟨hx, hy⟩]
    have hz : 11*s.P.R/40 ≤ reach s.P x := by linarith only [hy, hs.room.R]
    rw [hs.room.X_high (hs.room.far hz), hs.room.Z_high hz]
    norm_num
  rw [hs.pulse_coded, h₁, h₂, Z]
  module

end Slate.Coherent

/-! ## Producing the waves

Positive-frequency fresh amplitude as a score on the white packet.
This part of the construction can be common across two films if
they share tunes: play the same wave through both.
-/

private lemma cd_key [Change.API] {h : M} (hp : h.PosDef) (v : Stack) :
    ContDiffAt ℝ ∞ (fun z => key z.1 z.2) (h, v) :=
  ((((cd_toH hp.det_pos).fderiv_right (by simp)).comp (h, v) contDiffAt_fst).clm_apply
    contDiffAt_snd.fst).prodMk
    ((Change.API.enc (z := (h, v.2)) hp.det_pos).comp (h, v)
      (contDiffAt_fst.prodMk contDiffAt_snd.snd)).snd

lemma cd_coded [Wave.LiftAPI] [Change.API] {h : M} {η : V 3} (hp : h.PosDef)
    (he : η ≠ 0) (v : Pol) (l : F.LongValue) :
    ContDiffAt ℝ ∞ (fun z => (Note.mk false v z.2.2).coded z.1 z.2.1) (h, η, l) := by
  have ga : ContDiffAt ℝ ∞ (fun z : M × V 3 × F.LongValue =>
      z.2.2 (TT z.1 z.2.1 v)) (h, η, l) :=
    contDiffAt_snd.snd.clm_apply ((cd_TT hp he v).comp (h, η, l)
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const)))
  have inp := contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    ((contDiffAt_const (c := v)).prodMk ga))
  exact (cd_key hp _).comp (h, η, l) (contDiffAt_fst.prodMk
    (((cd_ac hp he v _).comp (h, η, l) inp).prodMk ((cd_bc hp he v _).comp (h, η, l) inp)))

lemma rad_ring : Drum ring (fun z => rad z.2) :=
  .freq compact_ring fun _ hz => contDiffAt_rad (Drum.ring_ne hz)

lemma long_ring {l : Hy F.Long} (h : F.LongGood l) : Drum ring l := by
  refine ⟨h.per.mono fun hp _ hz => hp _ (Drum.ring_ne hz), fun z hz => ?_⟩
  have hr : Drum rim l :=
    ⟨h.per.mono fun hp _ hz => hp _ (Drum.ring_ne (rim_sub hz)),
      fun z hz => h.jet z (hz.mono fun hz => (rad_eq _).symm.trans hz)⟩
  have ri : Drum ring (fun z => (rad z.2)⁻¹) :=
    Drum.freq compact_ring fun _ hz =>
      (contDiffAt_rad (Drum.ring_ne hz)).inv (rad_pos_iff.mpr (Drum.ring_ne hz)).ne'
  have hl : Drum ring (fun z => (rad z.2)⁻¹ • l (z.1, dir z.2)) :=
    ri.bilin hr.circle (ContinuousLinearMap.lsmul ℝ ℝ)
  refine (hl.jet z hz).congr ?_
  filter_upwards [h.hom, hz] with _ hom hz
  filter_upwards [continuousAt_snd.eventually_ne (Drum.ring_ne hz)] with q hq
  have e : dir q.2 ≠ 0 := Drum.ring_ne (rim_sub (show dir q.2 ∈ rim from rad_dir hq))
  rw [← hom _ _ e _ (rad_pos_iff.mpr hq), rad_smul_dir]

lemma Tempo.gain_barrel (p : Tempo) : Barrel (fun z => p.s.gain z.1 z.2) where
  per := p.ok.mono fun hs η _ x k => congrFun (hs.per_gain x k) η
  jet _ hz := p.jets_gain hz
  off := .of_forall fun _ _ hz => not_ne_iff.mp fun hn => hz (chi_collar (p.s.gain_chi hn))

/-- Regularity assumptions for making score symbols (and the
rotation portals). -/
structure Craft (s : Hy Slate) : Prop where
  ok : Ev s.Coherent
  long : F.LongGood (s.desk .past).long
  gain : Barrel (fun z => s.gain z.1 z.2)
  space (i : Side) : Space (s.H i)
  h (i : Side) : Macro (s.H i) 1
  y : Macro (Y s.P) 1
  rotation : Macro (turn s.P) 1

namespace Slate

/-- Coded amplitude score at direct frequency. -/
def score (s : Slate) (l : Option Debit) (k : Key) (z : PS 3) : Stack :=
  s.dial l z.1 z.2 •
    ((s.desk .past).noteAt z.1 z.2 false k).coded (s.H .past z.1) z.2

lemma wave_conj (s : Slate) (l : Option Debit) (k : Key) (x η : V 3) :
    s.wave l ⟨x, η, true, true, k⟩ = swap (s.score l k (x, -η)) := by
  let v := ((s.desk .past).noteAt x (-η) false k).forms (s.H .past x) (-η)
  change s.dial l x (-η) • key _ (swap v) = orient .future (s.dial l x (-η) • key _ v)
  rw [key_swap, (orient_linear _).map_smul]; rfl

lemma wave_old (s : Slate) (l) (k) (x η) (m) :
    s.wave l ⟨x, η, false, m, k⟩ = 0 := zero_smul ℝ _

end Slate

namespace Craft
variable [TorBoxAPI] {s : Hy Slate} (hc : Craft s)
include hc

lemma field (i : Side) : Drum ring (fun z => s.H i z.1) :=
  .inSpace (hc.h i).smooth.per (hc.h i).jet

lemma chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : M × V 3 → E)
    (hf : ∀ {h : M} {η : V 3}, h.PosDef → η ≠ 0 → ContDiffAt ℝ ∞ f (h, η)) (i) :
    Drum ring (fun z => f (s.H i z.1, z.2)) :=
  ((hc.field i).prod (.snd compact_ring)).then_smooth
    (s := {h : M | h.PosDef} ×ˢ ring)
    (fun _ hz => hf hz.1 (Drum.ring_ne hz.2))
    (fun _ hz => (hc.space i _).prod (Halo.of_isCompact compact_ring hz))

lemma dial (l : Option Debit) : Barrel (fun z => s.dial l z.1 z.2) := by
  have m : Drum ring (fun z => Slate.modulator l (src (s.H .past z.1) z.2)) := by
    cases l
    · exact .const 1
    · exact (hc.chart (fun z => src z.1 z.2) cd_src .past).map _
  exact {
    toDrum := m.bilin hc.gain.toDrum (ContinuousLinearMap.lsmul ℝ ℝ)
    off := hc.gain.off.mono fun ho x η he => mul_eq_zero_of_right _ (ho x η he)
  }

lemma score [Wave.LiftAPI] [Change.API] (l : Option Debit) (k : Key) :
    Barrel (s.score l k) := by
  have m := long_ring hc.long
  exact (hc.dial l).smul <|
    ((hc.field .past).prod ((Drum.snd compact_ring).prod m)).then_smooth
      (f := fun z => (Note.mk false (polUnit k) z.2.2).coded z.1 z.2.1)
      (s := {h : M | h.PosDef} ×ˢ ring ×ˢ univ)
      (fun _ hz => cd_coded hz.1 (Drum.ring_ne hz.2.1) _ _)
      (fun z hz => (hc.space .past _).prod ((Halo.of_isCompact compact_ring hz).prod
        (Halo.univ_of_norm (m.jet z hz).val)))

end Craft

def loScore (s : Hy Slate) (l : Option Debit) : Duet.Score Key M :=
  fun k z => rad z.2 • (s.score l k z).1

def hiScore (s : Hy Slate) (l : Option Debit) : Duet.Score Key M :=
  fun k z => (s.score l k z).2

lemma Duet.again_zero (m : Bool) [UIdx] (p : Spot Color) :
    (Duet.again m (0 : Duet.Score Key M) p) = 0 := by
  rcases p with ⟨x, η, _|_, b, k⟩
  · rfl
  · cases b <;> cases m
    · rfl
    · rfl
    · rfl
    · exact neg_zero

lemma lo_again (s : Hy Slate) (l : Option Debit) [UIdx] (p : Spot Color) :
    Duet.again false (loScore s l) p = eucl p.η • (s.wave l p).1 := by
  rw [← rad_eq]
  rcases p with ⟨x, η, _|_, m, k⟩
  · rw [s.wave_old, Prod.fst_zero, smul_zero]; rfl
  · cases m
    · rfl
    rw [s.wave_conj]
    change rad (-η) • _ = _
    rw [rad_neg]; rfl

lemma hi_again (s : Hy Slate) (l : Option Debit) [UIdx] (p : Spot Color) :
    Duet.again true (hiScore s l) p = (s.wave l p).2 := by
  rcases p with ⟨x, η, _|_, m, k⟩
  · rw [s.wave_old]; rfl
  · cases m
    · rfl
    rw [s.wave_conj]; rfl

def evenM : M ⟶ᵣ M :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ M +
    (Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap.toContinuousLinearMap)

lemma evenM_symm (v : M) : (evenM v).IsSymm := by
  change ((2:ℝ)⁻¹ • (v + vᵀ)).IsSymm
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

lemma evenM_fix {v : M} (hv : v.IsSymm) : evenM v = v := by
  change (2:ℝ)⁻¹ • (v + vᵀ) = _
  rw [hv.eq, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma Slate.Coherent.wave_symm [Plane.API] {s : Slate} (hs : s.Coherent) (l) (p) :
    (s.wave l p).1.IsSymm ∧ (s.wave l p).2.IsSymm :=
  let h := (s.note .past p).coded_symm (hs.sound.pos .past p.x) p.η
  ⟨h.1.smul _, h.2.smul _⟩

abbrev Notes [Freq] := Key → Bool → Shot ℝ

section
variable [Freq] {S : Session} (c : Codec S) (notes : Notes) (s : Hy Slate)
  (l : Option Debit)

def singLo : Shot M :=
  fun t => lighter (Duet.perform c notes (Duet.up (loScore s l)) (Duet.up 0) t)

def singHi : Shot M :=
  Duet.perform c notes (Duet.up 0) (Duet.up (hiScore s l))

def sing : Shot Stack :=
  fun t => fun x => (evenM (singLo c notes s l t x), evenM (singHi c notes s l t x))

/-- Fresh waves played through the codec. -/
def play : Shot Stack :=
  fun t => Y s.P • project (sing c notes s l t)

lemma play_out (t) [UIdx] {x} (hx : Y s.P x = 0) :
    play c notes s l t x = 0 := by
  change Y s.P x • (_ : Stack) = 0
  rw [hx, zero_smul]

variable [Later] [Harmony] [TorBoxAPI]

lemma play_symm (t) [UIdx] : Constraint.IsSymm (play c notes s l t) :=
  cut_symm _ (project_symm fun _ => ⟨evenM_symm _, evenM_symm _⟩)

variable [Wave.LiftAPI] [Change.API]
  {c notes s} {I : Type} [Fintype I] {F : Film c I Color}

namespace Craft

variable (hc : Craft s) (hn : Duet.Tune F notes)
include hc hn

lemma low : F.Low (singLo c notes s l) 0 (fun p => (s.wave l p).1) := by
  have hs (k) : Barrel (loScore s l k) :=
    let q := (hc.score l k).map (ContinuousLinearMap.fst ℝ M M)
    { toDrum := rad_ring.bilin q.toDrum (ContinuousLinearMap.lsmul ℝ ℝ)
      off := q.off.mono fun h x η he => by
        change rad η • (s.score l k (x, η)).1 = 0
        rw [show (s.score l k (x, η)).1 = 0 from h x η he, smul_zero] }
  unfold singLo
  apply Film.Ray.low
  exact (hn.ring (a := loScore s l) (b := 0) hs (fun _ => Barrel.zero)).change_amp
    (.of_forall fun p _ => ⟨lo_again s l p, Duet.again_zero _ _⟩)

lemma high : F.High (singHi c notes s l) 0 (fun p => (s.wave l p).2) := by
  have hs (k) : Barrel (hiScore s l k) :=
    (hc.score l k).map (ContinuousLinearMap.snd ℝ M M)
  exact .of_ray ((hn.ring (a := 0) (b := hiScore s l) (fun _ => Barrel.zero) hs).change_amp
    (.of_forall fun p _ => ⟨Duet.again_zero _ _, hi_again s l p⟩))

variable [Plane.API]

lemma stave : F.Stave (sing c notes s l) 0 (s.wave l) where
  low := ((hc.low l hn).map evenM).congr (always fun _ _ => rfl)
    (.of_forall (funext fun _ => map_zero _))
    (hc.ok.mono fun hs p _ => evenM_fix (hs.wave_symm l p).1)
  high := ((hc.high l hn).map evenM).congr (always fun _ _ => rfl)
    (.of_forall (funext fun _ => map_zero _))
    (hc.ok.mono fun hs p _ => evenM_fix (hs.wave_symm l p).2)

theorem perform : F.Fresh (play c notes s l) (s.fresh l) := by
  refine ((hc.stave l hn).project ?_).cut hc.y
  filter_upwards [hc.ok, F.far] with _ hs hf p hp
  exact ((s.note .past p).silent (hs.sound.pos .past p.x) (hf p hp).1).smul _

end Craft
end

/-! ## Producing the final rotation

Any fields meeting the Stave profiles (in decoded variables)
suffice as inputs; they contain enough information to reconstruct
the desired rotation profile microlocally.
-/

lemma Slate.twist_weight (s : Slate) (i : Side) (p : Spot Color) (he : p.η ≠ 0) :
    rotH (s.H i p.x) (dir p.η) (eucl p.η • (s.forms i p).1) +
    rotK (s.H i p.x) (dir p.η) (s.forms i p).2 = eucl p.η • s.twist i p := by
  have hr := inv_pos.mpr (rad_pos_iff.mpr he)
  rw [dir, rotH_smul _ _ hr, rotK_smul _ _ hr, inv_inv, rad_eq, _root_.smul_apply, map_smul,
      ← smul_add, forms, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul,
      ← smul_add, Note.turn_from_forms]
  rfl

lemma Slate.Coherent.turn_twist {s : Slate} (hs : s.Coherent) (i : Side) (p : Spot Color) :
    turn s.P p.x • s.twist i p = s.twist i p := by
  by_cases hp : s.strength p = 0
  · rw [twist, hp, zero_smul, smul_zero]
  rw [hs.turn_on hp, one_smul]

namespace Craft

open Film Side
variable [TorBoxAPI] {s : Hy Slate} (hc : Craft s) (i : Side)

def portalH : Portal M LorAlg where
  a z := rotH (s.H i z.1) z.2
  b := 0
  ha := (hc.chart (fun z => rotH z.1 z.2) cd_rotH i).mono rim_sub
  hb := .zero
  even := .of_forall fun _ _ _ => rotH_neg ..
  odd := .of_forall fun _ _ _ => neg_zero.symm

def portalK : Portal M LorAlg where
  a := 0
  b z := rotK (s.H i z.1) z.2
  ha := .zero
  hb := (hc.chart (fun z => rotK z.1 z.2) cd_rotK i).mono rim_sub
  even := .of_forall fun _ _ _ => rfl
  odd := .of_forall fun _ _ _ => rotK_neg ..

variable [Freq] [Later] [Harmony] {S : Session} {c : Codec S} {I : Type} [Fintype I]
  {F : Film c I Color} {y : Shot Stack} {a : Stage Stack}
include hc

lemma twist (h : F.Stave y a (s.forms i)) :
    ∃ l : Shot LorAlg, F.Low l 0 (s.twist i) := by
  have h₁ := h.low.ray.portal (hc.portalH i)
  have h₂ := h.high.ray.portal (hc.portalK i)
  refine ⟨_, ((h₁.sub h₂).change_amp ?_).low⟩
  filter_upwards [F.far] with _ hf p hp
  simp only [Pi.sub_apply, Pi.zero_apply, portalH, portalK, map_zero, _root_.zero_apply, sub_zero,
    zero_sub, sub_neg_eq_add, add_zero, s.twist_weight i p (hf p hp).1, and_self]

theorem spin [Plane.API] (h : F.Stave y a (s.forms i)) :
    ∃ l : Shot G4,
      F.Low l 1 (fun p => (s.twist i p).mat) ∧
      (∀ᶠ t in S.hp, Ev (∀ x, LorentzBoost (l t x))) ∧
      ∀ t, Ev (∀ x, turn s.P x = 0 → l t x = 1) := by
  obtain ⟨r, hr⟩ := hc.twist i h
  let b : Shot LorAlg := fun t => turn s.P • r t
  have hb : F.Low b 0 (s.twist i) :=
    (hr.smul hc.rotation).congr (always fun _ _ => rfl)
      (.of_forall (funext fun _ => smul_zero _))
      (hc.ok.mono fun hs p _ => hs.turn_twist i p)
  have hh : ∀ _x : Hy (V 3), Halo 2 {(0:LorAlg)} 0 :=
    fun _ => .const rfl
  refine ⟨fun t => put ∘ b t, ?_, ?_, ?_⟩
  · exact (hb.chart (φ := put) (by rintro _ rfl; exact Plane.API.cd_put) hh).congr
      (always fun _ _ => rfl) (.of_forall (funext fun _ => put_zero))
      (.of_forall fun _ _ => by rw [Pi.zero_apply, Plane.API.d_put]; rfl)
  · exact (hb.halo hh).mono fun _ ha => ev_forall.mpr fun x =>
      (ha x).ev (p := fun z => LorentzBoost (put z))
        (by rintro _ rfl; exact Plane.API.put_boost)
  · exact fun t => .of_forall fun x hx => by
      change put (turn s.P x • r t x) = 1
      rw [hx, zero_smul, put_zero]

end Craft

/-! ## Running the welding machine

We now run the weld using the profiles of this chapter. Still no
local identifications with actual chamber here; work from disk
waves y (to be obtained later). The deterministic console contains
the effective family and disk desks. Its conditions include, besides
basic consistency and longitudinal gauge bounds, that in mixed
regions the charges of disk ink and setup ink agree to sharp O(1/N).

Output: a Weld with two kinds of assertions:

* Stave/Low profiles (including the chosen rotation).
* Exact relations to the disk fields y, and regularity
  to any fixed order (`Mix`). These are what yield the geometric
  conclusions later.
-/

open Side

lemma finiteSide : Finite Side :=
  Finite.of_injective bias (by intro i j; cases i <;> cases j <;> simp [bias])

attribute [local instance] finiteSide

structure Console extends Tempo where
  desks : Hy (Side → Desk)

def Console.sheet (b : Console) : Hy Slate := ⟨b.s, b.desks⟩

abbrev Takes := Side → Pair

def Scene.merge (s : Scene) (i : Side) (y z : Pair) : Pair :=
  splice (X s.P) (s.a i) y (orient i ∘ z)

section
variable [Change.API]

/-- Exact splicing conclusions in code coordinates. -/
structure Mix (s : Scene) (y : Takes) (w : Weld) (n : ℕ) : Prop where
  valid (i) : Constraint.Valid (w.d i)
  data (i) : ContDiff ℝ n (w.d i)
  per_data (i) : TPer (w.d i)
  cd (i) : ContDiff ℝ n (w.L i)
  per (i) : TPer (w.L i)
  boost (i) (x) : LorentzBoost (w.L i x)
  out (i) (x) : turn s.P x = 0 → w.L i x = 1
  together : ∃ z : Pair, Function.support z ⊆ yard s.P ∧
    ∀ i, encode (w.d i) = s.merge i (y i) z
  demand : Cof.mill.demand (encode (w.d .past)) =
    Cof.mill.target (X s.P) (Z s.P) (s.a .past) (y .past)

end

variable [Freq] {S : Session} {c : Codec S} {I : Type} [Fintype I]

/-- Films use our weights and have a common white packet of notes. -/
structure Link (s : Hy Slate) (F : Side → Film c I Color) (notes : Notes) : Prop where
  w (i) : Ev ((F i).w = s.w i)
  tune (i) : Duet.Tune (F i) notes

/-- Profile conditions for the output fields on a specified side. -/
structure Light (s : Hy Slate) (F : Film c I Color) (w : Toss → Hy Weld) (i : Side) :
    Prop where
  stave : F.Stave (fun t => (w t).d i) (s.base i) (s.forms i)
  low : F.Low (fun t => (w t).L i) 1 (fun p => (s.twist i p).mat)

structure Console.Ok (b : Console) : Prop where
  coherent : Ev b.sheet.Coherent
  long : F.LongGood (b.desks .past).long
  balance (x : Hy (V 3)) :
    ‖(X b.s.P x - X b.s.P x ^ 2) • (b.sheet.owe .past x - b.s.pay .past x)‖ ≲[sharp] N⁻¹

variable [TorBoxAPI]

lemma Console.Ok.craft {b : Console} (h : b.Ok) : Craft b.sheet :=
  ⟨h.coherent, h.long, b.gain_barrel, b.space, b.slow_H, b.slow_Y, b.slow_turn⟩

variable [Harmony] [Later]

lemma Film.Stave.oriented {F : Film c I Color} {y : Shot Stack} {A : Amp Color Stack}
    (h : F.Stave y 0 A) (i : Side) :
    F.Stave (fun t => orient i ∘ y t) 0 (fun p => orient i (A p)) := by
  cases i
  · exact h
  · exact ⟨h.low, h.high.neg.change_base (.of_forall (funext fun _ => neg_zero))⟩

omit [Freq] [TorBoxAPI] [Harmony] [Later] in
lemma oriented_symm {y : Pair} (h : Constraint.IsSymm y) (i : Side) :
    Constraint.IsSymm (orient i ∘ y) := by
  cases i
  · exact h
  · exact fun x => ⟨(h x).1, (h x).2.neg⟩

variable [Change.API] [Plane.API] [Wave.LiftAPI]

namespace Console.Ok

variable {b : Console} (hb : b.Ok)
  {F : Side → Film c I Color} {notes : Notes} (hl : Link b.sheet F notes)

def columns (b : Console) : Amp Color Stack :=
  join (X b.s.P) (b.sheet.disk past) (b.sheet.fresh none)

omit [TorBoxAPI] [Harmony] [Later] [Change.API] [Plane.API] [Wave.LiftAPI] in
lemma columns_coded (hb : b.Ok) :
    Ev (columns b = b.sheet.coded past) :=
  hb.coherent.mono fun h => funext fun p => h.join past p

def rig : (F past).Rig Cof.mill (b.s.a past) (columns b) (yard b.s.P) Tap where
  U := b.t.plot
  shell := b.room.mono fun h => h.shell
  patch := b.patch
  closed := .of_forall (closed_yard _)
  stdD := b.std_P.map yard
  stdU := b.std.map Track.plot
  G i := play c notes b.sheet (some (fork i))
  B i := b.sheet.fresh (some (fork i))
  R i := b.t.rail i b.ℓ
  fresh i := hb.craft.perform _ (hl.tune past)
  symm _ := always fun _ _ => play_symm c notes b.sheet _ _
  smooth := b.slow_rail
  rank := by
    filter_upwards [hb.coherent, b.rank, hl.w past, hb.columns_coded] with _ hs hr hw hc x hx v
    refine Eq.trans ?_ (hr x hx.2 v)
    refine Finset.sum_congr rfl fun i _ => congrArg ((b.t.rail i b.ℓ x v) • ·) ?_
    unfold Film.pulse Mill.responseAmp
    simp only [hw, hc]
    exact hs.pulse_reply _ _

variable [InitialAPI] [SecondAPI]
include hb hl

omit [TorBoxAPI] [Harmony] [Later] in
lemma toll (x : Hy (V 3)) :
    ‖(F past).toll Cof.mill (X b.s.P) (Z b.s.P) (b.s.a past)
      (b.sheet.disk past) (b.sheet.fresh none) x‖ ≲[sharp] N⁻¹ := by
  refine Budget.Bound.trans (.of_ev_eq ?_) (hb.balance x)
  filter_upwards [hb.coherent, hl.w past, hb.columns_coded] with _ hs hw hc
  unfold columns at hc
  unfold Film.toll Film.pulse Mill.spark
  simp only [hw, hc]
  exact congrArg norm (hs.toll past x)

variable [Repair.SolveAPI]

lemma blend {y : Toss → Hy Takes} (h : ∀ i,
    (F i).Stave (fun t => y t i) (b.s.a i) (b.sheet.disk i)) :
    ∃ z : Shot Stack,
      (∀ᶠ t in S.hp, Ev (Snip (yard b.s.P) (z t))) ∧
      (∀ᶠ t in S.hp, Ev (Cof.mill.demand (b.s.merge past (y t past) (z t)) =
        Cof.mill.target (X b.s.P) (Z b.s.P) (b.s.a past) (y t past))) ∧
      ∀ i, (F i).Stave (fun t => b.s.merge i (y t i) (z t))
        (b.s.a i) (b.sheet.coded i) := by
  let e := play c notes b.sheet none
  have he (i) : (F i).Fresh e (b.sheet.fresh none) :=
    hb.craft.perform none (hl.tune i)
  have out (t) [UIdx] (x) : Y b.s.P x = 0 → e t x = 0 :=
    play_out c notes b.sheet none t
  obtain ⟨v, hv, hn, hd⟩ := Film.weld
    (χ := X b.s.P) (A := b.sheet.disk past) (B := b.sheet.fresh none)
    (hb.rig hl) (Space.anchor (b.space past).encode)
    (h past) (he past)
    b.slow_X b.slow_Z b.slow_sew (b.room.mono fun h => h.sew_supp)
    (.of_forall fun t => b.room.mono fun h => h.within (out t)) (hb.toll hl)
  refine ⟨fun t => e t + v t, ?_, ?_, fun i => ?_⟩
  · filter_upwards [hn] with t hn
    filter_upwards [hn, b.room] with _ hn hr
    refine Snip.add ⟨play_symm c notes b.sheet none t, ?_⟩ hn
    exact fun x hx => hr.Y_supp fun hz => hx (out t x hz)
  · filter_upwards [hd] with t hd
    filter_upwards [hd] with _ hd
    rw [← hd]
    refine congrArg Cof.mill.demand ?_
    exact (add_assoc _ _ _).symm
  · have hs := ((he i).stave.adjust (show (F i).Veil v from hv)).oriented i
    exact ((h i).splice hs b.slow_X).change_amp
      (hb.coherent.mono fun h p _ => h.join i p)

/-- Run the machine, on two linked films and a pair of input waves
with disk profiles. -/
theorem run {y : Toss → Hy Takes}
    (h : ∀ i, (F i).Stave (fun t => y t i) (b.s.a i) (b.sheet.disk i))
    (hy : ∀ i, ∀ᶠ t in S.hp, Ev (Constraint.IsSymm (y t i))) :
    ∃ w : Toss → Hy Weld,
      (∀ i, Light b.sheet (F i) w i) ∧
      ∀ n : ℕ, ∀ᶠ t in S.hp, Ev (Mix b.s (y t) (w t) n) := by
  obtain ⟨z, hz, hd, hm⟩ := hb.blend hl h
  have ha i := b.ok.mono fun h => h.valid i
  let m (i) : Shot Stack := fun t => b.s.merge i (y t i) (z t)
  have hv (i) : ∀ᶠ t in S.hp, Ev (Constraint.Valid (m i t)) := by
    filter_upwards [(hm i).safe (b.space i).encode, hy i, hz] with t hs hy hz
    filter_upwards [hs, ha i, hy, hz] with _ hs ha hy hz
      using hs (splice_symm _ (Change.encode_valid ha).1 hy (oriented_symm hz.symm i))
  let d (i) : Shot Stack := fun t => decode (m i t)
  have hu (i) : (F i).Stave (d i) (b.s.base i) (b.sheet.forms i) := by
    refine Film.Stave.unkey (y := m i) ((hm i).change_amp ?_) (b.space i) (ha i)
    exact .of_forall fun p _ => (b.sheet.encode_forms i p).symm
  choose l low boost out using fun i => hb.craft.spin i (hu i)
  refine ⟨fun t => ⟨fun i => d i t, fun i => l i t⟩, fun i => ⟨hu i, low i⟩, fun n => ?_⟩
  filter_upwards [hz, hd, eventually_all.mpr hv, eventually_all.mpr boost,
    eventually_all.mpr fun i => (hu i).smooth,
    eventually_all.mpr fun i => (low i).smooth] with t hz hd hv boost ds ls
  filter_upwards [hz, hd, eventually_all.mpr hv, eventually_all.mpr boost,
    eventually_all.mpr fun i => out i t,
    eventually_all.mpr fun i => (ds i).per,
    eventually_all.mpr fun i => (ls i).per,
    eventually_all.mpr fun i => (ds i).cd n,
    eventually_all.mpr fun i => (ls i).cd n] with _ hz hd hv boost out dp lp dc lc
  have hm (i) : encode (d i t) = m i t := Change.encode_decode (hv i)
  exact ⟨fun i => Change.decode_valid (hv i), dc, dp, lc, lp, boost, out, ⟨_, hz.supp, hm⟩,
    (congrArg Cof.mill.demand (hm past)).trans hd⟩

end Console.Ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
