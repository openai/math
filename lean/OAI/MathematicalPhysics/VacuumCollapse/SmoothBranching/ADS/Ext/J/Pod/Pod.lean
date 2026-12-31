module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BJetBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Operations

/-!
# The raw junction solves: data

In ADS `jbelt` these are the equations with **prescribed** wave
amplitudes, leaving slot residuals in the Einstein equation and
mismatches at the seam. Ultimately one wants to solve for amplitudes
etc. to eliminate these. We also return a moment of a boundary
current (Ward row).

* `Row`: inputs. `Tree`: outputs. These types are shared by the
  unloaded ("cold") and loaded ("warm") solves.
* Fields in Penrose scaling, pilot `G` unscaled.
* `ℤˣ` used for signs including side of MID (−1 active, +1 quiet).
* `Beat` main frequency offset, `Ink` for the wave factors.
* Grading over the finite `Tag σ`; `σ` leaves room for additional
  stamps (in loaded solves).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

/-! ## The grading alphabet -/

/-- Tags other than WKB stamps.

* `wave w`: wave strike (`w` the weight class).
* `pace e`: velocity insertion on team side `e`.
* `shift`: derivative correction from a tiny tone discrepancy.
* `reset`: active quiet-reset datum.
* `thru`: exterior inputs.
* `needle`: high script.
* `venue`: for loading (station vs. studio backgrounds).
-/
inductive Token
  | wave (w : Weight)
  | pace (e : ℤˣ)
  | shift
  | reset
  | thru
  | needle
  | venue
  deriving DecidableEq, Fintype

abbrev Tag (σ : Type) := Token ⊕ σ

abbrev Degree (σ : Type) := MI (Tag σ)

namespace Degree
variable {σ : Type}

/-- One occurrence of a token. -/
abbrev ofToken (t : Token) : Degree σ := MI.basis (.inl t)

/-- The degree in the junction tokens. -/
abbrev grade (d : Degree σ) : MI Token := d ∘ Sum.inl

def purePart (d : Degree σ) : Degree Empty :=
  Sum.elim d.grade Empty.elim

def inject (d : Degree Empty) : Degree σ :=
  Sum.elim d.grade (fun _ => 0)

/-- Unloaded. -/
def Dry (d : Degree σ) : Prop := ∀ a, d (.inr a) = 0

end Degree

variable [Zoom]

/-! ## Inputs -/

abbrev Atom (b : Book) := ℤˣ × b.Wave

/-- Inputs to the raw solves, in addition to

* stage `s`, pilot `G`, catalog `b`;
* a base shift `ρ` and a special micro-shift `δ`
  (each `b.Wave → K`);
* chamber data in a loaded solve.

These are complex data. `strike` prescribes amplitudes, not necessarily
one sign conjugate to the other. `pace` prescribes velocity (slow).
`reset` is an active stationary field; `thru` is an exterior input on
either side. Both fields use Penrose scaling, like the fields in the
raw solve. `needle` is the high script datum.

In `strike` and `pace` we use slow offsets only (first beat index zero).
The field and script data already include the Floquet character/twist
appropriate to their beat.
-/
@[ext (iff := false)]
structure Row (b : Book) where
  strike : Atom b → Beat → KC
  pace : b.Wave → Beat → KC
  reset : MF
  thru : ℤˣ → Beat → MF
  needle : Beat → Soft.Ribbon

namespace Row
variable {b : Book}

instance : Zero (Row b) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Add (Row b) := ⟨fun r t =>
  ⟨r.strike + t.strike, r.pace + t.pace, r.reset + t.reset,
    r.thru + t.thru, r.needle + t.needle⟩⟩
instance : Sub (Row b) := ⟨fun r t =>
  ⟨r.strike - t.strike, r.pace - t.pace, r.reset - t.reset,
    r.thru - t.thru, r.needle - t.needle⟩⟩

instance : SMul KC (Row b) := ⟨fun z r =>
  ⟨z • r.strike, z • r.pace, z • r.reset, z • r.thru, z • r.needle⟩⟩

instance : SMul K (Row b) := ⟨fun z r =>
  ⟨z • r.strike, z • r.pace, z • r.reset, z • r.thru, z • r.needle⟩⟩

def rev (r : Row b) : Row b where
  strike a i := r.strike (-a.1, a.2) (-i)
  pace k i := r.pace k (-i)
  reset := revF r.reset
  thru e i := revF (r.thru e (-i))
  needle i := Soft.revR (r.needle (-i))

def conjugate (r : Row b) : Row b where
  strike a i := conj (r.strike (-a.1, a.2) (-i))
  pace k i := conj (r.pace k (-i))
  reset := bar r.reset
  thru e i := bar (r.thru e (-i))
  needle i := Soft.conjR (r.needle (-i))

def Real (r : Row b) : Prop := r.conjugate = r

end Row

/-! ## Outputs -/

/-- What to read from a coefficient. -/
inductive Path (b : Book)
  | jump (a : Soft.Mark)
  | pay (a : Atom b)
  | ww (l : b.Wave → K)

/--
The main measurements are `read`:

* `jump`: quiet minus active free trace at MID (positive degree).
* `pay`: secular payment, i.e. each strike times the slot residual at
  the opposite slot, measured on the slow beat, **including**
  that strike in degree and Ink. Thus this is `conj A • s⁺` (when
  reading at a negative atom and with reality), not yet the sum
  or difference of the payments at the two signs.
* `ww`: Ward moment at an annihilator. This reads the time component
  of a boundary current with variation given by rotating the wave
  factors (each `m` gets `i (m · l)`), integrated with a wing cutoff,
  after testing out its slow beat.

The beats indexing `read` (and the other fields) are *offsets*:
the full frequency of each coefficient also includes the charge
of `m`.

We also return the fields (total), secular residuals, and the Ward
currents. The last includes the bare boundary current and, in the
loaded case, a correction term; `theta` doesn't incorporate the
cutoff yet.
-/
structure Tree (σ : Type) (b : Book) where
  read : Degree σ → Ink b.Wave → Beat → Path b → KC
  g : ℤˣ → Degree σ → Ink b.Wave → Beat → MF
  sec : Degree σ → Ink b.Wave → Beat → KC
  theta : (b.Wave → K) → ℤˣ → Degree σ → Ink b.Wave → Beat → K4 → Fin 4 → KC

variable {σ : Type} {b : Book}

namespace Tree

variable (T : Tree σ b) (d : Degree σ) (m : Ink b.Wave) (i : Beat)

abbrev jump : Soft.Ribbon := fun a => T.read d m i (.jump a)

abbrev pay (a : Atom b) : KC := T.read d m i (.pay a)

abbrev ww (l : b.Wave → K) : KC := T.read d m i (.ww l)

end Tree

/-- Degree in the wave letters required for a given ink. -/
def waves (b : Book) (m : Ink b.Wave) : Degree σ :=
  (m.map (fun a => Degree.ofToken (.wave (b.weight a.2)))).sum

/-- Degree has the right count of each wave letter. -/
def Count (b : Book) (d : Degree σ) (m : Ink b.Wave) : Prop :=
  ∀ w, d.grade (.wave w) = (waves (σ := σ) b m).grade (.wave w)

variable [Request] [Design] [Forecast]

/-- Full frequency at an ink and offset. -/
def freq (s : Stage) (b : Book) (m : Ink b.Wave) (i : Beat) : Freq :=
  b.charge m.word + (s.sound i, 0)

/-! ## Prices

All the following wage figures include the weight.
-/

/-- Admissible widths for *offsets*. (Full frequencies can include e.g.
a probe on top of this.) -/
def Width (s : Stage) (w : ℝ) :=
  1.1 * s.fy s.b' ≤ w ∧ w ≤ 2 * s.fy s.b'

/-- Wage of a shift tag, from smallness of the slow beat or micro-shift. -/
abbrev shiftWage (s : Stage) := s.fy (s.v 234.68)

/-- Loss per wave (unloaded). -/
abbrev rent (s : Stage) := s.fy (1 / s.v 230.489)

/-- Cheaper loss per wave, for wider gaps. -/
abbrev discount (s : Stage) := s.ny (s.v 230.4665)

/-- Fixed unloaded loss. -/
abbrev overhead (s : Stage) := s.fy (s.v 190)

/-- Input prices. -/
structure Wage (b : Book) where
  strike : Atom b → ℝ
  pace : ℤˣ → ℝ
  reset : ℝ
  thru : ℝ
  needle : ℝ

namespace Wage
variable (w : Wage b)

/-- Pricing the data (possibly plus `z`, e.g., for differences).
Price the reset only on a set `U`, as in the construction of anchors
with no exterior input and no script. -/
structure Pays (r : Row b) (U : Set K4 := Set.univ) (z : ℝ := 0) : Prop where
  strike (a) : Price (w.strike a + z) (r.strike a)
  pace (i) : Price (w.pace (b.side i) + z) (r.pace i)
  reset (X : K4) : X ∈ U → Price (w.reset + z) (r.reset X)
  thru : Price (w.thru + z) r.thru
  needle : Price (w.needle + z) r.needle

/-- Distribution over tokens except the charges depending directly
on Ink, and not counting the venue. -/
def token (s : Stage) : Token → ℝ
  | .pace e => w.pace e
  | .shift => shiftWage s
  | .reset => w.reset
  | .thru => w.thru
  | .needle => w.needle
  | _ => 0

/-- Input price counting all factors except loading. -/
def sum (s : Stage) (d : Degree σ) (m : Ink b.Wave) :=
  (m.map w.strike).sum + d.grade.weight (w.token s)

end Wage

/-- Output fee, `τ` per wave and `T` per other token. -/
def chargeFee [Finite σ] (τ T : ℝ) (d : Degree σ) {A : Type} (m : Ink A) :=
  m.card * τ + (d.size - (m.card : ℝ)) * T

/-! ## Scaling -/

/-- The basic scaling for tracking homogeneity.
We count strikes by Ink; other occurrences by degree.
No need to vary the shift-tagged term. -/
structure Scale (b : Book) where
  strike : Atom b → KC
  pace : ℤˣ → KC
  reset : KC
  thru : KC
  needle : KC

namespace Scale
variable (k : Scale b)

def act (r : Row b) : Row b where
  strike a := k.strike a • r.strike a
  pace i := k.pace (b.side i) • r.pace i
  reset := k.reset • r.reset
  thru := k.thru • r.thru
  needle := k.needle • r.needle

def token : Token → KC
  | .pace e => k.pace e
  | .reset => k.reset
  | .thru => k.thru
  | .needle => k.needle
  | _ => 1

def prod (d : Degree σ) (m : Ink b.Wave) : KC :=
  (m.map k.strike).prod * ∏ a ∈ MI.letters Token, k.token a ^ d.grade a

end Scale

/-! ## Freezing the slow offset -/

/-- Analyze at a fixed slow phase (`t` in radians). -/
def hold (s : Stage) (t : K) (f : Beat → KC) (i : Beat) : KC :=
  if i.2 ≠ 0 then 0 else
    ∫ᶻ j : s.topBeat.set, KC.phase (j.val.val * t) * f (i.1, j.val) ∂(tabZ _)

/-- Freeze, discarding exterior input. -/
def Row.freeze (r : Row b) (s : Stage) (t : K) : Row b where
  strike a := hold s t (r.strike a)
  pace k := hold s t (r.pace k)
  needle i a := hold s t (fun j => r.needle j a) i
  thru := 0
  reset := r.reset

/-! ## Admissible rotations -/

def Annihilates (b : Book) {A : Type} [AddCommGroup A] (f : b.Wave → A) : Prop :=
  ∀ m : Ink b.Wave, b.Clear m → m.word.dot f = 0

structure Rot (s : Stage) (b : Book) (l : b.Wave → K) : Prop where
  ann : Annihilates b l
  lifts : Lifts l
  price : Price (-s.ny (s.v 230.466)) l

def Path.Allowed (s : Stage) : Path b → Prop
  | .ww l => Rot s b l
  | _ => True

/-! ## Elementary degree calculus -/

omit [Request] [Design] [Forecast]

namespace Degree

omit [Zoom]

@[simp] theorem grade_zero : grade (0 : Degree σ) = 0 := rfl

@[simp] theorem grade_add (d e : Degree σ) : (d + e).grade = d.grade + e.grade := rfl

@[simp] theorem grade_ofToken (t : Token) :
    (ofToken t : Degree σ).grade = MI.basis t := by
  ext
  classical
  simp [grade, ofToken, MI.basis]

@[simp] theorem grade_basis_stamp (a : σ) :
    grade (MI.basis (.inr a) : Degree σ) = 0 := by
  ext
  simp [grade, MI.basis]

theorem dry_add_iff {d e : Degree σ} : (d + e).Dry ↔ d.Dry ∧ e.Dry := by
  simp [Dry, forall_and]

@[simp] theorem dry_empty (d : Degree Empty) : d.Dry := fun a => a.elim

@[simp] theorem purePart_grade (d : Degree σ) :
    d.purePart.grade = d.grade := rfl

@[simp] theorem inject_grade (d : Degree Empty) :
    (d.inject : Degree σ).grade = d.grade := rfl

@[simp] theorem dry_inject (d : Degree Empty) :
    (d.inject : Degree σ).Dry := fun _ => rfl

@[simp] theorem purePart_inject (d : Degree Empty) :
    (d.inject : Degree σ).purePart = d :=
  funext fun | .inl _ => rfl | .inr a => a.elim

theorem Dry.inject_purePart {d : Degree σ} (h : d.Dry) : d.purePart.inject = d :=
  funext fun | .inl _ => rfl | .inr a => (h a).symm

end Degree

section
variable (b) (m n : Ink b.Wave)

@[simp] theorem waves_zero : (waves b 0 : Degree σ) = 0 := by simp [waves]

@[simp] theorem waves_singleton (a : Atom b) :
    (waves b {a} : Degree σ) = Degree.ofToken (.wave (b.weight a.2)) := by
  simp [waves]

@[simp] theorem waves_add : (waves b (m + n) : Degree σ) = waves b m + waves b n := by
  simp [waves]

theorem waves_support {a : Tag σ} (ha : ∀ w, a ≠ .inl (.wave w)) : waves b m a = 0 := by
  induction m using Multiset.induction with
  | empty => simp
  | cons i m ih =>
    rw [← Multiset.singleton_add, waves_add, waves_singleton, Pi.add_apply,
      show Degree.ofToken _ a = 0 from MI.basis_ne (ha (b.weight i.2)), zero_add, ih]

@[simp] theorem waves_size [Finite σ] : (waves b m : Degree σ).size = m.card := by
  induction m using Multiset.induction with
  | empty => simp
  | cons i m ih =>
    rw [← Multiset.singleton_add, waves_add, waves_singleton,
      MI.size_add, ih, Degree.ofToken, MI.size_basis,
      Multiset.card_add, Multiset.card_singleton]

theorem count_waves : Count b (waves b m : Degree σ) m := fun _ => rfl

end

section
variable {d e : Degree σ} {m n : Ink b.Wave}

theorem Count.add (h : Count b d m) (k : Count b e n) :
    Count b (d + e) (m + n) := by
  intro w
  rw [waves_add, Degree.grade_add, Degree.grade_add, Pi.add_apply, h w, k w]
  rfl

theorem Count.waves_le (h : Count b d m) : waves b m ≤ d := by
  intro a
  by_cases ha : ∀ w, a ≠ .inl (.wave w)
  · exact (waves_support _ _ ha).le.trans (Nat.zero_le _)
  · push Not at ha
    obtain ⟨w, rfl⟩ := ha
    exact (h w).ge

theorem Count.card_le [Finite σ] (h : Count b d m) : m.card ≤ d.size := by
  rw [← waves_size (σ := σ) b]
  exact MI.size_mono h.waves_le

theorem Count.eq_waves [Finite σ] (h : Count b d m) (he : m.card = d.size) :
    d = waves b m :=
  (MI.eq_of_le_size h.waves_le (by rw [waves_size, he])).symm

theorem Count.empty [Finite σ] (h : Count b (0 : Degree σ) m) :
    m = 0 := by simpa using h.card_le

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
