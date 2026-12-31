module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Tick
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.R

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Specification of a matching pair

Data (`Coil`) and conditions (here) concern one node, one echo. Tick =
order and variation degree, tone = also specifying harmonic. The spec
is on standard ticks; fields are internal (`ℋ`); supports use standard
widths. Use good fixed geometry `h`, frequency scale `K`, small parameter
`stepSize K.val`.

`Coil.Works` records the solution through a tick, `Coil.Before` through
the lower set strictly preceding a tick. We also use an intermediate state
`Coil.Open`, where the new outer row has been constructed (including
phases and amplitudes), possibly with the mean equation pending. This
ordering is convenient here since e.g. singular subtraction to prepare the
mean equation shares a recurrence with constructing the phases and amplitudes.

For the construction see `Builder`. See [V] K.
-/

open ER Veil Focus Focus.Rows

/-- Expansion parameter; agrees with `Focus.a`. -/
def stepSize (k : ℝ) : ℝ := k ^ (-(1/4 : ℝ))

def Strand.zone (s : Strand) (h : Hub) : Set Pt := match s with
  | .bg .. => h.dom
  | .front f _ => f.zone h

/-- Use nonzero harmonics in amplitude fields and the zeroth harmonic
everywhere else. -/
def Strand.used (s : Strand) (k : ℤ) : Prop := match s with
  | .front _ (.amp _) => k ≠ 0
  | _ => k = 0

def RealTone (S : Set Pt) (u : Sheet) (i : Tone) : Prop :=
  ∀ x ∈ S, coef i.opp u x = star (coef i u x)

def Vanishes (S : Set Pt) (u : Sheet) (i : Tone) : Prop :=
  ∀ x ∈ S, coef i u x = 0

def Hub.angles (h : Hub) (e : ℝ) (x : Pt) : Prop :=
  len (dir x - h.d) ≤ e ∨ len (dir x + h.d) ≤ e

def SlotLaw (h : Hub) (c : Coil) (s : Strand) (i : Tone) : Prop :=
  RealTone (s.zone h) (c s) i ∧ (¬s.used i.k → Vanishes (s.zone h) (c s) i)

/-- Far eikonal condition is all-orders. -/
def Ends (h : Hub) (u : Sheet) (i : Tone) : Prop :=
  ∀ n, term h .inner i.n (coef i u) n = 0

namespace Coil

variable (h : Hub) (K : Scale) (c : ℋ Coil)

/-- Bulk fields and ports at a tone. -/
structure Background (i : Tone) : Prop where
  slot (l : BG) : Ev (SlotLaw h c (.bg l) i)
  regular (l : BG) : Regular K.g h.dom (coef i (c (.bg l)))
  base (l : BG) (_ : i.n = 0) : Ev (∀ x ∈ h.dom, coef i (c (.bg l)) x =
    if i.δ then 0 else (h.bg (h.ax.lab x) l : ℂ))

/-- At each face. -/
structure Common (f : Face) (i : Tone) : Prop where
  slot (l : Front) : Ev (SlotLaw h c (.front f l) i)
  ph (l : Front) : PH K.g h f i.n (coef i (c (.front f l)))
  sing (l : IdS) (e : ℝ) (_ : h.b < e) :
    Ev (∀ x ∈ f.zone h, coef i (c.sing f l) x ≠ 0 → |x 0 - h.t| ≤ e)
  base (l : IdS) (_ : i.n = 0) : Ev (Vanishes (f.zone h) (c.sing f l) i)

/-- Outer fields: in addition to duty support of the singular mean,
also aperture support, radial localization of the singular mean,
base phase, eikonal and (except mean) wave equation. -/
structure OuterGood (i : Tone) : Prop extends Common h K c .outer i where
  localized (l : IdS) (e : ℝ) (_ : 0 < e) :
    Ev (∀ x ∈ h.punct, coef i (c.sing .outer l) x ≠ 0 → rad x ≤ e)
  rays (l : IdS) (e : ℝ) (_ : h.b < e) :
    Ev (∀ x ∈ h.punct, coef i (c.amp .outer l) x ≠ 0 → h.ray e x)
  phase (B : Branch) (_ : i.n = 0) :
    Ev (∀ x ∈ h.punct, coef i (c.chi .outer B) x =
      if i.δ then 0 else (h.chi B x : ℂ))
  eik (B : Branch) : Ev (Vanishes h.punct (c.eik h .outer B) i)
  fast (l : IdS) (_ : i.k ≠ 0) : Ev (Vanishes h.punct (c.outerWave h l) i)

/-- Inner fields: duty support, angular localization of amplitude
to all powers at infinity, primal leading far phase, eikonal (only
as an expansion at infinity), full wave equation. -/
structure InnerGood (i : Tone) : Prop extends Common h K c .inner i where
  active (l : IdS) (e : ℝ) (_ : h.b < e) :
    Ev (∀ x ∈ h.cyl, coef i (c.amp .inner l) x ≠ 0 → |x 0 - h.t| ≤ e)
  caps (l : IdS) (e : ℝ) (_ : h.b < e) :
    Ev (∀ n x, term h .inner i.n (coef i (c.amp .inner l)) n x ≠ 0 → h.angles e x)
  phase (B : Branch) (_ : i = 0) :
    Ev (∀ x ∈ h.cyl, 1 ≤ rad x → coef i (c.chi .inner B) x = -B.sgn)
  eik (B : Branch) : Ev (Ends h (c.eik h .inner B) i)
  wave (l : IdS) : Ev (Vanishes h.cyl (c.innerWave h l) i)

def Mean (z : Tick) : Prop :=
  ∀ i : Tone, i.tick = z → i.k = 0 → ∀ l : IdS, Ev (Vanishes h.punct (c.outerWave h l) i)

/-- Use with two lower sets of ticks: rows for outer fields,
columns (subset of rows) for inner fields and the outer mean equation.
Match terms even at a harmonic absent on one side (coefficient zero there). -/
structure Spec (rows cols : Set Tick) : Prop where
  bg (i : Tone) (_ : i.tick ∈ rows) : Background h K c i
  outer (i : Tone) (_ : i.tick ∈ rows) : OuterGood h K c i
  mean (z : Tick) (_ : z ∈ cols) : Mean h c z
  inner (i : Tone) (_ : i.tick ∈ cols) : InnerGood h K c i
  matching (n j : ℕ) (δ : Bool) (_ : ⟨n, δ⟩ ∈ rows) (_ : ⟨j, δ⟩ ∈ cols)
      (l : Front) (k : ℤ) :
    Ev (Cross h (stepSize K.val) n j (cell n k δ (c (.front .outer l)))
        (cell j k δ (c (.front .inner l))))

/-- Solved through tick `z`. -/
abbrev Works (z : Tick) : Prop := Spec h K c {x | x ≤ z} {x | x ≤ z}

/-- Solved on the lower set strictly preceding `z`. -/
abbrev Before (z : Tick) : Prop := Spec h K c {x | x < z} {x | x < z}

/-- Like `Before`, but also with row `z` (except possibly the mean equation). -/
abbrev Open (z : Tick) : Prop := Spec h K c {x | x ≤ z} {x | x < z}

/-- Compare one slot and tone on its domain. -/
def Agrees (d : ℋ Coil) (s : Strand) (i : Tone) : Prop :=
  Ev (Set.EqOn (coef i (c s)) (coef i (d s)) (s.zone h))

def UsedAt (rows cols : Set Tick) (s : Strand) (i : Tone) : Prop :=
  match s with
  | .front .inner _ => i.tick ∈ cols
  | _ => i.tick ∈ rows

/-- When the limiting packet aperture is positive (the linear probe case),
columns will be constructed only over a base with no waves. -/
def CanFinish (z : Tick) : Prop :=
  h.b = 0 ∨ ∀ i : Tone, i.tick < z → i.δ = false →
    ∀ l : IdS, Ev (Vanishes h.cyl (c.amp .inner l) i)

end Coil

/-- Radiation data at a single harmonic. -/
abbrev Trace := Pt → Ten ℂ

/-- Homogeneous amplitude transport from a vertex on one branch. -/
def liftTip (h : Hub) (B : Branch) (H : Trace) (x : Pt) : Ten ℂ :=
  (h.heart.χ (B.polar x))⁻¹ •
    (Conic.RC h.ax h.s h.g (h.label B x) (x 0)).mulVec (H (h.label B x))

structure Trace.OK (h : Hub) (K : Scale) (H : ℋ Trace) : Prop where
  regular : Regular K.g h.unit H
  support (e : ℝ) (_ : h.b < e) :
    Ev (∀ y ∈ h.unit, H y ≠ 0 → y ∈ h.cap e)

/-- Vertex radiation data for all harmonics, labelled by vertex time and
direction. Values refer to amplitude (scaled with radius, not flight
duration). -/
abbrev Tip := ℤ → Trace

structure Tip.OK (h : Hub) (K : Scale) (z : Tick) (T : ℋ Tip) : Prop where
  good (i : Tone) (_ : i.tick = z) : Trace.OK h K (T i.k)
  real (i : Tone) (_ : i.tick = z) :
    Ev (∀ y ∈ h.unit, T (-i.k) y = star (T i.k y))
  mean (i : Tone) (_ : i.tick = z) (_ : i.k = 0) : Ev (∀ y ∈ h.unit, T 0 y = 0)

namespace Coil

/-- Alter fields at a single tick. The callback returns an increment. -/
def edit (c : Coil) (z : Tick) (change : Strand → Tone → W) : Coil :=
  fun s => ⟨fun i => coef i (c s) + if i.tick = z then change s i else 0⟩

theorem coef_edit (c : Coil) (z : Tick) (F : Strand → Tone → W) (s : Strand) (i : Tone) :
    coef i (edit c z F s) = coef i (c s) + if i.tick = z then F s i else 0 := rfl

/-- Alter face fields. -/
def editFace (c : Coil) (z : Tick) (f : Face) (change : Front → Tone → W) : Coil :=
  edit c z fun
    | .bg _ => 0
    | .front g l => if f = g then change l else 0

/-- Add radiation by homogeneous propagation. -/
def tune (h : Hub) (c : Coil) (z : Tick) (B : Branch) (T : Tip) : Coil :=
  editFace c z .outer fun
    | .amp l => fun i x => liftTip h B (T i.k) x l
    | _ => 0

def innerChi0 (h : Hub) (B : Branch) : Sheet :=
  ⟨fun i => if i.δ = false ∧ i.k = 0 then
    fun x => awaken x • term h .outer 0 (fun y => (h.chi B y : ℂ)) i.n x
  else 0⟩

/-- Base (inactive) expansion through all orders. -/
def rest (h : Hub) : Coil
  | .bg l => Face.const (fun x => h.bg (h.ax.lab x) l)
  | .front .outer (.chi B) => Face.const (h.chi B)
  | .front .inner (.chi B) => innerChi0 h B
  | _ => 0

/-- Form of a leading wave insertion through tick z. -/
structure Starts (h : Hub) (c : ℋ Coil) (z : Tick) (T : ℋ Tip) : Prop where
  lower (s : Strand) (i : Tone) (_ : i.tick < z) : Agrees h c (rest h) s i
  quiet (s : Strand) (_ : ∀ f l, s ≠ .front f (.amp l)) (i : Tone) (_ : i.tick = z) :
    Agrees h c (rest h) s i
  wave (l : IdS) (i : Tone) (_ : i.tick = z) :
    Ev (∀ x ∈ h.punct, coef i (c.amp .outer l) x =
      liftTip h .incoming (T i.k) x l - liftTip h .outgoing (T i.k) x l)

/-- Regular residual at a mean step, after descaling back to unit-scale equation. -/
def RegularMean (h : Hub) (K : Scale) (c : ℋ Coil) (z : Tick) : Prop :=
  ∀ i : Tone, i.tick = z → i.k = 0 → ∀ l : IdS,
    ∃ u : ℋ W, Regular K.g h.dom u ∧
      Ev (∀ x ∈ h.punct, coef i (c.outerWave h l) x = rad x ^ 2 • u x)

end Coil

/-! ### Face edit API -/

abbrev Edit := Front → Tone → W

variable {f : Face} {z : Tick} {i : Tone} {l : Front} {g : Face} {c : Coil} {F : Edit}

theorem editFace_bg (l : BG) :
    coef i (c.editFace z f F (.bg l)) = coef i (c (.bg l)) := by
  simp [Coil.editFace, Coil.coef_edit]

theorem editFace_fr :
    coef i (c.editFace z f F (.front g l)) =
    coef i (c (.front g l)) + (if i.tick = z ∧ g = f then F l i else 0) := by
  by_cases e : f = g
  · subst g; simp [Coil.editFace, Coil.coef_edit]
  · simp [Coil.editFace, Coil.coef_edit, e, Ne.symm e]

theorem editFace_hit (e : i.tick = z) (l : Front) :
    coef i (c.editFace z f F (.front f l)) = coef i (c (.front f l)) + F l i := by
  simp [editFace_fr, e]

theorem editFace_add {G : Edit} :
    (c.editFace z f F).editFace z f G = c.editFace z f (F+G) := by
  funext s
  apply Rows.ext; intro i
  cases s
  · simp [editFace_bg]
  · rw [editFace_fr, editFace_fr, editFace_fr]; split
    · exact add_assoc ..
    · simp

theorem editFace_comm {G : Edit} :
    (c.editFace z f F).editFace z g G = (c.editFace z g G).editFace z f F := by
  funext s
  apply Rows.ext; intro i
  cases s
  · simp [editFace_bg]
  · simp only [editFace_fr]; exact add_right_comm ..

theorem editFace_zero : c.editFace z f 0 = c := by
  funext s
  apply Rows.ext; intro i
  cases s <;> simp [editFace_bg, editFace_fr]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
