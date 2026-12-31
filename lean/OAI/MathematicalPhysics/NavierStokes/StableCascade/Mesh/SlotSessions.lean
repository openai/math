module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calendar
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Definition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ResponseSwitch
public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition
public import OAI.Analysis.AsymptoticField.Representatives

/-!
# Raw slot sessions (Paper IV, GP)

Shared identifiers for the physical runs. The point of the interface is:

* All data in one slot (whether chasing through chamber ingredients,
  booking environments, or claiming price comparisons, etc.) can be about
  the *same* session, even if proved in very different contexts.
* A basic bill will have three kinds of assertions:
  (i) at each session;
  (ii) relating two sessions, e.g. "these fields depend only on the past";
  (iii) comparisons to asymptotic chamber/model data (about sequences
  of sessions).
* After the physical wall solver, certain sessions can also use feedback.
  This is **before** asking for smooth global matching across placements.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Mesh

open Analysis.AsymptoticField Calendar Budget RegularStages

/-- Pricing checkpoints. Trip arriving at the minus chamber, minus chamber,
concurrent trips, main chamber, trip up to issuing. -/
inductive Desk
  | arrive | minus | sail | main | issue

/-- Session identifiers (also for open-wall play).

Unpacked access to cutoff relations: use Past, HasRate, HasReg, Now. -/
class SlotSession where
  Session : ℕ → Type
  nonempty : ∀ i, Nonempty (Session i)
  past : ∀ {i}, Session i → Session i → ℕ → ℕ → Prop
  rate : ∀ {i}, Session i → Session i → ℕ → ℕ → Prop
  regular : ∀ {i}, Session i → Session i → ℕ → ℕ → Prop
  singular : ∀ {i}, Session i → Session i → ℕ → ℕ → Prop
  /-- Through-input error allowance. This many credits for each data item. -/
  pay : Desk → (∀ i, Session i) → ℝ

attribute [instance] SlotSession.nonempty
export SlotSession (Session pay)

/-- Knot (b,k) strictly before knot (a,j).

This order, even for repeated times and year seams. -/
def Before (b k a j : ℕ) : Prop :=
  b < a ∨ b = a ∧ k < j

section

variable [SlotSession]

abbrev Test := ∀ i, Session i

section
variable [Params] [Scale] [Calendar]
variable {i : ℕ}

/-- A cutoff at a knot (age a, index j), two sessions agreeing
on inputs strictly before it. In particular incoming packet is
always in the past. Neither current wall input nor current
control is assumed to agree (this holds also in HasRate to Now). -/
structure Past (s s' : Session i) (a j : ℕ) : Prop where
  age : a ≤ width + 1
  knot : j ≤ K i
  past : SlotSession.past s s' a j

/-- Past plus agreement of any current (rate, accumulated) message
coming in. -/
structure HasRate (s s' : Session i) (a j : ℕ) : Prop
    extends Past s s' a j where
  rate : SlotSession.rate s s' a j

/-- HasRate plus any incoming regular. -/
structure HasReg (s s' : Session i) (a j : ℕ) : Prop
    extends HasRate s s' a j where
  regular : SlotSession.regular s s' a j

/-- HasReg plus any incoming singular. -/
structure Now (s s' : Session i) (a j : ℕ) : Prop
    extends HasReg s s' a j where
  singular : SlotSession.singular s s' a j

end

class Funded [Params] : Prop where
  lower (d : Desk) (s : Test) : (fee 954)⁻¹ ≤ pay d s
  upper (d : Desk) (s : Test) : pay d s ≤ (fee 951.6)⁻¹
  minus (s : Test) : pay .arrive s * fee 930 ≤ pay .minus s
  sail (s : Test) : pay .minus s * fee 944 ≤ pay .sail s
  main (s : Test) : pay .sail s * fee 930 ≤ pay .main s
  issue (s : Test) : pay .main s * fee 930 ≤ pay .issue s

theorem Funded.pos [Params] [Funded] (d) (s : Test) : 0 < pay d s :=
  (inv_pos.mpr (Real.exp_pos _)).trans_le (Funded.lower d s)

/-- After the physical wall solver. -/
class Swept where
  Trial : ∀ {i}, Session i → Prop
  /-- Preselected run for preload (also for predictions). -/
  padRun : ∀ i, Session i
  pad (i : ℕ) : Trial (padRun i)

export Swept (Trial padRun)

class Tight [Swept] [Scale] [Params] : Prop where
  upper (d : Desk) (s : Test) : (Ev i, Trial (s i)) → pay d s ≤ (fee 953)⁻¹

/-!
## Reading raw controls

A filtration at knots suffices for the control-dependent slot. Here we
also give a velocity history as a staircase. It has no slot-dependent
chronology other than these knots; the wall solver never needs to update
it.
-/

open PhysicalCascade

universe v

/-- A staircase, or more generally a trajectory which becomes
càdlàg through any change of values. -/
def MapsCad {E : Type v} (u : ℝ → E) : Prop :=
  ∀ {Y : Type v} [TopologicalSpace Y] (g : E → Y), IsCad (fun t => g (u t))

/-- Input wires for hardware. -/
class Command where
  /-- Before filtering. -/
  ctrl : ∀ {i}, Session i → ℕ → ℕ → Ctrl
  /-- Velocity history, after filtering. -/
  gust : ∀ {i}, Session i → ℝ → Flow

export Command (ctrl gust)

variable [Command] [Scale] [Params] [Calendar]

def donate {i} (s : Session i) : Mark → Flow :=
  edit i (ctrl s 0 (dona i))

def grant {i} (s : Session i) : Flow :=
  edit i (ctrl s 0 (assign i)) (assist i)

def Blank {i} (s : Session i) : Prop :=
  ∀ a j, ctrl s a j = 0

class Cabled [Almanac] : Prop where
  stepwise {i} (s : Session i) : MapsCad (gust s)
  apply {i} (s : Session i) {a j t} : a ≤ maxAge → t ∈ slice i a j →
    gust s t = vent i a j (ctrl s a j)
  covered {i} (s : Session i) (t : ℝ) :
    gust s t = 0 ∨ ∃ a ≤ maxAge, ∃ j, Positive i j ∧ t ∈ slice i a j
  control {i} {s s' : Session i} {a j} (h : Past s s' a j) {b k} :
    Before b k a j → ctrl s b k = ctrl s' b k
  velocity {i} {s s' : Session i} {a j} (h : Past s s' a j) :
    ∀ t < time i a j, gust s t = gust s' t
  blank {i} {s : Session i} : Blank s → ∀ t, gust s t = 0

class Preselected [Swept] : Prop where
  blank (i : ℕ) : Blank (padRun i)

end

/-!
## Approximation in valuation

Bookkeeping lemmas for chamber error bills.

When using the concrete raw estimates through a product, see
`open scoped RegularStages.Arrow.RawVS` (`RegularStages.Arrow.Rising`) for raw instances.
-/

/-- The comparison-to-model part of an error bill.

The sequence represents **some** point, whose discrepancy from the
target is priced. -/
def Approximates [Scale] (A : VS) (r : ℝ) (x : ∀ i, A.raw i) (y : A.X) : Prop :=
  ValNear x y r

namespace Approximates
open scoped FastCol

variable [Scale] {r R : ℝ} {A B : VS}
variable {x x' : ∀ i, A.raw i} {y y' : A.X}

theorem mono (h : Approximates A r x y) (hr : r ≤ R) :
    Approximates A R x y :=
  ValNear.mono h hr

theorem of_represents (h : Represents x y) (hr : 0 ≤ r) :
    Approximates A r x y :=
  h.valNear hr

theorem estimate (h : Approximates A r x y) (h' : Represents x y') :
    ‖y' - y‖ ≤ r := by
  obtain ⟨z, hz, hy⟩ := h
  rwa [h'.eq hz]

theorem trans (h : Approximates A r x y) (h' : ‖y - y'‖ ≤ r) :
    Approximates A r x y' :=
  ValNear.shift h h'

theorem congr (h : Approximates A r x y) (hx : Ev i, x i = x' i) :
    Approximates A r x' y := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := A.X) (Z₀ := A.raw)
  exact ValNear.congr h hx

theorem prod {w : ∀ i, B.raw i} {z : B.X} (hx : Approximates A r x y)
    (hw : Approximates B r w z) :
    Approximates (A ×ₚ B) r (fun i => (x i, w i)) (y, z) := by
  obtain ⟨_, hx, hy⟩ := hx
  obtain ⟨_, hw, hz⟩ := hw
  exact ⟨_, hx.prod hw, max_le hy hz⟩

theorem fst {x y} (h : Approximates (A ×ₚ B) r x y) :
    Approximates A r (fun i => (x i).1) y.1 := by
  obtain ⟨z, hz, hy⟩ := h
  exact ⟨_, hz.fst, le_trans (le_max_left ..) hy⟩

theorem snd {x y} (h : Approximates (A ×ₚ B) r x y) :
    Approximates B r (fun i => (x i).2) y.2 := by
  obtain ⟨z, hz, hy⟩ := h
  exact ⟨_, hz.snd, le_trans (le_max_right ..) hy⟩

section
variable [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
variable [ModelNorm A.X A.raw]

theorem add (h : Approximates A r x y) (h' : Approximates A r x' y') :
    Approximates A r (fun i => x i + x' i) (y + y') :=
  ValNear.add h h'

theorem sub (h : Approximates A r x y) (h' : Approximates A r x' y') :
    Approximates A r (fun i => x i - x' i) (y - y') :=
  ValNear.sub h h'

theorem poly (h : Approximates A r x y) : PolyGrowth x := by
  obtain ⟨_, hz, _⟩ := h
  exact hz.poly

theorem congr_rapid (h : Approximates A r x y) (hx : Rapid (x' - x)) :
    Approximates A r x' y := by
  obtain ⟨z, hz, hy⟩ := h
  exact ⟨z, hz.congr_rapid hx, hy⟩

theorem iff_growth (hx' : Represents x' y) :
    Approximates A (Real.exp r) x y ↔ x - x' ≼ scalePower r :=
  ValNear.exp_iff hx'

theorem eventually_lt (h : Approximates A r x y) (hx' : Represents x' y)
    (hr : r < Real.exp R) : Ev i, ‖x i - x' i‖ < scalePower R i := by
  obtain ⟨z, hz, hy⟩ := h
  exact (hz.sub hx').eventually_lt (hy.trans_lt hr)
end

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀]

theorem atCad {x} {y : MCad X} (h : Approximates (VS.of (MCad X)) r x y)
    {t₀ : RepresentativeSequence ℝ} {t : Hyper ℝ} (ht : Represents t₀ t) :
    Approximates (VS.of X) r (fun i => x i (t₀ i)) (y t) := by
  obtain ⟨z, hz, hy⟩ := h
  refine ⟨_, Rep.atCad hz ht, ?_⟩
  exact MCad.sub_apply z y t ▸ MCad.norm_le_iff.mp hy t

theorem cad_iff {x} {y : MCad X} :
    Approximates (VS.of (MCad X)) r x y ↔
      ∀ t : RepresentativeSequence ℝ, Approximates (VS.of X) r
        (fun i => x i (t i)) (y (Hyper.mk t)) := by
  refine ⟨fun h _ => h.atCad rfl, fun h => ?_⟩
  obtain ⟨z, hz⟩ := (poly_iff_represents (X := MCad X)).mp
    (MCad.poly_iff.mpr fun t => (h t).poly)
  refine ⟨z, hz, MCad.norm_le fun t => ?_⟩
  rw [MCad.sub_apply]
  have h := h t.seq
  rw [Hyper.mk_seq] at h
  exact h.estimate (Rep.atSeq hz t)

end

end Approximates

end StableCascade.Mesh

end

end OAI.MathematicalPhysics.NavierStokes
