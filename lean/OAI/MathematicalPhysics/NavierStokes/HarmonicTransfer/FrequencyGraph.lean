module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ObservationCoordinates
import Mathlib.Tactic.DeriveFintype

/-!
# Primary lines and controllers

Paper II A.9 prescribes pressure waves on a **fixed finite** set of carriers.
Each line has a primary wave (possibly nonaxisymmetric) and an axisymmetric
partner, of the same temporal label. This pairing is the key to the flux jet
construction in A.11.

A nonaxisymmetric primary is critical: no grating is used on that label.
The waves build up by resonant coupling. We use axisymmetric *controller*
waves (with gratings); each couples two critical lines. Thus all waves begin
from **axisymmetric incoming density**, as required by the geometry.

We group the lines into trios; controlled pairs form a star within each
nonaxisymmetric trio. Trios themselves are paired: opposite angular modes.
We also use two cross controllers between the two trios (only for the broad
class). As for trios of angular mode zero, no controllers are needed.

We allow temporal frequencies of both signs. As usual for real waves there
are also opposite labels at conjugate amplitudes.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

/-- Angular modes and shift requests from the jet step. -/
structure FrequencyGraph where
  Group : Type
  [finite : Fintype Group]
  [nonempty : Nonempty Group]
  mode : Group → ℤ
  shift : (Group × Bool) × Fin 3 → ℚ
  shift_ne (i) : shift i ≠ 0

namespace FrequencyGraph

attribute [instance] finite nonempty

variable (r : FrequencyGraph)

/-- Trio index. -/
abbrev Blk := r.Group × Bool

/-- Angular mode of the primaries in a trio. -/
def m (b : r.Blk) : ℤ := if b.2 then -r.mode b.1 else r.mode b.1

/-- Line index. Slot 0 is the root of its trio; 1,2 are leaves. -/
abbrev Idx := r.Blk × Fin 3

def Spin (i : r.Idx) : Prop := r.mode i.1.1 ≠ 0

/-- Index for nonaxisymmetric primary waves. -/
abbrev Yoke := {i : r.Idx // r.Spin i}

/-- Leading frequency range; roots positive, leaves negative. -/
def Interval (i : r.Idx) : Set ℝ :=
  if i.2 = 0 then Set.Ioo 1 (1 + 1 / 1000) else Set.Ioo (-(1 + 1 / 1000)) (-1)

/-- Obtain distinct indices by prescribing disjoint `b` ranges too. -/
theorem chooseLine :
    ∃ f : r.Idx ↪ ℕ, ∀ i, TL.a (TL.line (f i)) ∈ r.Interval i := by
  let k : r.Idx → ℕ := fun i => (Fintype.equivFin _ i).val
  have (i : r.Idx) : ∃ n, TL.a (TL.line n) ∈ r.Interval i ∧
      TL.b (TL.line n) ∈ Set.Ioo (k i : ℝ) ((k i : ℝ) + 1) := by
    refine TL.dense.exists_mem_open
      (s := r.Interval i ×ˢ Set.Ioo (k i : ℝ) ((k i : ℝ) + 1)) (.prod ?_ isOpen_Ioo)
      (.prod ?_ (Set.nonempty_Ioo.2 (lt_add_one _)))
    · unfold Interval; split <;> exact isOpen_Ioo
    · unfold Interval; split <;> apply Set.nonempty_Ioo.2 <;> norm_num
  choose f hf hg using this
  have h {i j} (e : f i = f j) : k i ≤ k j := by
    have lo := (hg i).1
    rw [e] at lo
    have := lo.trans (hg j).2
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this : k i < k j + 1)
  exact ⟨⟨f, fun _ _ e => (Fintype.equivFin _).injective
    (Fin.val_injective ((h e).antisymm (h e.symm)))⟩, hf⟩

def index : r.Idx ↪ ℕ := (r.chooseLine).choose

/-- Temporal label. -/
def line (i : r.Idx) : TL := .line (r.index i)

def atLabel (i : r.Idx) (n : ℤ) (σ : ℚ) : Label := ((r.line i, n), σ)

def primary (i : r.Idx) : Label := r.atLabel i (r.m i.1) 0
def partner (i : r.Idx) : Label := r.atLabel i 0 (r.shift i)

/-- The directed pairs from center to leaves; we let the first trio
in the group point also to the second. -/
structure Arrow (i j : r.Idx) : Prop where
  spin : r.Spin i
  group : i.1.1 = j.1.1
  side : i.1.2 ≤ j.1.2
  root : i.2 = 0
  leaf : j.2 ≠ 0

def Adj (i j : r.Idx) : Prop := r.Arrow i j ∨ r.Arrow j i

open Classical in
def neighbors (i : r.Idx) : Finset r.Idx := Finset.univ.filter (r.Adj i)

/-- Controller label coupling to i from j; always axisymmetric. -/
def ctrl (i j : r.Idx) : Label := ((r.line i - r.line j, 0), 0)

/-- To tune the controller, give it the *axial frequency* of this label.
In particular the cross controllers need broad class. -/
def bent (i j : r.Idx) : Label := r.primary i - r.primary j

/-- Leading speed offset. -/
def offset (l : Label) : ℝ := - TL.b (Label.tl l) / TL.a (Label.tl l)

/-- Coupling coefficient for adjacent i,j. -/
def coupling (i j : r.Idx) : ℝ :=
  -|TL.a (r.line i) - TL.a (r.line j)| /
    (|TL.a (r.line i)| * |TL.a (r.line j)| *
      (offset (r.primary i) - offset (r.primary j)) ^ 2)

abbrev Edge := {ij : r.Idx × r.Idx // r.Arrow ij.1 ij.2}

def root (e : r.Edge) : r.Idx := e.val.1
def leaf (e : r.Edge) : r.Idx := e.val.2

open Classical in
/-- Indexing the waves seeded by grating (up to reality). -/
inductive Seed : Type
  | prim (i : {i : r.Idx // ¬ r.Spin i})
  | mate (i : r.Idx)
  | edge (e : r.Edge)
  deriving Fintype

def seed : r.Seed → Label
  | .prim i => r.primary i
  | .mate i => r.partner i
  | .edge e => r.ctrl (r.root e) (r.leaf e)

def seedFreq : r.Seed → Label
  | .prim i => r.primary i
  | .mate i => r.partner i
  | .edge e => r.bent (r.root e) (r.leaf e)

/-- Seeded waves of pure type; used for auxiliary populations. -/
abbrev Aux := {s : r.Seed // r.seedFreq s = r.seed s}

def aux (s : r.Aux) : Label := r.seed s

/-- Labels where inverse dispersion can be expensive. -/
def Critical (l : Label) : Prop :=
  ∃ i, r.Spin i ∧ (Label.tl l = r.line i ∨ Label.tl l = -(r.line i))

/-- Those with the matching angular mode up to sign. -/
def Selected (l : Label) : Prop :=
  ∃ i, r.Spin i ∧ (Label.tl l = r.line i ∨ Label.tl l = -(r.line i)) ∧
    |Label.m l| = |r.m i.1|

/-- Labels where inverse dispersion can be expensive even in pure class. -/
def Resonant (l : Label) : Prop :=
  ∃ i, r.Spin i ∧ (l = r.primary i ∨ l = -(r.primary i))

/-- Allowable labels in the leading ansatz. -/
def Active (l : Label) : Prop :=
  (∃ i, Label.tl l = r.line i ∨ Label.tl l = -(r.line i)) ∨
  (∃ i j, r.Adj i j ∧ l = r.ctrl i j)

/-- Tighter restriction in pure class (could also omit cross controllers). -/
def PureWave (l : Label) : Prop :=
  r.Resonant l ∨ ∃ s, l = r.seed s ∨ l = -(r.seed s)

end FrequencyGraph

/-! ## Our finite family -/

variable [Capacity]

abbrev Family := Sum (Probe degree) (Probe Capacity.extra)

def Family.coords : Family → ℕ × ℕ
  | .inl s => (s.1.val, s.2.val)
  | .inr s => (s.1.val, s.2.val)

/-- Finite list of lines used for jet prescription (Paper II §§A9, A11).
For each probe, a grouped pair of trios, providing its angular mode in the
first trio. All six carriers have this probe's shift difference to their
respective partners. Additional groups are available via `Capacity.extra`. -/
def trios : FrequencyGraph where
  Group := Family
  -- Avoid reduction of large finite enumerations.
  finite := Classical.choice ⟨inferInstance⟩
  mode s := s.coords.1
  shift i := -((i.1.1.coords.2 : ℚ) + 1)
  shift_ne _ := neg_ne_zero.mpr (by positivity)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
