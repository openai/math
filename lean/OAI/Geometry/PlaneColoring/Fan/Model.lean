module

public import OAI.Geometry.PlaneColoring.Fan.Palette
public import OAI.Geometry.PlaneColoring.Fan.View
public import OAI.Geometry.PlaneColoring.Cover.BeamDefinitions
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence

/-!
# Geometry seen by Fan

We work directly with the positive orientation in ℂ. For orientation
reversals downstream, conjugate the cover and data.

Each phase and sense carries simultaneous regular readings at **all**
centers in the plane, with a finite-subfamily recurrence condition. This
formulation simplifies the treatment of coincidences and of samples
fixed across monadic slots.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan
open FiniteModel Filter Set _root_.Topology

def shift (θ : ℝ) (t : Bool) (ε : ℝ) : ℝ := θ + (if t then ε else -ε)

/-- Cluster of regular readings on one side of a radius. -/
def Cluster (H : Cover) (x : ℂ) (θ : ℝ) (t : Bool) (p : Palette) : Prop :=
  ∃ᶠ ε in 𝓝[>] (0 : ℝ), H.Reading x (shift θ t ε) p

def Simultaneous (H : Cover) (α : ℝ) (t : Bool)
    (f : ℂ → ℤ → Palette) (s : Set (ℂ × ℤ)) : Prop :=
  ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ s, H.Reading z.1 (shift (α + z.2) t ε) (f z.1 z.2)

/-- A single phase of directions and readings. -/
structure Phase (H : Cover) where
  α : ℝ
  read : Bool → ℂ → ℤ → Palette
  sync (t) (s : Set (ℂ × ℤ)) : s.Finite → Simultaneous H α t (read t) s

/-- Data at one monadic slot. Invalid phase indices can be filled with
copies of the zeroth phase. -/
structure Frame (H : Cover) (l : Lot) where
  phase : J → Phase H
  lt {i j : J} : i < j → j < h l → (phase i).α < (phase j).α
  span {j : J} : j < h l → (phase j).α < (phase 0).α + 1

def displacement (l : Lot) (α : J → ℝ) (v : V) : ℂ :=
  ∑ i ∈ Finset.range (h l).toNat,
    let a := α (BitVec.ofNat 3 i)
    ((v.a i).toNat - 8 : ℝ) • ray a + ((v.b i).toNat - 8 : ℝ) • ray (a+1)

namespace Frame
variable {H : Cover} {l : Lot} (f : Frame H l)

def angle (d : D) : ℝ := (f.phase d.j).α + d.k.toNat
def nextAngle (d : D) : ℝ :=
  (f.phase (d.next l).j).α + d.k.toNat + if d.j + 1 < h l then 0 else 1
def bin (b : Bin) : Set ℝ :=
  if b.gap then Ioo (f.angle b.dir + 3/2) (f.nextAngle b.dir + 3/2)
  else {f.angle b.dir + 3/2}

def sample (x : ℂ) (d : D) (t : Bool) : Palette := (f.phase d.j).read t x d.k.toNat

def displ (v : V) : ℂ := displacement l (fun j => (f.phase j).α) v

def InBin (b : Bin) (p : ℝ → Prop) : Prop := ∃ θ ∈ f.bin b, p θ
def InInner (a : Bin) (p : ℝ → Prop) : Prop :=
  ∃ b : Bin, b.ok l ∧ a.inner b ∧ f.InBin b p
def InFuzzy (d : D) (t : Bool) (p : ℝ → Prop) : Prop :=
  ∃ b : Bin, b.ok l ∧ d.fuzzy t b ∧ f.InBin b p

end Frame

/-- Actual geometric data giving a Fan model. -/
structure Model (H : Cover) (s : Stage) where
  valid : validLot s.lot
  base : ℂ
  bound (x : ℂ) : (H.M x).card ≤ (cap s.lot).toNat
  small : no3 s.lot = true → ∀ x p, H.Blocker x p → p.card = 2
  frame : s.Slot → Frame H s.lot
  agree (i i' : s.Slot) (j : J) : j < h s.lot → fixedPhase s.lot j →
    (frame i).phase j = (frame i').phase j

variable {H : Cover} {s : Stage}

def PairHas (p : Palette) (r : Color → Color → Prop) : Prop :=
  ∃ a b, a ≠ b ∧ p = {a,b} ∧ r a b

namespace Model

variable (m : Model H s)

def point (i : s.Slot) (v : V) : ℂ := m.base + (m.frame i).displ v
def rail (i : s.Slot) (v : V) (d : D) (t : Bool) : Palette → Prop :=
  Cluster H (m.point i v) ((m.frame i).angle d) t

def view : View s where
  M i v c := color c ∈ H.M (m.point i v)
  m i v k := k.toNat ≤ (H.M (m.point i v)).card
  hard i v := H.Hard (m.point i v)
  thru i v c := H.Through (m.point i v) (color c)
  solid i v c := H.Solid (m.point i v) (color c)
  tame i v c := H.Tame (m.point i v) (color c)
  contact i v c := ∃ y, H.Contact (m.point i v) y (color c)
  E i v p := PairHas (palette p) (H.Edge (m.point i v))
  R i v p := PairHas (palette p) (H.R (m.point i v))
  O i v p := PairHas (palette p) (H.O (m.point i v))
  G i v p := H.Letter (m.point i v) (palette p)
  A i v d t c := color c ∈ (m.frame i).sample (m.point i v) d t
  B i v d t p := m.rail i v d t (palette p)
  railY i v d t c := ∃ p, m.rail i v d t p ∧ color c ∈ p
  railH i v d t c := ∀ p, m.rail i v d t p → color c ∈ p
  railE i v d t p := (palette p).card = 2 ∧ ∃ q, m.rail i v d t q ∧ palette p ⊆ q
  Y i v b c := (m.frame i).InBin b (H.Tangent (m.point i v) (color c))
  H i v b c := (m.frame i).InBin b (H.ThroughTangent (m.point i v) (color c))
  innerY i v b c := (m.frame i).InInner b (H.Tangent (m.point i v) (color c))
  innerH i v b c := (m.frame i).InInner b (H.ThroughTangent (m.point i v) (color c))
  fuzzyY i v d t c := (m.frame i).InFuzzy d t (H.Tangent (m.point i v) (color c))
  fuzzyH i v d t c := (m.frame i).InFuzzy d t (H.ThroughTangent (m.point i v) (color c))

end Model

end OAI.Geometry.PlaneColoring.Fan
