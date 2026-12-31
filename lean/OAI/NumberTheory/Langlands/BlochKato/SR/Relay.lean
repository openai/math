module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.MintBudget
public import OAI.NumberTheory.Langlands.BlochKato.SR.Fleet
public import OAI.NumberTheory.Langlands.BlochKato.SR.Band.Band

/-!
# Recovery and localized meters: relay interface

A relay focuses on recovering a deck through mints. For each place
on a slot of the layer, a beam lets us inspect local quantities
via a meter. This interface isolates the construction of beams
and recovery of grade data from the algebra and analysis of tickets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter _root_.MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι} {D : Deck} {L : Layer R D}

/-- Data for deck recovery. -/
structure Relay (R : Spectrum ι) (D : Deck) where
  I : Type
  U : Filter I
  [neBot : U.NeBot]
  Ω : I → Type
  [meas : ∀ i, MeasurableSpace (Ω i)]
  μ : ∀ i, Measure (Ω i)
  lab : ∀ i, Ω i → R.Time
  B : ∀ i, Mint R.M (μ i) (lab i)
  law i : (B i).Law
  Here : (∀ i, (B i).X) → D.X → Prop
  sep {u x v y} : Here u x → Here v y →
    Tendsto (fun i => dist (u i) (v i)) U (𝓝 (dist x y))
  rep : D.X → ∀ i, (B i).X
  here x : Here (rep x) x

attribute [instance] Relay.neBot Relay.meas

namespace Relay

open Analysis.Langlands

variable (A : Relay R D)

abbrev Lift := ∀ i, (A.B i).X

/-- Lift of a station. -/
def up (j : Station D) (i) : (A.B i).Booth where
  a := j.a
  b := j.b
  ha := j.ha
  hb := j.hb
  x := A.rep j.x i

/-- Recovery of grade data we will need. -/
structure Walk (w : D.X → R.M.Space) where
  shift : Age R.G →ₗ[ℝ] (A.I → ℝ)
  intercept : Lower A.U (fun i => (A.B i).χ) 0
  lift : D.X → A.Lift
  here x : A.Here (lift x) x
  mem {x} : x ∈ D.d.dom → ∀ᶠ i in A.U, lift x i ∈ (A.B i).d.dom
  fare (f) {x} : x ∈ D.d.dom →
    Tendsto (fun i => (A.B i).fare f (lift x i) - shift f i) A.U (𝓝 (R.fare w f x))
  mid (x y) : A.Here (fun i => interp (lift x i) (lift y i) (1/2)) (interp x y (1/2))
  gap {x y} : x ∈ D.d.dom → y ∈ D.d.dom →
    Lower A.U (fun i => ((A.B i).d.h (lift x i) + (A.B i).d.h (lift y i))/2 -
      (A.B i).d.h (interp (lift x i) (lift y i) (1/2)))
      ((D.d.h x + D.d.h y)/2 - D.d.h (interp x y (1/2)))
  p j : A.Here (fun i => (A.up j i).p) j.p
  q j : A.Here (fun i => (A.up j i).q) j.q
  z j : A.Here (fun i => (A.up j i).z) j.z
  S j : Tendsto (fun i => (A.up j i).S) A.U (𝓝 j.S)
  vgap j : Tendsto (fun i => (A.up j i).vgap) A.U (𝓝 j.vgap)
  fare_z (f) (j) :
    Tendsto (fun i => (A.B i).fare f (A.up j i).z - shift f i) A.U (𝓝 (R.fare w f j.z))

/-- Sampling over the relay. -/
abbrev Sample := (i : A.I) × A.Ω i

def label (r : A.Sample) := A.lab r.1 r.2
def age (f : Age R.G) (r : A.Sample) := f (A.label r)

def spotRep (u : A.Lift) (r : A.Sample) := u r.1

abbrev Edit := ∀ r : A.Sample, (A.B r.1).P r.2

def stage (m : A.Edit) (i : A.I) : (A.B i).Edit := fun ω => m ⟨i,ω⟩

def Earn (g : Age R.G) (m : A.Edit) (r : A.I → ℝ) : Prop :=
  ∀ᶠ i in A.U, (A.B i).Earn g (A.stage m i) (r i)

/-- Collection at a profile. -/
def collect (g : Age R.G) (X : A.Sample → ℝ) (i) :=
  (A.B i).pay g (fun ω => X ⟨i,ω⟩)

variable {s : Slot L}

/-- Beam to read local observables. -/
structure Beam (p : s.Place) where
  l : Filter A.Sample
  along : Tendsto (fun r => r.1) l A.U
  active : ∀ᶠ r in l, 0 < A.age s.f r
  m : BillMeter l
  normal : m.Normal
  loc {t : R.Time → ℝ} : Continuous t → m.Pin (fun r => t (A.label r)) (t p.z)

variable {A} {p : s.Place}

def Beam.band (b : A.Beam p) : Band b.l D where
  X r := (A.B r.1).X
  P r := (A.B r.1).P r.2
  law r := (A.law r.1).pool r.2
  Here w x := ∃ u, A.Here u x ∧ A.spotRep u = w
  all x := ⟨_, _, A.here x, rfl⟩
  sep := by
    rintro _ _ _ _ ⟨u,hx,rfl⟩ ⟨v,hy,rfl⟩
    exact (A.sep hx hy).comp b.along

theorem Beam.here (b : A.Beam p) {u x} (hx : A.Here u x) :
    b.band.Here (A.spotRep u) x := ⟨_, hx, rfl⟩

theorem Beam.pos (b : A.Beam p) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r in b.l, 0 < A.age (c • s.f) r :=
  b.active.mono fun _ h => mul_pos hc h

/-- Local recovery of thermal data through one beam. -/
structure Beam.Warm (b : A.Beam p) (g : Age R.G) (n : A.Edit) (N : R.Time → ℝ)
    (test : R.Time → D.X → D.X → ℝ → Prop) : Prop where
  size : b.m.Read (b.band.size (A.age g) n) (N p.z)
  gain {x y a} : test p.z x y a →
    ∃ d ≥ a, b.m.Read
      (b.band.gain (A.age g) n (A.spotRep (A.rep x)) (A.spotRep (A.rep y))) d

variable (A)

/-- Squared normalized solar distance at representatives. -/
def sunSq (g : Age R.G) (x y : D.X) (r : A.Sample) :=
  ((A.B r.1).P r.2).δ (A.age g r) (A.rep x r.1) (A.rep y r.1) ^ 2

/-- Network of beams supporting tickets. -/
structure Light (L : Layer R D) where
  full {f} : R.Tile f → Nonempty (L.Pane f)
  b {s : Slot L} : ∀ p : s.Place, A.Beam p
  detect (s : Slot L) {c : ℝ} (hc : 0 < c) {X} :
    (∀ p : s.Place, ∃ x, (b p).m.Read X x ∧ 0 ≤ x) →
      Lower A.U (A.collect (c • s.f) X) 0
  iso {s : Slot L} {c : ℝ} (hc : 0 < c) {x y} :
    s.pane.Preserves (c • s.f) x y →
      ∀ p : s.Place, (b p).m.Read (A.sunSq (c • s.f) x y) (dist x y ^ 2)
  warm {s : Slot L} {c : ℝ} (hc : 0 < c) {N reserve test} :
    Continuous N → s.pane.Hot (c • s.f) N reserve test →
    ∃ (n : A.Edit) (a : A.I → ℝ),
      A.Earn (c • s.f) n
        (fun i => a i - (A.B i).deduction (c • s.f) (A.stage n i)) ∧
      Lower A.U a reserve ∧
      ∀ p : s.Place, (b p).Warm (c • s.f) n N test

end Relay
end OAI.NumberTheory.Langlands.BlochKato.SR
