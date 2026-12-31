module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIOptics

/-!
# From probe to peel: tackle for the edits

Late preparation for peel in the reference construction (ADS seed,
probe and tube). A probe field (`Scout`) can be edited by changes
targeting successively smaller neighborhoods of an optical transition.

This file specifies:

* `Warm`: what we need of a boosted precursor, lifted as a CEFE field.
* `Stock`: the K comparison (on an early sector).
* `Purlin`: what we need of a lifted exterior just for the edits.
* `Laden`: conditions on that lift before even using the ring structure.
* `Sortie`: outputs at the end of the edits.

Given these inputs, the edits produce `f` (on the entire slab;
will serve as the comparison through the hard-wave stage) and `w`
(on a shorter time interval; agrees near a splice with the actual
exterior field). `f` is very close to the probe and ready for the
preparation of peeling waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix Ultra CEFE
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

def Deck.fore (D : Deck) (b : Pattern) : Set (V 4) :=
  D.sector (1.8 * b.U)

def Deck.sch (D : Deck) : V 4 → Raw :=
  D.rectRaw Align.schwEnd

variable [Request] [Design]

section Real

variable [Moment]

/-- δ in the last two gate tilts (not the deck δ). -/
def nib : ℝ := 0.00001 * nick

/-- Only up to a time near peel. -/
def Deck.short (D : Deck) : Set (V 4) :=
  {x ∈ slab | x 0 ≤ D.star - nick / 2}

def Deck.zone (D : Deck) : Set (V 4) :=
  {x ∈ D.short | D.phase x ∈ Icc (-4 * nib) (nib / 2)}

def Deck.splice (D : Deck) : Set (V 4) :=
  {x ∈ D.short | D.phase x ∈ Icc (-2.7 * nib) (-2.4 * nib)}

end Real

variable [Scene]
variable {P : Type} [TopologicalSpace P]

/-! ## Inputs for the edits -/

/-- Boosted lift. -/
structure Warm (D : Deck) (b : Pattern) (boost : Hy Chamber.Field) : Prop where
  trueAt : Ev (∀ᶠ x in 𝓝ˢ (D.fore b), TrueAt 0 (D.rectRaw boost) x)
  metric : Ev (∀ᶠ x in 𝓝ˢ (D.fore b),
    (D.rectRaw boost x).metric = D.fromEnd boost x)
  minus : Ev (∀ x ∈ slab, D.phase x < 0 → D.rectRaw boost =ᶠ[𝓝 x] D.sch)
  tilt (x : Hy (V 4)) : Ev (x ∈ D.fore b) →
    TiltAt loss (h ^ (0.12 : ℝ)) (fun _ => nick⁻¹) (D.rectRaw boost - b.W) x

/-- K, lifted off the exterior. -/
structure Stock (D : Deck) (b : Pattern) (k : Hy Chamber.KCore)
    (K : Hy (V 4 → Raw)) : Prop where
  trueAt : Ev (∀ᶠ x in 𝓝ˢ (D.fore b), TrueAt 0 K x)
  native : Ev (∀ x ∈ D.fore b, x 0 ≤ 0.05 →
    ∀ᶠ y in 𝓝 x, (K y).metric = D.fromNative k.g y)
  schwarzschild : ∀ᶠ x in 𝓝ˢ (D.fore b),
    TrueAt 0 D.sch x ∧ (D.sch x).metric = D.vaidya 1 x
  close (x : Hy (V 4)) : Ev (x ∈ D.fore b) → AllJetAt loss h (K - D.sch) x

/-- A controlled zone for applying the actual edit. -/
structure Purlin (D : Deck) (K A : Hy (V 4 → Raw)) : Prop where
  trueAt : Ev (∀ᶠ x in 𝓝ˢ D.zone, TrueAt (m ^ 2) A x)
  tilt (x : Hy (V 4)) : Ev (x ∈ D.zone) →
    TiltAt loss (h ^ (1.999 : ℝ)) (fun _ => nick⁻¹) (A - K) x

/-! ## After editing -/

/-- Outputs needed after edits, given probe `q`. (-) sector: `f` agrees
earlier on the slab with K; for the actual evolution up to peel launch
we can splice to A just at the start of this sector. (+) sector: `w`
solves up to peel launch. -/
structure Sortie (D : Deck) (b : Pattern) (k : Hy Chamber.KCore)
    (boost : Hy Chamber.Field) (K A : Hy (V 4 → Raw))
    (q f w : Hy (P → V 4 → Raw)) : Prop where
  raft : Raft D b k boost f
  minus : Ev (∀ᶠ x in 𝓝ˢ ({x ∈ slab | D.phase x ≤ -2 * nib}), ∀ p, f p x = K x)
  plus : Ev (∀ᶠ x in 𝓝ˢ ({x ∈ D.short | -2.7 * nib ≤ D.phase x}), ∀ p,
    TrueAt (m ^ 2) (w p) x)
  agrees : Ev (∀ᶠ x in 𝓝ˢ D.splice, ∀ p, w p x = A x)
  runs : Ev (Runs w D.short)
  tilt_f (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ slab) →
    TiltAt loss (h ^ (0.06 : ℝ)) (fun _ => nick⁻¹) (f p - q p) x
  tilt_w (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ D.short) →
    TiltAt loss (h ^ (1.998 : ℝ)) (fun _ => nick⁻¹) (w p - f p) x

/-! ## Lifting on the entire early sector

We don't need hard/soft profile information to construct
a lift here. We take as input the C⁰ smallness near the ring.
Quantitative control there will come from the profiles later. -/

/-- Canonical framing through peel (for metric g in native coordinates). -/
structure Deck.Rigged (D : Deck) (g : Chamber.Field)
    (u : V 4 → Raw) (x : V 4) : Prop where
  metric : (u x).metric = D.fromNative g x
  omega : (u x).I.Ω = 1
  cof : (u x).cof = sliceCoframe (D.fromNative g x)
  conn (i) : (u x).A i = TAlg.ofMat
    (Cartan.canon (D.fromNative g) (fun y => sliceCoframe (D.fromNative g y)) x i)

/-- Mild C⁰ comparison. -/
def Mild (D : Deck) (k : Hy Chamber.KCore) (actual : Hy Chamber.Field) : Prop :=
  ∀ x : Hy (V 4), Ev (Chamber.Here D.δ x) → ‖x‖ ≲ 1 →
    ‖actual x - k.g x‖ ≺ 1

/-- Lifted exterior on the early sector, and related facts about K.
`station` is the compact end model (as in `Chamber.StationGood`). -/
structure Laden (D : Deck) (b : Pattern) (k : Hy Chamber.KCore)
    (actual station : Hy Chamber.Field) (K A : Hy (V 4 → Raw)) : Prop
    extends Stock D b k K where
  fine : Ev (∀ᶠ x in 𝓝ˢ (D.fore b),
    FineAt A x ∧ (A x).I.Ω = D.defining x)
  physical (x : Hy (V 4)) : Ev (x ∈ D.fore b ∧ 0 < D.omg x) →
    1 ≲[poly] D.omg x →
      Ev (∀ᶠ y in 𝓝 x, TrueAt (m ^ 2) A y ∧ (A y).metric = D.fromNative actual y)
  defect (x : Hy (V 4)) : Ev (x ∈ D.fore b) → ∀ n : ℕ,
    AllJetAt loss (h ^ n) (fun y => unsplitAt A y 0) x ∧
    (A x).I.dot (A x).I ≲[loss] h ^ n
  rigged : Ev (∀ x ∈ D.fore b, x 0 ≤ 0.05 → ∀ᶠ y in 𝓝 x,
    D.Rigged actual A y ∧ D.Rigged k.g K y)
  studio : Ev (∀ x ∈ D.fore b, D.omg x = 0 → ∀ᶠ y in 𝓝 x,
    TrueAt 0 A y ∧ (A y).metric = D.fromEnd station y)
  away (x : Hy (V 4)) : Ev (x ∈ D.fore b) →
    1 ≲ |D.mark x| + |x 3| →
    AllJetAt loss (h ^ 2) (A - K) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
