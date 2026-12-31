module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Blowup
public import OAI.NumberTheory.Langlands.BlochKato.Section.Extension
public import OAI.NumberTheory.Langlands.BlochKato.Section.Aut

/-!
# Corner and scalar input to the transverse calculus

See Paper 9 `sw:S1`, `sw:X2`. `F` is a family lattice
with the surface divisor system `B.D`. In addition to the axioms of `sw:S4`–`sw:S6`,
we use:

* scalar section estimates;
* an extension at one prime at a time, with full phase subdivisions accessible;
* splitting relations on shifts in such an extension.

These inputs are collected as `Corners F`. No compatibility is needed between
different extensions. For covariance under selected automorphisms of `F`, these
have to lift to automorphisms of the extensions.

The axioms are also stated on integral families. See `CornerLift`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Section Filter _root_.MeasureTheory
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (B : Surface G)

open scoped ENNReal in
/-- Scalar section input.

On the free model, after a scalar cut by a relative effective divisor, section
length is bounded below by residual area minus energy. For compact cuts this bound
is asymptotically exact (we only require the diagonal case). -/
structure ScalarExact {A : Type} [CompleteLattice A]
    (scalar : B.D → A) (ell : Width → Gap A) : Prop where
  lower (w) {f} (hf : 0 ≤ f) :
    ENNReal.ofReal (vol (w - Surface.moment f) - B.score.Q f)
      ≤ ell w (scalar (B.rel f)) ⊥
  sharp {f : Age G} (hf : 0 ≤ f) (hc : f.Compact) :
    Tendsto (fun t : ℝ => vol ((fun _ => t) - Surface.moment f)
      - (ell (fun _ => t) (scalar (B.rel f)) ⊥).toReal) atTop (𝓝 (B.score.Q f))

variable (p : Nat.Primes)

/-- Contact hypothesis used for null-profile rectangle splitting, on compact patches.
The target profile need only beat the strict triangle test on an open neighborhood
with margin. -/
def StrictPatch (f : Age G) (s t : Set (Phase G p)) (a b : ℝ) : Prop :=
  IsCompact s ∧ IsCompact t ∧
    ∃ (n : ℤ) (U : Set (TimeGroup G)) (ε : ℝ), IsOpen U ∧ 0 < ε ∧
      Set.MapsTo (phaseLeg (B.phi p) n) (s ×ˢ t) U ∧
      ∀ z ∈ U, a + b / Age.u z + ε ≤ f z

variable {p} in
/-- Corner divisor on a phase patch at constant depth. -/
def Surface.patch {s : Set (Phase G p)} (hs : MeasurableSet s) :
    LHom ℝ (B.corner p).Axis :=
  ((B.corner p).prime p).comp (Mask.patch (s := s) (by rwa [B.corner_m]))

/-- A shift split: image under one shift lies in the sum of the images under
two others. -/
def ShiftSplit {P A : Type} [SemilatticeSup A]
    (cut : P → A → A) (d a b : P) : Prop :=
  ∀ x, cut d x ≤ cut a x ⊔ cut b x

local notation "C" => (B.corner p)

/-- Splitting rules required at a corner. -/
structure SplitRules {A : Type} [SemilatticeSup A]
    (cut : (C).D.pr → A → A) : Prop where
  axis (i) {d a b} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0)
      (high : (C).mass a + (C).mass b < (C).mass d) :
    ShiftSplit cut ((C).ax i d) ((C).ax i a) ((C).ax i b)
  rectangle (f : (C).score.null) (hf : 0 ≤ f)
      {s t : Set (Phase G p)} (hs : MeasurableSet s) (ht : MeasurableSet t)
      {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : StrictPatch B p f s t a b)
      {d e} (hd : 0 ≤ d) (he : 0 ≤ e)
      (hd' : (C).mass (B.patch hs a) < (C).mass d)
      (he' : (C).mass (B.patch ht b) < (C).mass e) :
    ShiftSplit cut ((C).ax false d + (C).ax true e + (C).relP f)
      ((C).ax false (B.patch hs a)) ((C).ax true (B.patch ht b))

variable {B}

/-- Extension at one prime. -/
structure Corner (F : Fam B.D) (p : Nat.Primes) where
  world : Fam (B.corner p).D
  valid : world.Valid
  inc : Extension (B.pushP p) F world
  split : SplitRules B p (fun d => world.cut d)

/-- Inputs for all primes. -/
structure Corners (F : Fam B.D) where
  scalar : ScalarExact B F.scalar F.ell
  atPrime : (p : B.good) → Corner F p.val

variable {F : Fam B.D} {p}

/-- Covariance hypotheses. -/
def Corner.Over (c : Corner F p) (σ : F.Aut) (τ : c.world.Aut) : Prop :=
  ∀ x, c.inc.hom (σ x) = τ (c.inc.hom x)

def Corners.Lifts (c : Corners F) (σ : F.Aut) : Prop :=
  ∀ p, ∃ τ, (c.atPrime p).Over σ τ

end OAI.NumberTheory.Langlands.BlochKato
