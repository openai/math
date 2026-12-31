module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Criteria
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stripe

/-!
Literal band test variant of FIN for reading `band`, under the same
board quantifiers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter Function
open scoped NNReal DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench

variable (Q : Bench A p I)

def rootRay (e : Edge Q.J) {i j : Holes} (h : j ≤ i) :
    Beam (Q.vx e.x) i (Q.y e) j :=
  (Q.enter e j).comp (((Q.xx e).up h).comp (Q.leftX e i))

def leafRay (e : Edge Q.J) (i j) : Beam (Q.vx e.y) i (Q.y e) j :=
  (Q.travel e i j).comp (Q.rightX e i)

abbrev Reach := {d : Holes // d ≤ Q.cold}

def pole (t : ℝ≥0) : Q.Reach := ⟨Q.hot t,Q.hot_le_cold⟩

def dawn : Q.Reach := ⟨Q.day,Q.day_le_cold⟩

lemma pole_le {t} : Q.pole t ≤ Q.dawn := Q.hot_le_day

lemma reach {t t' : ℝ≥0} (le : t ≤ t') : Q.pole t' ≤ Q.pole t :=
  Q.hot_anti le

variable (n : ℕ)

abbrev stripe (i : Q.Reach) (N : Node K A.E.R) : Stripe A.E.R :=
  ⟨_, _, (N.up i.property).slot.f n⟩


abbrev Vstripe (i : Q.Reach) (x) := Q.stripe n i (Q.vx x)

abbrev Estripe (j : Q.Reach) (e) := Q.stripe n j (Q.y e)

abbrev Bands (i : Q.Reach) := ∀ x, (Q.Vstripe n i x).Band

/-- Send representatives to classes. -/
def address (i : Q.Reach) : Q.Bands n i →ₗ[A.E.R] Q.Warm n :=
  LinearMap.pi fun x =>
    (Q.Vstripe n i x).send.comp (LinearMap.proj x)

def stretch {i j : Q.Reach} (h : j ≤ i) (N : Node K A.E.R) :
    (Q.stripe n i N).Band →ₗ[A.E.R] (Q.stripe n j N).Band :=
  Stripe.pass _ _ ((N.up (show j.val ≤ i.val from h)).slot.f n)

def longer {i j : Q.Reach} (h : j ≤ i) : Q.Bands n i →ₗ[A.E.R] Q.Bands n j :=
  LinearMap.pi fun x =>
    (Q.stretch n h (Q.vx x)).comp (LinearMap.proj x)

def rootBand {i j : Q.Reach} (h : j ≤ i) (e) :
    (Q.Vstripe n i (Edge.x e)).Band →ₗ[A.E.R] (Q.Estripe n j e).Band :=
  Stripe.pass _ _ ((Q.rootRay e (show j.val ≤ i.val from h)).slot.f n)

def leafBand (i j : Q.Reach) (e) :
    (Q.Vstripe n i (Edge.y e)).Band →ₗ[A.E.R] (Q.Estripe n j e).Band :=
  Stripe.pass _ _ ((Q.leafRay e i.val j.val).slot.f n)


/-- Incidence (leaf minus root). -/
def gap {i j : Q.Reach} (h : j ≤ i) (e) :
    Q.Bands n i →ₗ[A.E.R] (Q.Estripe n j e).Band :=
  (Q.leafBand n i j e).comp (LinearMap.proj e.y : Q.Bands n i →ₗ[A.E.R] _) -
    (Q.rootBand n h e).comp (LinearMap.proj e.x : Q.Bands n i →ₗ[A.E.R] _)

/-- Leg condition on witnesses. This uses east/west images,
i.e. either endpoint's small-cutoff sections transported to the
common Y space. Note asymmetric bounds: wider on the root side. -/
def Suffix {i j : Q.Reach} (h : j ≤ i) (z : Q.Bands n i) : Prop :=
  ∀ e, ∃ a b, Q.gap n h e z = (Q.Estripe n j e).ink
    ((Q.east e j.val).Γ.f n a + (Q.west e i.val j.val).Γ.f n b)

/-- Certificates for the two incidence passes. -/
structure Rays {i j : Q.Reach} (h : j ≤ i) : Prop where
  root (e) : (Q.Vstripe n i (Edge.x e)).Maps (Q.Estripe n j e)
    ((Q.rootRay e (le_refl Q.cold)).slot.f n)
    ((Q.rootRay e (show j.val ≤ i.val from h)).slot.f n)
  leaf (e) : (Q.Vstripe n i (Edge.y e)).Maps (Q.Estripe n j e)
    ((Q.leafRay e Q.cold Q.cold).slot.f n)
    ((Q.leafRay e i.val j.val).slot.f n)


lemma stretch_maps {i j : Q.Reach} (h : j ≤ i) (N : Node K A.E.R) :
    (Q.stripe n i N).Maps (Q.stripe n j N) (DC.id _)
      ((N.up (show j.val ≤ i.val from h)).slot.f n) := by
  have d := congrArg (fun b => (Beam.slot b).f n) (N.up_trans i.property (show j.val ≤ i.val from h))
  exact d

/-- Literal-band reading at this level.

At vertices and edges the cold H¹ space is presented as a quotient
of bands by sections. The mill output is the witness-test submodule
in the vertex product. And its split piece, the kernel of shave on
that submodule, is exactly those classes with a dawn-band
representative (unique) passing zero-gap. -/
structure Manifest (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') : Prop where
  infinity : arch ∈ Q.S
  vertices (x) : (Q.Vstripe n (Q.pole t) x).Front
  edges (e) : (Q.Estripe n (Q.pole t') e).Front
  rays : Q.Rays n (Q.reach le)
  witness (v) :
    v ∈ Q.band w t t' le n ↔
      ∃ z, Q.address n (Q.pole t) z = v ∧ Q.Suffix n (Q.reach le) z
  dawn_sound (x) : (Q.Vstripe n Q.dawn x).Sound
  longer (z) :
    Q.address n (Q.pole t) (Q.longer n Q.pole_le z) = Q.address n Q.dawn z
  unique : Injective (Q.address n Q.dawn)

  bare : Function.Exact (Q.address n Q.dawn) (Q.shave n)
  split (v) :
    v ∈ Q.band w t t' le n ∧ Q.shave n v = 0 ↔
      ∃ z, Q.address n Q.dawn z = v ∧
        ∀ e, Q.gap n (Q.reach le) e (Q.longer n Q.pole_le z) = 0

end Bench

namespace Criteria

variable (A p)

def Manifest (tier : ENV.Staff (A.spools.warp p) I) (S : Finset VPlace) (J : Finset ℕ) : Prop :=
  ∀ᶠ b in boards, ∀ᶠ D in atTop, ∀ w ∈ S, w ≠ arch →
    ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t', ∀ n,
      Bench.Manifest ⟨⟨J,S,b,D⟩, tier⟩ n w t t' le

end Criteria

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
