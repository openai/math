module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Ledger
public import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler

/-! # Issuing bills from moving compact fields

A source is viewed as a density in moving coordinates. Distinguished
points for the different temporal claims are the outward shell and
the moving cavity shutter. Diagnostics in fixed buffers are only
charged spatial fees. The **negative** price representation integrates
by parts in reference labels; if the reservoir moves with the reference,
the physical flux cost is used even for the Hist derivative.

A taper crops in parent time. Its support need not be compactly
inside the object's clock; we always charge it on all of hours.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol

variable [Scale] [p : Params]

open MovingDomain TwoRegionControl Slot
open HarmonicTransfer.Return (fee)
open scoped Matrix Matrix.Norms.Elementwise

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "V" => ST → AsymptoticVector3
local notation "M" => ST → AsymptoticMatrix3

/-! ## Geometry and exposure test -/

/-- The space-time sheet testing **only temporal widths** of a clock. -/
def screen (c : Clock) (S : Set ST) : Sheet ST :=
  ⟨S, fun q => {v | v.2 = 0 ∧ v.1 ∈ c.width q.1}⟩

/-- Source with support confined at each time. -/
structure Source (S K : Set ST) (m : V) : Prop where
  reg : RegularOn m S
  inside : Inside S K m

/-- The moving geometry and time widths for aperture estimates. -/
structure Spot (c : Clock) (S K : Set ST) (Y : V) (G : ℝ) : Prop where
  travel : Travel S Y
  inlage : Inlage c.dom S K

  clock : c.OK
  dom : c.dom ⊆ hours
  same {t s x} : (t, x) ∈ S → c.same t s → (s, x) ∈ S
  geo : Return.fee 270 ≤ G
  width : ∀ t ∈ c.dom, c.span t * G ^ 2 ≤ 1
  labels : ∀ q ∈ S, ‖q.2‖ ≤ G
  speed : LineExtensionBound (screen c S) (MovingDomain.dot Y) G

/-- Slot-wide taper. -/
structure Shutter (d : Dial) (U : Set 𝓡) (χ : 𝓡 → 𝓡) (A : ℝ) : Prop where
  hist : PathExtensionBound d.clock χ A
  active : ∀ t ∈ hours, χ t ≠ 0 → t ∈ U
  mute : Mute χ startup

/-- Label divergence of the reservoir. -/
def drain (r : M) : V :=
  fun q i => cdiv univ (fun x => r (q.1, x) i) q.2

/-- Physical flux matrix. -/
def flux (Y : V) (r : M) : M :=
  fun q => r q * (frame Y q)ᵀ

/-- Negative representing pair (n, r). For a negative representation
through one time derivative use `Reserve`. -/
structure Reservoir (c : Clock) (S K : Set ST) (Y m n : V)
    (r : M) (B : ℝ) : Prop where
  reg : RegularOn r S
  inside : Inside S K r
  eqn : EqOn m (n + drain r) S
  low : LineExtensionBound (screen c S) n B
  flux : LineExtensionBound (screen c S) (Repinning.flux Y r) B

structure Reserve (c : Clock) (S K : Set ST) (Y m n : V)
    (r : M) (B : ℝ) : Prop extends Reservoir c S K Y m n r B where
  dot_low : LineExtensionBound (screen c S) (MovingDomain.dot n) B
  dot_flux : LineExtensionBound (screen c S) (MovingDomain.dot (Repinning.flux Y r)) B

/-- Leray projection or Biot–Savart. -/
inductive Lens
  | leray
  | bs

def Lens.map (L : Lens) (f : AsymptoticVector3 → AsymptoticVector3) :
    AsymptoticVector3 → AsymptoticVector3 :=
  match L with
  | .leray => NearlyInternal.cLeray f
  | .bs => NearlyInternal.cBs f

/-- Source field from pushed density. -/
def beam (L : Lens) (S : Set ST) (Y m : V) : Wind :=
  fun t => L.map (freeze (denPush2 S Y m) t)

/-- Cavity signal, from projected pushforward. -/
def knock (S : Set ST) (Y m : V) : Line :=
  fun t => receive t (beam .leray S Y m t)

/-- Emission with taper. -/
def expose (L : Lens) (S : Set ST) (Y m : V) (χ : 𝓡 → 𝓡) : Wind :=
  fun t => χ t • beam L S Y m t

/-! ## Aperture estimates -/

def Hollow (S : Set ST) (Y : V) (I : Set 𝓡) : Prop :=
  ∀ q ∈ S, q.1 ∈ I → ‖rStar‖ ≤ ‖Y q - center q.1‖

structure Brisk (c : Clock) (S : Set ST) (Y : V) (G : ℝ) : Prop where
  accel : LineExtensionBound (screen c S) (MovingDomain.dot (MovingDomain.dot Y)) G
  strain : LineExtensionBound (screen c S) (strainY Y) G
  strain_dot : LineExtensionBound (screen c S) (MovingDomain.dot (strainY Y)) G

section
variable (c : Clock) (S K : Set ST) (Y : V) (G : ℝ)

abbrev tariff (G : ℝ) := G ^ 100

structure CavityRates (I : Set 𝓡) : Prop where
  weak {m n r B} : Source S K m → Reservoir c S K Y m n r B →
    LineExtensionBound (c.restrict I) (knock S Y m) (tariff G * B)
  history {m n r B} : Source S K m → Reserve c S K Y m n r B →
    PathExtensionBound (c.restrict I) (knock S Y m) (tariff G * B)
  /-- No price on dot m! The commutator couples fluxes by the
  physical strain. -/
  comm {m n r B} : Source S K m → Reserve c S K Y m n r B →
    Brisk (c.restrict I) (S ∩ Prod.fst ⁻¹' I) Y G →
    PathExtensionBound (c.restrict I)
      (deriv (knock S Y m) - knock S Y (MovingDomain.dot m)) (tariff G * B)

variable [Return.Baseline]

/-- Exposure witness. -/
structure Exposed (d : Dial) (b : Wind) (P : ℝ) : Prop where
  visible : Visible b
  cash : Cash d (emit b) P

structure ExposureRates (d : Dial) (L : Lens) (χ : 𝓡 → 𝓡) (A : ℝ) : Prop where
  reserve {m n r B} : Source S K m → Reserve c S K Y m n r B →
    Exposed d (expose L S Y m χ) (tariff G * A * B)
  direct {m B} : Source S K m →
    LineExtensionBound (screen c S) m B → LineExtensionBound (screen c S) (MovingDomain.dot m) B →
    Exposed d (expose L S Y m χ) (tariff G * A * B)

end

/-- Vertical slices with a temporal cap. -/
structure Batch (S : Set ST) (r : ℝ) (f : ST → AsymptoticVector3) (P : ℝ) : Prop where
  stable {t s x} : (t, x) ∈ S → ‖s - t‖ ≤ r → (s, x) ∈ S
  jet {t x} : (t, x) ∈ S → JetBound (Metric.closedBall 0 r) (fun s => f (s, x)) t P

abbrev Batched S := Batch S (Return.fee 300)⁻¹

/-- Issuance from compacta:
* `cavity`: Leray reading in a vacant cavity, plus commutator.
* `rates`: after a shutter, pay the whole measurement through an
  arbitrary dial, also with negative norm.
* `crop`: a variant easier to invoke for shorter launches.
* `peered`: pointwise analytic plot test for exposure.
-/
class Exposures [Return.Baseline] : Prop where
  cavity {c S K Y G} (spot : Spot c S K Y G)
      {I} (sub : I ⊆ c.dom) (ok : (c.restrict I).OK) (sep : Hollow S Y I) :
    CavityRates c S K Y G I
  rates {d : Dial} (hd : d.OK) {U S K Y G}
      (spot : Spot (d.clock.restrict U) S K Y G)
      (safe : ∀ q ∈ S, Safe q.1 (Y q))
      (L : Lens) {χ A} (pay : Shutter d U χ A) :
    ExposureRates (d.clock.restrict U) S K Y G d L χ A
  crop {d : Dial} (hd : d.OK)
      {U S K Y} (sub : U ⊆ hours) (ok : (d.clock.restrict U).OK)
      (inlage : Inlage U S K) (travel : Travel S Y)
      (labels : ∀ q ∈ S, ‖q.2‖ ≤ Return.fee 300)
      (safe : ∀ q ∈ S, Safe q.1 (Y q))
      (motion : Batched S Y 1)
      {m B} (source : Source S K m) (hb : 0 ≤ B) (price : Batched S m B)
      {χ A} (shutter : Shutter d U χ A) (L : Lens) :
    Exposed d (expose L S Y m χ) (Return.fee 300.5 * A * B)
  peered {U S K} (inlage : Inlage U S K)
      {Y m : 𝓡 → ST → AsymptoticVector3}
      (travel : ∀ z, ‖z‖ < 1 → Travel S (Y z))
      (source : ∀ z, ‖z‖ < 1 → Source S K (m z))
      (safe : ∀ z, ‖z‖ < 1 → ∀ q ∈ S, Safe q.1 (Y z q))
      (ydisc : ∀ q ∈ S, Disc (fun z => Y z q))
      (mdisc : ∀ q ∈ S, Disc (fun z => m z q))
      (shift : ∀ z, ‖z‖ < 1 → ∀ q ∈ S, tBack ≤ q.1 → ‖Y z q - Y 0 q‖ ≤ pad)
      (L : Lens) (χ : 𝓡 → 𝓡) :
    Peered (fun z => expose L S (Y z) (m z) χ)

end PressureFeedback.Repinning

/-! ## Time rays on a screen -/

namespace PressureFeedback.MovingDomain

open Analysis.AsymptoticField Repinning Set
open scoped FastCol

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X]
variable {c : MovingDomain.Clock} {S : Set (𝓡 × AsymptoticVector3)}
  {t w : 𝓡} {x : AsymptoticVector3} {f : 𝓡 × AsymptoticVector3 → X} {A : ℝ}

private theorem time_test (a t w : 𝓡) (x : AsymptoticVector3) :
    (t, x) + a • (w, 0) = (t + a * w, x) := by simp

theorem Loan.of_screen (hc : c.OK) (time : ∀ p ∈ S, p.1 ∈ c.dom)
    (ha : 0 ≤ A) (ni : NearlyInternalOn f S)
    (fare : ∀ t x, (t, x) ∈ S → ∀ w ∈ c.width t,
      Fare (fun a => f (t + a * w, x)) A) :
    MovingDomain.LineExtensionBound (screen c S) f A := by
  refine .mk' ha ni ?_
  rintro ⟨t, x⟩ ⟨w, v⟩ hr
  obtain ⟨rfl, hw⟩ : v = 0 ∧ w ∈ c.width t := by
    rcases hr.dir with h | h
    · exact h
    · exact ⟨congrArg Prod.snd h, (show w = 0 from congrArg Prod.fst h) ▸
        hc.zero (time _ hr.mem)⟩
  simpa only [time_test] using fare t x hr.mem w hw

theorem Loan.screen_fare (h : MovingDomain.LineExtensionBound (screen c S) f A) (hw : w ∈ c.width t)
    (stay : ∀ a ∈ MovingDomain.slit, (t + a * w, x) ∈ S) :
    Fare (fun a => f (t + a * w, x)) A := by
  have ray : MovingDomain.Ray (screen c S) (t, x) (w, 0) :=
    ⟨.inl ⟨rfl, hw⟩, fun a ha => (time_test a ..).symm ▸ stay a ha⟩
  simpa only [time_test] using h.fare ray

end PressureFeedback.MovingDomain

/-! ## Tapered extension

A bounded NI function, multiplied by a scalar NI shutter active only
on its domain, extends by zero on the larger domain. We need no compact
containment: on representatives clip the function before multiplying
so off-domain the product automatically represents zero.

Thus histories on a restriction, through a shutter, become histories
on the full clock at product price. Every width stays entirely inside
or entirely outside the subclock.
-/

namespace PressureFeedback

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol

variable [Scale]
  {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
  {A B : ℝ}

theorem Asymptotic.NIOn.cloak {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {S T : Set X} {f : X → 𝓡} {g : X → Y}
    (hf : NearlyInternalOn f S) (active : ∀ x ∈ S, f x ≠ 0 → x ∈ T)
    (hg : NearlyInternalOn g T) (bound : ∀ x ∈ T, ‖g x‖ ≤ B) :
    NearlyInternalOn (fun x => f x • g x) S := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  let w i x := if ‖v i x‖ < scalePower B i then v i x else 0
  refine ⟨fun i x => u i x • w i x, fun x z hz hx => ?_⟩
  by_cases ht : z ∈ T
  · have e := (hv ht hx).eventually_lt ((bound _ ht).trans_lt
      ((lt_add_one B).trans_le (Real.add_one_le_exp B)))
    exact (hu hz hx).smul ((hv ht hx).congr (e.mono fun _ h => (ite_eq_left h).symm))
  · have p : PolyGrowth (fun i => w i (x i)) := by
      apply (polyGrowth_scalePower B).mono (holds_of_all fun i => ?_)
      dsimp [w]
      split_ifs with h
      · exact h.le.trans (le_abs_self _)
      · exact (norm_zero.trans_le (abs_nonneg _))
    obtain ⟨a, ha⟩ := (poly_iff_represents (X := Y)).mp p
    have e : f z = 0 := by_contra fun h => ht (active z hz h)
    simpa only [e, zero_smul] using (hu hz hx).smul ha

namespace MovingDomain

open Filter Topology

variable {c : MovingDomain.Clock} {U : Set 𝓡} (hc : c.OK) (hu : (c.restrict U).OK)
include hc hu

private theorem stays_off {t s} (ht : t ∈ c.dom) (hn : t ∉ U) (hs : c.same t s) :
    s ∉ U :=
  fun h => hn (hu.mem h (hc.symm ht hs))

variable {g : 𝓡 → Y}

omit [ModelVectorSpace Y Y₀] in
theorem Loan.of_mute (hg : MovingDomain.LineExtensionBound (c.restrict U) g A)
    (ni : NearlyInternalOn g c.dom) (off : ∀ t ∈ c.dom, t ∉ U → g t = 0) :
    MovingDomain.LineExtensionBound c g A := by
  refine LineExtensionBound.of_pages hc hg.nonneg ni fun t ht => ?_
  by_cases h : t ∈ U
  · exact hg.restrict ⟨fun _ hs => hu.mem h hs.2, fun _ => subset_rfl⟩
  · exact ((LineExtensionBound.zero _).mono hg.nonneg).congr fun _ hs =>
      off _ hs.1 (stays_off hc hu ht h hs.2)

theorem Hist.of_mute [FiniteDimensional 𝓡 Y]
    (hg : MovingDomain.PathExtensionBound (c.restrict U) g A) (ni : NearlyInternalOn g c.dom)
    (off : ∀ t ∈ c.dom, t ∉ U → g t = 0) :
    MovingDomain.PathExtensionBound c g A := by
  have h := Loan.of_mute (hg := hg.val) hc hu ni off
  refine ⟨h, Loan.of_mute (hg := hg.dot) hc hu (h.filed.deriv_clock hc).ni fun t ht hn => ?_⟩
  have e : g =ᶠ[𝓝 t] fun _ => 0 :=
    (hc.same_nhds ht).mono fun _ hs =>
      off _ (hc.mem ht hs) (stays_off hc hu ht hn hs)
  rw [e.deriv_eq, deriv_const]

variable (sub : U ⊆ c.dom) {f : 𝓡 → 𝓡} (active : ∀ t ∈ c.dom, f t ≠ 0 → t ∈ U)
include sub active

theorem Hist.cloak [FiniteDimensional 𝓡 Y]
    (hf : MovingDomain.PathExtensionBound c f A)
      (hg : MovingDomain.PathExtensionBound (c.restrict U) g B) :
    MovingDomain.PathExtensionBound c (fun t => f t • g t) (A * B) :=
  Hist.of_mute (hg := ((hf.restrict (Clock.restrict_sub sub)).smul hg hu)) hc hu
    (Asymptotic.NIOn.cloak hf.val.ni active hg.val.ni fun _ => hg.val.bound)
    fun _ ht hn => smul_eq_zero_of_left (by_contra fun h => hn (active _ ht h)) _

end MovingDomain
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
