module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKDefs

/-!
# Through operator calculus

API for ADS, through kernel lemma, in the zoom
calculus used in the reflecting proof. See `Lattice.Total` for the
definitions. Highlights:

* The action of `Through.val` on the angular spectrum and its time
  derivative `Through.time`.
* Singular kernel realization (`Through.full`) and Killing boost
  identity. The latter is our form of the impact derivative: the
  combination tested against a boosted density gives the derivative
  taken *after* convolution, with no differentiated singular kernel.
* `Through.oval`: cutoff limit for the zero-time angular kernel
  (here including odd modes, with a choice of dipole coefficient).
* `Through.Good`, `Through.SmoothOp`: basic invariances, joint
  regularity and stability on arcs.

Time differences are in radians. Angular integrals use probability
normalization. For the arc pricing bounds we don't try for sharp
operator norms in frequency, just polynomial.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped ComplexConjugate

namespace Through
variable [Zoom]

open Classical in
/-- Multiplier for the even, nonconstant part of the through kernel. -/
def valSymbol (τ l : K) : K :=
  if IntK (l / 2) ∧ 0 < l then
    1 / (l * (l + 1)) +
    2 * KS2.legendre l τ.cos / ((l - 1) * l * (l + 1) * (l + 2))
  else 0

open Classical in
def poissonSymbol (l : K) : K :=
  if IntK (l / 2) ∧ 0 < l then -(l * (l + 1))⁻¹ else 0

/-- Action dual to the boost in direction `B`. -/
def boostAdj (B : Fin 3 → K) (ρ : KS2 → K) (y : KS2) : K :=
  3 * (B ⬝ᵥ y.1) * ρ y - B ⬝ᵥ KS2.grad ρ y

/-- Properties of angular operators (at a fixed time difference). -/
structure Good (L : (KS2 → K) → KS2 → K) : Prop where
  reg {r : ℝ} (hr : 0 ≤ r) {f : KS2 → K} (hf : RegularZ r f univ) :
    RegularZ r (L f) univ
  even {f : KS2 → K} (hf : SmoothZ f univ) (x : KS2) : L f (-x) = L f x
  add {f g : KS2 → K} (hf : SmoothZ f univ) (hg : SmoothZ g univ) :
    L (f + g) = L f + L g
  smul {f : KS2 → K} (hf : SmoothZ f univ) (c : K) :
    L (c • f) = c • L f
  deriv {f : KS2 → K} (hf : SmoothZ f univ) (i : Fin 3) :
    L (kRderiv i f) = kRderiv i (L f)
  rotate {f : KS2 → K} (hf : SmoothZ f univ) (q : KS3) :
    L (f ∘ KS2.rotate q) = L f ∘ KS2.rotate q
  pair {f g : KS2 → K} (hf : SmoothZ f univ) (hg : SmoothZ g univ) :
    (∫ᶻ x, L f x * g x ∂kProb2) = ∫ᶻ x, f x * L g x ∂kProb2
  integral {A R : Type} [Reps A R] (μ : MeasureZ A) [μ.Finite]
      {r : ℝ} {f : A → KS2 → K}
      (hf : ∀ a ∈ μ.set, RegularZ r (f a) univ)
      (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ)) (x : KS2) :
    L (fun y => ∫ᶻ a, f a y ∂μ) x = ∫ᶻ a, L (f a) x ∂μ

variable {r : ℝ} {L : (KS2 → K) → KS2 → K} {f : KS2 → K}

theorem Good.evenZ (h : Good L) (hr : 0 ≤ r) (hf : RegularZ r f univ) :
    EvenZ r (L f) :=
  ⟨h.even hf.smoothZ, h.reg hr hf⟩

theorem Good.smooth (h : Good L) (hf : SmoothZ f univ) : SmoothZ (L f) univ :=
  let ⟨q, hq⟩ := hf
  (h.reg (le_max_left 0 q) (hq.weaken (le_max_right ..))).smoothZ

theorem Good.axial (h : Good L) (hf : SmoothZ f univ) (ha : KS2.Axial f) :
    KS2.Axial (L f) := by
  intro θ x
  have q : f ∘ KS2.rotate (KS3.az θ) = f := funext (ha θ)
  have e := h.rotate hf (KS3.az θ)
  rw [q] at e
  exact congrFun e.symm x

/-- Properties of the nonsingular families. -/
structure SmoothOp (M : K → (KS2 → K) → KS2 → K) : Prop where
  good (τ : K) : Good (M τ)
  mean_zero (τ : K) {ρ : KS2 → K} (h : SmoothZ ρ univ) :
    integralZ kProb2 (M τ ρ) = 0
  periodic (τ : K) {ρ : KS2 → K} (h : SmoothZ ρ univ) {n : K} (hn : IntK n) :
    M (τ + n * K.pi) ρ = M τ ρ
  price {r p : ℝ} (hr : 0 ≤ r) (τ : K) {ρ : KS2 → K}
      (h : RegularZ r ρ univ) (hp : Price p ρ) :
    Price (p - 4*r) (M τ ρ)
  lifts {A R : Type} [Reps A R] {r : ℝ} {ρ : A → KS2 → K} {τ : A → K} {s : Set A}
      (hτ : LiftsOn τ s)
      (hr : ∀ a ∈ s, RegularZ r (ρ a) univ)
      (hl : LiftsOn (Function.uncurry ρ) (s ×ˢ univ)) :
    LiftsOn (fun z => M (τ z.1) (ρ z.1) z.2) (s ×ˢ univ)
  arc {r p : ℝ} (hr : 0 ≤ r) {τ : K → K} (hτ : Arc τ)
      (ht : ∀ t ∈ delta, Price r (τ t - τ 0))
      {ρ : K → KS2 → K} (ha : Arc ρ)
      (h : ∀ t ∈ delta, RegularZ r (ρ t) univ)
      (hp : ∀ t ∈ delta, Price p (ρ t)) :
    Arc (fun t => M (τ t) (ρ t))
  temporal {r : ℝ} (hr : 0 ≤ r) {ρ : KS2 → K} (h : RegularZ r ρ univ) (x : KS2) :
    RegularZ r (fun τ => M τ ρ x) univ

theorem SmoothOp.evenZ0 {M : K → (KS2 → K) → KS2 → K}
    (hm : SmoothOp M) (hr : 0 ≤ r) (τ : K) (hf : RegularZ r f univ) :
    EvenZ0 r (M τ f) :=
  ⟨(hm.good τ).evenZ hr hf, hm.mean_zero τ hf.smoothZ⟩

end Through

open Through

class ThroughTheory [Through] : Prop where
  smooth_val [Zoom] : SmoothOp Through.val
  smooth_time [Zoom] : SmoothOp time
  smooth_reg [Zoom] : SmoothOp reg
  smooth_poisson [Zoom] : SmoothOp (fun _ => poisson)
  good_total [Zoom] (τ : K) : Good (total τ)
  good_totalTime [Zoom] (τ : K) : Good (totalTime τ)
  good_impact [Zoom] (τ : K) : Good (impact τ)

  val_neg [Zoom] (τ : K) {ρ : KS2 → K} (h : SmoothZ ρ univ) :
    Through.val (-τ) ρ = Through.val τ ρ
  time_neg [Zoom] (τ : K) {ρ : KS2 → K} (h : SmoothZ ρ univ) :
    time (-τ) ρ = -(time τ ρ)
  reg_neg [Zoom] (τ : K) {ρ : KS2 → K} (h : SmoothZ ρ univ) :
    reg (-τ) ρ = -(reg τ ρ)

  val_project [Zoom] (τ : K) {ρ : KS2 → K} (h : SmoothZ ρ univ) (l : K) :
    KS2.project l (Through.val τ ρ) = valSymbol τ l • KS2.project l ρ
  poisson_project [Zoom] {ρ : KS2 → K} (h : SmoothZ ρ univ) (l : K) :
    KS2.project l (poisson ρ) = poissonSymbol l • KS2.project l ρ
  lap_poisson [Zoom] {r : ℝ} {ρ : KS2 → K} (h : EvenZ r ρ) (x : KS2) :
    KS2.lap (poisson ρ) x = ρ x - integralZ kProb2 ρ

  val_hasDifZ [Zoom] (τ : K) {ρ : KS2 → K} (h : SmoothZ ρ univ) (x : KS2) :
    HasDifZ (fun t => Through.val t ρ x) τ 1 (time τ ρ x)
  total_hasDifZ [Zoom] {τ : K} (hτ : τ.sin ≠ 0) {ρ : KS2 → K} (h : SmoothZ ρ univ)
      (x : KS2) :
    HasDifZ (fun t => total t ρ x) τ 1 (totalTime τ ρ x)
  /-- Short formula for the regular part of the impact potential. -/
  reg_eq [Zoom] (τ : K) {ρ : KS2 → K} (h : SmoothZ ρ univ) :
    reg τ ρ = (-2 : K) • poisson (time τ ρ)

  gradAdj_reg [Zoom] {r : ℝ} (hr : 0 ≤ r)
      {J : KS2 → Fin 3 → K} (hJ : RegularZ r J univ) :
    RegularZ r (gradAdj J) univ
  dipAdj_evenZ [Zoom] {r : ℝ} (hr : 0 ≤ r) (τ : K)
      {T : KS2 → K} (hT : RegularZ r T univ)
      {J : KS2 → Fin 3 → K} (hJ : RegularZ r J univ) :
    EvenZ r (dipAdj τ T J)
  gradAdj_pair [Zoom] {ρ : KS2 → K} (h : SmoothZ ρ univ)
      {J : KS2 → Fin 3 → K} (hJ : SmoothZ J univ) :
    (∫ᶻ x, ρ x * gradAdj J x ∂kProb2) =
      ∫ᶻ x, J x ⬝ᵥ KS2.grad ρ x ∂kProb2
  dipAdj_pair [Zoom] (τ : K)
      {ρ T : KS2 → K} (h : SmoothZ ρ univ) (hT : SmoothZ T univ)
      {J : KS2 → Fin 3 → K} (hJ : SmoothZ J univ) :
    (∫ᶻ x, ρ x * dipAdj τ T J x ∂kProb2) =
      ∫ᶻ x, T x * totalTime τ ρ x + J x ⬝ᵥ KS2.grad (impact τ ρ) x ∂kProb2

  /-- Clipped kernels converge to `full`, with the stated price. -/
  full_error [Zoom] {p q : ℝ} {τ : K} (hτ : τ.sin ≠ 0)
      {ρ : KS2 → K} (h : Lifts ρ) (hp : Price p ρ)
      (hq : 0 < q) {ε : K} (hε : 0 < ε) (hqε : Price q ε) (x : KS2) :
    Price (p + q) (full τ ρ x -
      ∫ᶻ y, greenc ε τ.cos (x.1 ⬝ᵥ y.1) * ρ y ∂kProb2)
  full_eq [Zoom] {r : ℝ} {τ : K} (hτ : τ.sin ≠ 0)
      {ρ : KS2 → K} (h : EvenZ r ρ) :
    full τ ρ = total τ ρ
  /-- Boost identity for the impact derivative. -/
  boost [Zoom] {r : ℝ} {τ : K} (hτ : τ.sin ≠ 0) {ρ : KS2 → K} (h : EvenZ r ρ)
      {x : KS2} {B : Fin 3 → K} (hB : B ⬝ᵥ x.1 = 0) :
    τ.sin * (B ⬝ᵥ KS2.grad (impact τ ρ) x) =
      τ.cos * (B ⬝ᵥ KS2.grad (total τ ρ) x) + full τ (boostAdj B ρ) x

  full_add [Zoom] {τ : K} (hτ : τ.sin ≠ 0) {ρ η : KS2 → K} (h : Lifts ρ) (e : Lifts η) :
    full τ (ρ + η) = full τ ρ + full τ η
  full_smul [Zoom] {τ : K} (hτ : τ.sin ≠ 0) {ρ : KS2 → K} (h : Lifts ρ) (c : K) :
    full τ (c • ρ) = c • full τ ρ

  oval_error [Zoom] {p q : ℝ} {ρ : KS2 → KC} (h : Lifts ρ) (hp : Price p ρ)
      (hq : 0 < q) {ε : K} (hε : 0 < ε) (hqε : Price q ε) (x : KS2) :
    Price (p + q) (oval ρ x -
      ∫ᶻ y, kernel ε (x.1 ⬝ᵥ y.1) • ρ y ∂kProb2)
  oval_price [Zoom] {p : ℝ} {ρ : KS2 → KC} (h : Lifts ρ) (hp : Price p ρ) :
    Price p (oval ρ)
  oval_add [Zoom] {ρ η : KS2 → KC} (h : Lifts ρ) (e : Lifts η) :
    oval (ρ + η) = oval ρ + oval η
  oval_smul [Zoom] {ρ : KS2 → KC} (h : Lifts ρ) (c : KC) :
    oval (c • ρ) = c • oval ρ
  oval_pair [Zoom] {ρ η : KS2 → KC} (h : Lifts ρ) (e : Lifts η) :
    (∫ᶻ x, oval ρ x * η x ∂kProb2) = ∫ᶻ x, ρ x * oval η x ∂kProb2
  oval_conj [Zoom] {ρ : KS2 → KC} (h : Lifts ρ) (x : KS2) :
    oval (fun y => conj (ρ y)) x = conj (oval ρ x)
  oval_rotate [Zoom] {ρ : KS2 → KC} (h : Lifts ρ) (q : KS3) :
    oval (ρ ∘ KS2.rotate q) = oval ρ ∘ KS2.rotate q
  oval_neg [Zoom] {ρ : KS2 → KC} (h : Lifts ρ) (x : KS2) :
    oval (fun y => ρ (-y)) x = oval ρ (-x)
  oval_lifts [Zoom] {ρ : KS2 → KC} (h : Lifts ρ) :
    Lifts (oval ρ)
  oval_liftsOn [Zoom] {A R : Type} [Reps A R] {p : ℝ} {s : Set A} {ρ : A → KS2 → KC}
      (h : LiftsOn (Function.uncurry ρ) (s ×ˢ univ))
      (hp : ∀ a ∈ s, Price p (ρ a)) :
    LiftsOn (fun z => oval (ρ z.1) z.2) (s ×ˢ univ)
  oval_integral [Zoom] {A R : Type} [Reps A R] (μ : MeasureZ A) [μ.Finite] {ρ : A → KS2 → KC}
      (h : LiftsOn (Function.uncurry ρ) (μ.set ×ˢ univ)) (x : KS2) :
    oval (fun y => ∫ᶻ a, ρ a y ∂μ) x = ∫ᶻ a, oval (ρ a) x ∂μ
  oval_arc [Zoom] {p : ℝ} {ρ : K → KS2 → KC} (ha : Arc ρ)
      (h : ∀ t ∈ delta, Lifts (ρ t))
      (hp : ∀ t ∈ delta, Price p (ρ t)) :
    Arc (fun t => oval (ρ t))
  oval_reg [Zoom] {r : ℝ} (hr : 0 ≤ r) {ρ : KS2 → KC} (h : RegularZ r ρ univ) :
    RegularZ r (oval ρ) univ
  oval_eq [Zoom] {r : ℝ} {ρ : KS2 → K} (h : EvenZ r ρ) (x : KS2) :
    oval (fun y => (ρ y : KC)) x = (Through.val 0 ρ x : KC)

namespace Through
export ThroughTheory (smooth_val smooth_time smooth_reg smooth_poisson good_total
  good_totalTime good_impact val_neg time_neg reg_neg val_project poisson_project lap_poisson
  val_hasDifZ total_hasDifZ reg_eq gradAdj_reg dipAdj_evenZ gradAdj_pair dipAdj_pair
  full_error full_eq boost full_add full_smul oval_error oval_price oval_add oval_smul
  oval_pair oval_conj oval_rotate oval_neg oval_lifts oval_liftsOn oval_integral oval_arc
  oval_reg oval_eq)
end Through

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
