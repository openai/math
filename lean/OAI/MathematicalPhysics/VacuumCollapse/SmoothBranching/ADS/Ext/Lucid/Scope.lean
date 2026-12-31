module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisFourier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Microscopes for optical averaging

For integration along a Hamilton vector field in the chirped oscillatory
regime (as in ADS bchirp, optical equation) we use a Fourier multiplier
as a preconditioner. It needs to be an approximate primitive on a class
of profiles. Instead of doing a full symbol calculus we check this
by looking locally, at wavelengths. This file describes our criterion.

* The profiles have an auxiliary "clock" (shifts) as in the vacuum
  calculation. We work Fourier mode by Fourier mode in that clock.
* The microscope looks at a mode on a path in phase space, undoing
  the oscillation. The length of the path typically corresponds to
  **many** wavelengths. It checks analyticity, not sizes.
* Thus it suffices to build a path of this sort tangent to the
  characteristic, realising the expected divisor (multiplier)
  to leading order. Or a combination of such paths. Indeed
  analyticity after undoing oscillation then implies that taking a
  derivative along the characteristic amounts, to leading order,
  to multiplication by the reciprocal divisor.

This leads to contraction as needed in optical averaging.
We can arrange the scope tests in different ways; for example,
we can give all the paths tangent to the characteristic, or give
many paths sensitive to some geometry (including, e.g., momentum
variation).

We also give criteria for this to work in an optical grammar by
checking things on its scalar factors.

See `ScopeTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open DSL
open Avg
open OpticK (Phase)
open Raw (PriceOn Above)
open Set

variable [Zoom]

/-! ## Testing modes -/

/-- A testing path through phase space, with accompanying demodulator. -/
structure Probe where
  γ : K → Phase 4
  u : K → KC

namespace Probe

def dir (p : Probe) : Phase 4 := difZ p.γ 0 1
def rate (p : Probe) : KC := difZ p.u 0 1

/-- Conditions for relevance at a phase point on a given domain.
In particular the path has to stay in the domain, even if we only
use its tangent in the final calculation. -/
structure Valid (p : Probe) (Ω : Port) (z : Phase 4) : Prop where
  arc : Arc p.γ
  stays : MapsTo p.γ delta Ω
  start : p.γ 0 = z
  one : p.u 0 = 1
  price : PriceOn delta 0 p.u
  hol : HolAt p.u 0

end Probe

/-- Applying a covector to the Hamilton vector field. We allow
complex Hamiltonians, using complex bilinear extension. -/
def atX (Q : OH) (z : Phase 4) (L : Phase 4 →ₗ[K] KC) : KC :=
  ∑ j, (OpticK.dp Q z j * L (Pi.single j 1, 0) -
    OpticK.dx Q z j * L (0, Pi.single j 1))

/-- The microscope data at one clock.
* `freq`: allowed frequencies (besides zero, which is always allowed)
* `miss`: phase points where a given mode (nonzero frequency)
  doesn't contribute
* `test`: probes (per mode and phase point)
-/
structure Scope (i : Type) where
  freq : Set (Clock i)
  miss : Clock i → Port
  test : Clock i → Phase 4 → Set Probe

namespace Scope

variable {i : Type} [Finite i]

/-- Spots (nonzero frequency and phase point) where we allow signal. -/
structure Hit (S : Scope i) (Ω : Port) (k : Clock i) (z : Phase 4) : Prop where
  here : z ∈ Ω
  int : CartInt k
  ne : k ≠ 0
  freq : k ∈ S.freq
  not_miss : z ∉ S.miss k

/-- Conditions on mode functions. The microscope checks analyticity
on the specified probes, and requires no signal in certain modes. -/
structure Pass (S : Scope i) (Ω : Port) (m : Clock i → OH) : Prop where
  vanish {z : Phase 4} {k : Clock i} :
    z ∈ Ω → CartInt k → k ≠ 0 → (k ∉ S.freq ∨ z ∈ S.miss k) → m k z = 0
  arc {z : Phase 4} {k : Clock i} {p : Probe} :
    S.Hit Ω k z → p ∈ S.test k z → p.Valid Ω z →
    Arc (fun t => p.u t * m k (p.γ t))

/-- The qualitative tests on one profile. -/
structure Good (S : Scope i) (Ω : Port) (f : OP i) : Prop where
  regular (z) : z ∈ Ω →
    ∃ v, LiftsOn f (over (disc v z)) ∧ ∀ t, Hol (freeze f t) (disc v z)
  periodic (z) : z ∈ Ω → PeriodicZ (fun t => f (t, z))
  pass : S.Pass Ω (Clock.mode f)

/-- For the weight we price the modes (allowing also pointwise-high
remainders with no regularity, as in the vacuum formalism). -/
def wt (S : Scope i) (Ω : Port) (p : ℝ) (f : OP i) : Prop :=
  ∃ g : OP i, Above Ω p (f - g) ∧
    ∀ z ∈ Ω, Lifts (fun t => g (t, z)) ∧ PeriodicZ (fun t => g (t, z)) ∧
      ∀ k, CartInt k → Price p (Clock.mode g k z) ∧
        (k ≠ 0 → k ∉ S.freq → Clock.mode g k z = 0)

/-- Guarding a zone `Z` in `Ω`. -/
def guardOn (S : Scope i) (Z Ω : Port) : Guard i where
  zone := Z
  good := S.Good Ω
  wt := S.wt Ω

/-! ## Local criterion -/

/-- Alignment at a spot. The tests must suffice to estimate
the error, given a prospective value and differential. A condition
of linear algebra. -/
structure Target (T : Set Probe) (Ω : Port) (z : Phase 4) (r : KC)
    (Q : OH) (ε : ℝ) : Prop where
  ne : r ≠ 0
  estimate (p : ℝ) (c : KC) (L : Phase 4 →ₗ[K] KC) : Price p c →
    (∀ h ∈ T, h.Valid Ω z → Price p (L h.dir + h.rate * c)) →
    Price (p + ε) (c - r * atX Q z L)

abbrev MatrixField := Fin 4 → Fin 4 → OH

/-- Fourier multiplier on profile modes. -/
def paint {X : Type} (R : Clock i → X → KC) (f : Clock i × X → KC) :
    Clock i × X → KC :=
  Clock.paint (R * Clock.mode f)

/-- The device using multiplier `R`. -/
def device (R : Clock i → OH) (χ : OH) (M : MatrixField) : Device i where
  χ := χ
  M := M
  J := paint R

/-- Weight bound on spectrum and liftability of multiplier slices. -/
structure Sees (S : Scope i) (Ω : Port) (R : Clock i → OH) (w : ℝ) : Prop where
  weight : Clock.Weight S.freq w
  lifts (z) : z ∈ Ω → LiftsOn (fun k => R k z) (Clock.lattice i)

/-- Regular multiplier. -/
structure Fees (S : Scope i) (Ω : Port) (R : Clock i → OH) (w : ℝ) : Prop
    extends Sees S Ω R w where
  nonneg : 0 ≤ w
  dc : EqOn (R 0) 0 Ω
  price {k z} : S.Hit Ω k z → Price (-w) (R k z)

/-- Requirements of the local criterion. -/
structure Ready (S : Scope i) (Z Ω : Port)
    (R : Clock i → OH) (χ : OH) (M : MatrixField)
    (Q : OH) (w ε : ℝ) : Prop extends Fees S Ω R w where
  wide : Wide w (Ω \ Z)
  support : EqOn χ 0 (Ω \ Z)
  χ_price : PriceOn Ω (-w) χ
  M_price (j l : Fin 4) : PriceOn Ω (-w) (M j l)
  aim {k z} : S.Hit Ω k z → z ∈ Z → Target (S.test k z) Ω z (R k z) Q ε

end Scope

/-! ## Checking on scalar factors -/

namespace Scope

variable {β α ρ σ : Type} {ι : α → Type}
variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]

/-- Liftability jointly, on the lattice. -/
def Lifted (a : α) (R : Panel β ρ → Clocks ι → Clock (ι a) → OH) : Prop :=
  ∀ b, Clock.LiftsSeq
    (fun k (x : Clocks ι × Screen ρ) => R (b, x.2.1) x.1 k x.2.2)

/-- Applying multipliers at an axis, to an optical vista. -/
def paintVista (a : α) (R : Panel β ρ → Clocks ι → Clock (ι a) → OH)
    (f : Vista β ι ρ) : Vista β ι ρ :=
  Vista.gather fun b => Clocks.act a (fun θ => paint (R b θ)) (f.slice b)

/-- Applying multipliers at an axis, to a scalar sheet. -/
def paintSheet (a : α)
    (U : Panel β ρ → Clocks ι → Clock (ι a) → K4 → KC)
    (f : Sheet β ι ρ) : Sheet β ι ρ :=
  Sheet.gather fun b => Clocks.act a (fun θ => paint (U b θ)) (f.slice b)

/-- Tests on a single sheet, at a given axis. The primitive must map
the sheet back into a certain weave. -/
structure Check (A : Ether β ρ) (P : Sheet β ι ρ → Prop) (Ω : Panel β ρ → Port)
    (a : α)
    (S : Panel β ρ → Clocks ι → Scope (ι a))
    (R : Panel β ρ → Clocks ι → Clock (ι a) → OH)
    (f : Sheet β ι ρ) : Prop where
  periodic (b θ) : Clock.Periodic (Clocks.focus a (f.slice b) θ)
  pass (b θ) : (S b θ).Pass (Ω b)
    (fun k z => Clock.mode (Clocks.focus a (f.slice b) θ) k z.1)
  paint : weave A P (paintVista a R (record f))

/-- Tests on angular factors. -/
def Clear (A : Ether β ρ) (Ω : Panel β ρ → Port) (a : α)
    (S : Panel β ρ → Clocks ι → Scope (ι a)) : Prop :=
  ∀ (b : Panel β ρ) (θ : Clocks ι) (k : Clock (ι a)) (z : Phase 4),
    (S b θ).Hit (Ω b) k z →
    ∀ p ∈ (S b θ).test k z, p.Valid (Ω b) z →
    ∀ c, A c → Arc (fun t => c.slice b (p.γ t))

end Scope

open Scope in
/-- Criterion and transfer principles for scopes. -/
class ScopeTheory : Prop where
  /-- Readiness implies the primitive estimates. -/
  secures :
    ∀ [Zoom] {i : Type} [Finite i] {S : Scope i} {Z Ω R χ M Q w ε},
      S.Ready Z Ω R χ M Q w ε →
      (S.guardOn Z Ω).Secures Ω w ε (device R χ M) Q

  /-- Action of a multiplier on approved profiles. -/
  mode_paint :
    ∀ [Zoom] {i : Type} [Finite i] {S : Scope i} {Ω R w f},
      S.Sees Ω R w → S.Good Ω f →
      ∀ {z}, z ∈ Ω → ∀ {k}, CartInt k →
        Clock.mode (paint R f) k z = R k z * Clock.mode f k z

  /-- Transfer from sheets to optical profiles: enough to test scalar
  factors. Here the scalar predicate `P` can already impose independence
  of faster shifts, while the target `P'` is unrestricted. -/
  transfer :
    ∀ [Zoom] {β α : Type} [LinearOrder α] [Finite α] {ι : α → Type} [∀ c, Finite (ι c)]
      {ρ : Type} [Finite ρ]
      {A : Ether β ρ} {P P' : Sheet β ι ρ → Prop} {Ω : Panel β ρ → Port}
      {w v : ℝ} {a : α}
      {S : Panel β ρ → Clocks ι → Scope (ι a)}
      {R : Panel β ρ → Clocks ι → Clock (ι a) → OH}
      {f : Panel β ρ → GO ι},
      tint A P Ω f →
      A.Fluid → (∀ g, P g → ∀ b, UniformZ v (g b)) →
      (∀ b, Wide w (Ω b)) →
      (∀ b θ, (S b θ).Fees (Ω b) (R b θ) w) →
      Lifted a R → Clear A Ω a S →
      (∀ g, P g → Check A P' Ω a S R g) →
      (∀ b θ, (S b θ).Good (Ω b) (Clocks.focus a (f b) θ)) ∧
        tint A P' Ω (fun b => Clocks.act a (fun θ => paint (R b θ)) (f b))

  /-- Scalar checks transfer from sheets to their hull. -/
  check_hull :
    ∀ [Zoom] {β α : Type} [LinearOrder α] [Finite α] {ι : α → Type} [∀ c, Finite (ι c)]
      {ρ : Type} [Finite ρ]
      {A : Ether β ρ} {P P' : Sheet β ι ρ → Prop} {Ω : Panel β ρ → Port} {v : ℝ} {a : α}
      {S : Panel β ρ → Clocks ι → Scope (ι a)}
      {R : Panel β ρ → Clocks ι → Clock (ι a) → OH}
      {f : Sheet β ι ρ},
      Hull P f → (∀ g, P g → ∀ b, UniformZ v (g b)) →
      Lifted a R → (∀ g, P g → Check A P' Ω a S R g) →
      Check A P' Ω a S R f

  /-- Transfer with an additional modulation factor, e.g. for testing after
  demodulation along a path. This property on sheets transfers to optical
  profiles. Neither the modulation nor the path need be analytic. -/
  arc_mul :
    ∀ [Zoom] {β α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {A : Ether β ρ} {P : Sheet β ι ρ → Prop}
      {Ω : Panel β ρ → Port} {f : Panel β ρ → GO ι}
      {b : β} {u : K → Clocks ι × Screen ρ} {m : K → KC},
      tint A P Ω f → MapsTo u delta (chamber Ω b) →
      (∀ c, A c → Arc (fun t => c.showOn b (u t))) →
      (∀ g, P g → Arc (fun t => m t * record g b (u t))) →
      Arc (fun t => m t * Vista.gather f b (u t))

  /-- Scalar multiplier version of transfer through a hull. -/
  hull_paintSheet :
    ∀ [Zoom] {β α : Type} [LinearOrder α] [Finite α] {ι : α → Type} [∀ c, Finite (ι c)]
      {ρ : Type} [Finite ρ]
      {P P' : Sheet β ι ρ → Prop} {v : ℝ} {a : α}
      {U : Panel β ρ → Clocks ι → Clock (ι a) → K4 → KC}
      {f : Sheet β ι ρ},
      Hull P f → (∀ g, P g → ∀ b, UniformZ v (g b)) →
      (∀ g, P g → ∀ b θ, Clock.Periodic (Clocks.focus a (g.slice b) θ)) →
      (∀ b, Clock.LiftsSeq (fun k (x : Site ι ρ) => U (b, x.2.1) x.1 k x.2.2)) →
      (∀ g, P g → P' (paintSheet a U g)) →
      Hull P' (paintSheet a U f)

  /-- Variant of `LucidTheory.master`: the sheet predicates
  need not come with any hull operations. -/
  master :
    ∀ [Zoom] {σ β α : Type} [LinearOrder α] [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {A : Ether β ρ} {D : Set (MI σ)} {G : Grammar σ β ι ρ}
      {Ω : Panel β ρ → Port} {w ε : ℝ},
      A.Fluid → Broad D G →
      A.Covers Ω w → Roomy D G Ω w → (∀ b, Wide w (Ω b)) →
      0 < ε → ε ≤ w → MI.Down D → G 0 1 →
      (∀ n m, n + m ∈ D → ∀ f g, G n f → G m g → G (n + m) (f * g)) →
      (∀ n ∈ D, ∀ f, G n f → ∀ j, G n (Sheet.dx j f)) →
      (frame A D G Ω w ε).Master

namespace tint
export ScopeTheory (arc_mul)
end tint

namespace Scope

export ScopeTheory (secures mode_paint transfer check_hull hull_paintSheet)

end Scope

namespace Scope

section

variable {β α ρ σ : Type} {ι : α → Type}
variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

/-- Criterion for an optical axis in a stack, by checking prefix-independent
scalar profiles. `pre` and `post` are grammar closure hypotheses (available,
e.g., from a `Link` across an interval containing this axis). -/
theorem axis [LucidTheory] [ScopeTheory]
    {A : Ether β ρ} {G : Grammar σ β ι ρ}
    {D : Set (MI σ)} {Ω : Panel β ρ → Port}
    {w ε : ℝ} {a : α}
    {S : Panel β ρ → Clocks ι → Scope (ι a)}
    {R : Panel β ρ → Clocks ι → Clock (ι a) → OH}
    {Z : Panel β ρ → Clocks ι → Port}
    {χ : Panel β ρ → Clocks ι → OH}
    {M : Panel β ρ → Clocks ι → MatrixField}
    {Q : Panel β ρ → OH}
    (fluid : A.Fluid) (broad : Broad D G)
    (pre : ∀ n ∈ D, ∀ g, G n g → G n (Sheet.before (Iio a) g))
    (post : ∀ n ∈ D, ∀ g, G n g → G n (Sheet.before (Iic a) g))
    (wide : ∀ b, Wide w (Ω b))
    (ready : ∀ b θ, (S b θ).Ready (Z b θ) (Ω b) (R b θ) (χ b θ) (M b θ) (Q b) w ε)
    (stable : ∀ b θ θ', (∀ c, a < c → θ c = θ' c) →
      device (R b θ) (χ b θ) (M b θ) = device (R b θ') (χ b θ') (M b θ'))
    (cutoff : tint A (G 0) Ω (fun b (θ, z) => χ b θ z))
    (matrix : ∀ i j, tint A (G 0) Ω (fun b (θ, z) => M b θ i j z))
    (lifted : Lifted a R)
    (clear : Clear A Ω a S)
    (checks : ∀ n ∈ D, ∀ g, G n g → (∀ b, Clocks.Free (Iio a) (g b)) →
      Check A (G n) Ω a S R g) :
    (frame A D G Ω w ε).At a
      (fun b θ => device (R b θ) (χ b θ) (M b θ))
      (fun b θ => (S b θ).guardOn (Z b θ) (Ω b)) Q := by
  obtain ⟨v, hv⟩ := broad
  have go {n f} (hn : n ∈ D) (hf : tint A (G n) Ω f)
      (free : ∀ b, Clocks.Free (Iio a) (f b)) :
      (∀ b θ, (S b θ).Good (Ω b) (Clocks.focus a (f b) θ)) ∧
      tint A (G n) Ω (fun b => Clocks.act a (fun θ => paint (R b θ)) (f b)) := by
    have hf' : tint A (fun g => G n g ∧ ∀ b, Clocks.Free (Iio a) (g b)) Ω f := by
      have e : (fun b => Clocks.before (Iio a) (f b)) = f :=
        funext fun b => (free b).before_eq
      rw [← e]
      exact Lucid.before hf fun g hg => ⟨pre n hn g hg, fun b => Clocks.free_before _ (g b)⟩
    exact transfer hf' fluid (fun g hg => hv n hn g hg.1) wide
      (fun b θ => (ready b θ).toFees) lifted clear
      (fun g hg => checks n hn g hg.1 hg.2)
  refine ⟨stable, fun b θ => secures (ready b θ), fun hn hf h => (go hn hf h).1,
    cutoff, matrix, fun hn hf h => (go hn hf h).2, ?_⟩
  intro n f hn hf h
  have e : (fun b => Clocks.before (Iic a) (f b)) =
      (fun b => Clocks.mean a (f b)) := by
    funext b
    rw [Clocks.before_Iic, (h b).before_eq]
  rw [← e]
  exact Lucid.before hf (post n hn)

end

end Scope

/-! ## Auxiliary lemmas -/

namespace Scope

section

variable {i : Type} [Finite i] {S : Scope i} {Ω Ω' Z : Port}

/-! ### Shrinking -/

theorem Hit.mono {k z} (h : S.Hit Ω k z) (hΩ : Ω ⊆ Ω') :
    S.Hit Ω' k z :=
  { h with here := hΩ h.here }

theorem Pass.mono {m} (h : S.Pass Ω m) (hΩ : Ω' ⊆ Ω) : S.Pass Ω' m where
  vanish hz := h.vanish (hΩ hz)
  arc hit hp hv :=
    h.arc (hit.mono hΩ) hp { hv with stays := fun _ ht => hΩ (hv.stays ht) }

theorem Good.mono {f} (h : S.Good Ω f) (hΩ : Ω' ⊆ Ω) : S.Good Ω' f where
  regular z hz := h.regular z (hΩ hz)
  periodic z hz := h.periodic z (hΩ hz)
  pass := h.pass.mono hΩ

theorem admit_mono {f} (h : (S.guardOn Z Ω).Admit Ω f) (hΩ : Ω' ⊆ Ω) :
    (S.guardOn Z Ω').Admit Ω' f where
  good := Good.mono h.good hΩ
  hard := ⟨fun _ hz => h.hard.mean (hΩ hz),
    fun _ hz => h.hard.support ⟨hΩ hz.1, hz.2⟩⟩

/-! ### Scaling -/

theorem Pass.smul {m} (h : S.Pass Ω m) (c : KC) : S.Pass Ω (c • m) where
  vanish hz hk hne hb := by
    rw [Pi.smul_apply, Pi.smul_apply, h.vanish hz hk hne hb, smul_zero]
  arc hit hp hv := ((Arc.const c).mul (h.arc hit hp hv)).congr fun t _ =>
    mul_left_comm _ _ _

theorem Good.smul {f} (h : S.Good Ω f) (c : KC) : S.Good Ω (c • f) where
  regular z hz := by
    obtain ⟨v, hl, ha⟩ := h.regular z hz
    exact ⟨v, (LiftsOn.const c).mul hl, fun t => (Hol.const c).mul (ha t)⟩
  periodic z hz t k hk := congrArg (c * ·) (h.periodic z hz t k hk)
  pass := by rw [Clock.mode_smul]; exact h.pass.smul c

theorem admit_smul {f} (h : (S.guardOn Z Ω).Admit Ω f) (c : KC) :
    (S.guardOn Z Ω).Admit Ω (c • f) where
  good := Good.smul h.good c
  hard := by
    constructor
    · intro z hz
      rw [← Clock.mode_DC, Clock.mode_smul, Pi.smul_apply, Clock.mode_DC, Pi.smul_apply,
        h.hard.mean hz, Pi.zero_apply, smul_zero]
    · intro z hz
      rw [Pi.smul_apply, h.hard.support hz, Pi.zero_apply, smul_zero]

/-! ### Multiplier operations -/

variable {X : Type}
variable (R : Clock i → X → KC)

theorem paint_zero : paint R 0 = 0 := by
  rw [paint, Clock.mode_zero, mul_zero, Clock.paint_zero]

theorem paint_sub (f g) : paint R (f - g) = paint R f - paint R g := by
  unfold paint
  rw [Clock.mode_sub, mul_sub, Clock.paint_sub]

theorem paint_smul (c : KC) (f) : paint R (c • f) = c • paint R f := by
  unfold paint
  rw [Clock.mode_smul, mul_smul_comm, Clock.paint_smul]

theorem paint_apply (f) (t x) :
    paint R f (t, x) = synthZ (fun k => R k x * Clock.mode f k x) t :=
  rfl

private theorem modeDC [ClockTheory] (c : KC) {k : Clock i} (hk : CartInt k) (hne : k ≠ 0) :
    fourierCoeffZ (fun _ => c) k = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ¬Price p k := not_forall.mp (mt zero_of_price hne)
  have h : UniformZ (-p) (fun _ : Clock i × K => c) :=
    ⟨.const _, fun _ => .const _⟩
  exact congrFun
    ((Clock.band_of_uniform h (fun _ _ _ _ => rfl)).spectrum k hk (by
      simpa only [mem_ofPred_eq, neg_neg]))
    0

theorem modeOsc [ClockTheory] (f : Clock i × X → KC) {k : Clock i}
    (hk : CartInt k) (hne : k ≠ 0) : Clock.mode (Clock.osc f) k = Clock.mode f k := by
  funext x
  simpa only [modeDC _ hk hne, sub_zero] using!
    fourierCoeffZ_sub (fun t => f (t, x)) (fun _ => Clock.mean f x) k

theorem paint_osc [ClockTheory] (hz : R 0 = 0) (f : Clock i × X → KC) :
    paint R (Clock.osc f) = paint R f := by
  apply Clock.paint_congr
  intro k hk
  simp only [Pi.mul_apply]
  by_cases he : k = 0
  · rw [he, hz, zero_mul, zero_mul]
  · rw [modeOsc f hk he]

end

section

variable {β α ρ : Type} {ι : α → Type}
variable [LinearOrder α] [∀ a, Finite (ι a)]
variable {A : Ether β ρ} {P : Sheet β ι ρ → Prop} {Ω : Panel β ρ → Port}
variable {a : α}
variable {S : Panel β ρ → Clocks ι → Scope (ι a)}
variable {R : Panel β ρ → Clocks ι → Clock (ι a) → OH}
variable {g : Sheet β ι ρ}

/-- To check a sheet independent of faster shifts it suffices to check
its oscillatory part. -/
theorem Check.of_proj [Finite α] [ClockTheory]
    (h : Check A P Ω a S R (Sheet.proj a g))
    (free : ∀ b, Clocks.Free (Iio a) (g b))
    (dc : ∀ b θ, R b θ 0 = 0) : Check A P Ω a S R g := by
  have e (b : Panel β ρ) (θ) :
      Clocks.focus a ((Sheet.proj a g).slice b) θ =
      Clock.osc (Clocks.focus a (g.slice b) θ) := by
    have h₁ := Clocks.focus_proj a (g b.1) θ
    rw [(free b.1).before_eq] at h₁
    exact funext fun z => congrFun h₁ (z.1, b.2, z.2)
  refine ⟨?_, ?_, ?_⟩
  · intro b θ
    have hp := h.periodic b θ
    rw [e] at hp
    intro x t k hk
    exact sub_left_inj.mp (hp x t k hk)
  · intro b θ
    have hp := h.pass b θ
    rw [e] at hp
    constructor
    · intro z k hz hk hn hb
      rw [← modeOsc _ hk hn]
      exact hp.vanish hz hk hn hb
    · intro z k p hit ht hv
      rw [← modeOsc _ hit.int hit.ne]
      exact hp.arc hit ht hv
  · have hk : paintVista a R (record (Sheet.proj a g)) = paintVista a R (record g) := by
      funext b ⟨θ, v, z⟩
      have e₀ :
          Clocks.focus a ((record (Sheet.proj a g)).slice (b, v)) θ =
          Clock.osc (Clocks.focus a ((record g).slice (b, v)) θ) :=
        funext fun y => congrFun (e (b, v) θ) (y.1, y.2.1)
      exact congrFun
        ((congrArg (Scope.paint (R (b, v) θ)) e₀).trans (paint_osc _ (dc _ _) _)) (θ a, z)
    rw [← hk]
    exact h.paint

/-! ### Separated multipliers -/

theorem paintVista_record (b : Panel β ρ) (θ : Clocks ι) (z : Phase 4) :
    (paintVista a R (record g)).slice b (θ, z) =
    synthZ (fun k => R b θ k z * Clock.mode (Clocks.focus a (g.slice b) θ) k z.1) (θ a) :=
  rfl

private theorem synth_sum {i : Type} [Finite i] {E : Type}
    (s : Finset E) (c : E → KC) (f : E → Clock i → KC) (x : Clock i) :
    synthZ (fun k => ∑ e ∈ s, c e * f e k) x =
    ∑ e ∈ s, c e * synthZ (f e) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using synthZ_zero (B := KC) x
  | insert e s he ih =>
    simp_rw [Finset.sum_insert he]
    rw [synthZ_add (fun k => c e * f e k) (fun k => ∑ j ∈ s, c j * f j k), ih]
    exact congrArg (· + _) (synthZ_smul (c e) (f e) x)

variable {E : Type} [Fintype E]
variable {I : E → Backdrop β ρ}
variable {U : E → Panel β ρ → Clocks ι → Clock (ι a) → K4 → KC}

theorem paintVista_record_sum
    (dec : ∀ b θ k z, CartInt k → R b θ k z =
      ∑ e, (I e).slice b z * U e b θ k z.1) :
    paintVista a R (record g) =
      ∑ e, (I e).showOn * record (paintSheet a (U e) g) := by
  funext d ⟨θ, v, z⟩
  rw [Finset.sum_apply, Finset.sum_apply]
  let b := (d, v)
  let m k := Clock.mode (Clocks.focus a (g.slice b) θ) k z.1
  let c e := (I e).slice b z
  let f e k := U e b θ k z.1 * m k
  have h (k) (hk : CartInt k) :
      R b θ k z * m k = ∑ e, c e * f e k := by
    simp only [dec _ _ _ _ hk, Finset.sum_mul, mul_assoc, c, f]
  exact (congrFun (synthZ_congr h) _).trans (synth_sum _ c f (θ a))

/-- Preservation for separated multipliers. -/
theorem weave_paint_sum [Finite α] [Finite ρ] [LucidTheory]
    (fluid : A.Fluid) (good : ∀ f, P f → Hull.Good f)
    (hI : ∀ e, A (I e))
    (hU : ∀ e, P (paintSheet a (U e) g))
    (dec : ∀ b θ k z, CartInt k → R b θ k z =
      ∑ e, (I e).slice b z * U e b θ k z.1) :
    weave A P (paintVista a R (record g)) := by
  obtain ⟨_, hw⟩ := fluid.width
  rw [paintVista_record_sum dec]
  exact Hull.sum fun e _ =>
    simple (hI e) (hU e) (fun b => (hw _ (hI e) b).lifts) (good _ (hU e))

omit [LinearOrder α] in
theorem lifted_sum
    (hI : ∀ e, Hull.Good (I e))
    (hU : ∀ e b, Clock.LiftsSeq
      (fun k (x : Site ι ρ) => U e (b, x.2.1) x.1 k x.2.2))
    (dec : ∀ b θ k z, CartInt k → R b θ k z =
      ∑ e, (I e).slice b z * U e b θ k z.1) :
    Lifted a R := by
  intro b
  let T := Clock (ι a) × (Clocks ι × Screen ρ)
  let D : Set T := Prod.fst ⁻¹' Clock.lattice _
  let f (e) (x : T) :=
    I e b x.2.2 * U e (b, x.2.2.1) x.2.1 x.1 x.2.2.2.1
  have hi : LiftsOn (fun x => x) D := .id
  have hf (e) : LiftsOn (f e) D :=
    ((hI e b).comp hi.snd.snd (mapsTo_univ _ _)).mul
      ((hU e b).comp
        (hi.fst.pair (hi.snd.fst.pair (hi.snd.snd.fst.pair hi.snd.snd.snd.fst)))
        (fun _ hx => hx))
  exact (LiftsOn.sum (s := Finset.univ) (fun e _ => hf e)).congr
    (fun x hx => (dec (b, x.2.2.1) x.2.1 x.1 x.2.2.2 hx).symm)

omit [LinearOrder α] in
theorem Lifted.eval (h : Lifted a R) (b θ z) :
    LiftsOn (fun k => R b θ k z) (Clock.lattice _) :=
  (h b.1).comp (LiftsOn.id.pair (.const (θ, b.2, z))) (fun _ hk => hk)

end

end Scope

/-! ### Simple tensor inputs -/

section

variable {β α ρ : Type} {ι : α → Type} [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable {A : Ether β ρ} {P : Sheet β ι ρ → Prop} {Ω : Panel β ρ → Port}

omit [Finite ρ] in
theorem Ether.Fluid.good (h : A.Fluid) {c} (hc : A c) :
    Hull.Good c :=
  let ⟨_, hw⟩ := h.width
  fun b => (hw _ hc b).lifts

variable [LucidTheory]

theorem weave.record_mem (fluid : A.Fluid) {g}
    (hg : P g) (h : Hull.Good g) : weave A P (record g) := by
  have k := simple fluid.one hg (fluid.good fluid.one) h
  change weave A P (1 * record g) at k
  rwa [one_mul] at k

theorem weave.showOn_mem (fluid : A.Fluid) (one : P 1) {c}
    (hc : A c) : weave A P c.showOn := by
  have k := simple hc one (fluid.good hc) (fun _ => .const 1)
  change weave A P (c.showOn * 1) at k
  rwa [mul_one] at k

variable {f : Panel β ρ → GO ι}

theorem tint.of_record (fluid : A.Fluid) {g}
    (hg : P g) (h : Hull.Good g)
    (e : ∀ b θ z, f b (θ, z) = g.slice b (θ, z.1))
    {p : ℝ} (hp : ∀ b, Above (Ω b) p (f b)) :
    tint A P Ω f := by
  apply tint.of_weave _ hp
  have eq : Vista.gather f = record g :=
    funext fun b => funext fun x => e (b, x.2.1) x.1 x.2.2
  exact eq.symm ▸ weave.record_mem fluid hg h

theorem tint.of_backdrop (fluid : A.Fluid) (one : P 1) {c}
    (hc : A c)
    (e : ∀ b θ z, f b (θ, z) = c.slice b z)
    {p : ℝ} (hp : ∀ b, Above (Ω b) p (f b)) :
    tint A P Ω f := by
  apply tint.of_weave _ hp
  have eq : Vista.gather f = c.showOn :=
    funext fun b => funext fun x => e (b, x.2.1) x.1 x.2.2
  exact eq.symm ▸ weave.showOn_mem fluid one hc

end

/-! ### Target tools -/

/-- Real part of the velocity. -/
def vReal (Q : OH) (z : Phase 4) : Phase 4 :=
  (fun i => (OpticK.dp Q z i).re, fun i => -(OpticK.dx Q z i).re)

/-- Imaginary part of the velocity. -/
def vImag (Q : OH) (z : Phase 4) : Phase 4 :=
  (fun i => (OpticK.dp Q z i).im, fun i => -(OpticK.dx Q z i).im)

private theorem real_imag (x y : KC) :
    x * y = x.re • y + KC.I * (x.im • y) := by
  rw [KC.smul_def, KC.smul_def, ← mul_assoc, mul_comm KC.I, ← add_mul, KC.re_add_im]

theorem atX_eq (Q : OH) (z : Phase 4) (L : Phase 4 →ₗ[K] KC) :
    atX Q z L = L (vReal Q z) + KC.I * L (vImag Q z) := by
  rw [OpticK.map_eq_xp L (vReal Q z), OpticK.map_eq_xp L (vImag Q z),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [vReal, vImag, neg_smul, ← sub_eq_add_neg]
  rw [real_imag (OpticK.dp Q z i), real_imag (OpticK.dx Q z i), mul_sub,
    add_sub_add_comm]

namespace Scope.Target

variable {T : Set Probe} {Ω : Port} {z : Phase 4} {r : KC} {Q : OH} {ε : ℝ}

/-- Alignment by combining probes. -/
theorem of_span {E : Type} [Fintype E] (p : E → Probe) (a : E → KC)
    (nr : r ≠ 0)
    (hp : ∀ e, p e ∈ T) (hv : ∀ e, (p e).Valid Ω z)
    (ha : ∀ e, Price ε (a e))
    (span : ∀ L : Phase 4 →ₗ[K] KC,
      ∑ e, a e * L (p e).dir = r * atX Q z L)
    (rate : Price ε (1 + ∑ e, a e * (p e).rate)) :
    Target T Ω z r Q ε where
  ne := nr
  estimate q c L hc h := by
    have he : Price (ε + q) (∑ e, a e * (L (p e).dir + (p e).rate * c)) :=
      Price.sum (fun e _ => (ha e).mul (h _ (hp e) (hv e)))
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, span, ← Finset.sum_mul] at he
    rw [add_comm q ε]
    simpa only [add_mul, one_mul, add_sub_add_right_eq_sub] using
      (rate.mul hc).sub he

end Scope.Target

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid
