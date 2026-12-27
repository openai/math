module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Law
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
open MeasureTheory ProbabilityTheory Set
open scoped Pointwise

abbrev Sample := ℕ → Bool

/-- A random place-depth system and random measure system with prescribed means. -/
structure Casting where
  P : Measure Sample
  prob : IsProbabilityMeasure P
  e (F : Level) (w : Place F) : Sample → ℝ
  xi (F : Level) : Kernel Sample F.Time
  e_nonneg (F w ω) : 0 ≤ e F w ω
  e_measurable (F w) : Measurable (e F w)
  e_integrable (F w) : Integrable (e F w) P
  e_mean (F w) : ∫ ω, e F w ω ∂P = F.mass w
  e_disjoint {F v w} (h : v ≠ w) (ω) : e F v ω ⊓ e F w ω = 0
  e_below {F L : Level} (h : F ≤ L) (w : Place F) (ω) :
    e F w ω = ∑ᶠ v ∈ {v | Level.below h v = w}, e L v ω
  xi_finite {F} (ω) {I : Set F.Time} : Good I → xi F ω I < ⊤
  xi_one (F ω) : xi F ω {1} = 0
  mean (F) : xi F ∘ₘ P = gammaTotal F

attribute [instance] Casting.prob

namespace Casting
variable (C : Casting)

def event (F : Level) (w : Place F) : Set Sample := {ω | 0 < C.e F w ω}

/-- Agreement of displacements on the identity color. -/
def OnLine (F : Level) (w : Place F) (ω : Sample) (a : ℝ) : Prop :=
  (C.xi F ω).restrict {x | x.g = 1} =
    ENNReal.ofReal a • (gamma F w).restrict {x | x.g = 1}

/-- The local-shift law to be proved. -/
def Literal : Prop :=
  ∀ F : Level, ∀ᵐ ω ∂C.P,
    C.xi F ω = Measure.sum fun w => ENNReal.ofReal (C.e F w ω) • gamma F w

/-- Invariance under conjugation relative to the lower level. -/
def Grouped {F L : Level} (h : F ≤ L) (J : Set L.Time) : Prop :=
  ∀ k, Level.restr h k = 1 → ∀ x ∈ J, (⟨x.t, k * x.g * k⁻¹⟩ : L.Time) ∈ J

/-- Inputs to rigidity. -/
structure Law : Prop where
  project {F L : Level} (h : F ≤ L) :
    ∀ᵐ ω ∂C.P, ∀ I, MeasurableSet I → 1 ∉ I →
      C.xi L ω ((Level.restrTime h) ⁻¹' I) = C.xi F ω I
  support (F : Level) (w : Place F) :
    ∀ᵐ ω ∂C.P, ω ∈ C.event F w → ∀ᵐ x ∂(C.xi F ω), x.g • w = w
  inversion (F : Level) :
    ∀ᵐ ω ∂C.P, (C.xi F ω).map (·⁻¹) =
      (C.xi F ω).withDensity fun x => ENNReal.ofReal x⁻¹.R
  compose {F : Level} (I J : Set F.Time) (r : ℝ) :
    Good I → Good J → Good (I * J) → Disjoint I (I * J) →
    0 < r → (∀ x ∈ I, r ≤ x.R) →
    ∀ᵐ ω ∂C.P,
      min ((C.xi F ω).real I) (r * (C.xi F ω).real J) ≤ (C.xi F ω).real (I * J)
  pressure (F : Level) (w : Place F) (c : Sample → ℝ) :
    0 ≤ c → Measurable c → Integrable c C.P →
    (∀ᵐ ω ∂C.P, ω ∈ C.event F w → C.OnLine F w ω (c ω)) →
    ∀ᵐ ω ∂C.P, C.e F w ω ≤ c ω
  pressure_zero {F L : Level} (h : F ≤ L) (v : FPlace F) (J : Set L.Time) (s : Set Sample) :
    let w := Place.finite v
    Good J → (∀ x ∈ J, x.t = 0) → Grouped h J → MeasurableSet s →
    (∀ᵐ ω ∂C.P, ω ∈ s → C.OnLine F w ω (C.e F w ω)) →
    ∀ᵐ ω ∂C.P, ω ∈ s →
      (C.xi L ω).real J ≤ (gammaTotal L).real J / F.mass w * C.e F w ω

end Casting

/-- Depth data to represent. -/
structure Scores (E : Type*) [CostSpace E] where
  D (F : Level) : Lp ℝ 1 (gammaTotal F) →L[ℝ] E
  coin (F : Level) (w : Place F) : E
  D_mono (F) : Monotone (D F)
  D_cost (F f) : cost (D F f) = ∫ x, f x ∂gammaTotal F
  coin_nonneg (F w) : 0 ≤ coin F w
  coin_cost (F w) : cost (coin F w) = F.mass w
  coin_disjoint {F v w} (h : v ≠ w) : coin F v ⊓ coin F w = 0
  coin_below {F L : Level} (h : F ≤ L) (w : Place F) :
    coin F w = ∑ᶠ v ∈ {v | Level.below h v = w}, coin L v

namespace Casting
variable (C : Casting)

lemma measurable_event (F w) : MeasurableSet (C.event F w) :=
  measurableSet_lt measurable_const (C.e_measurable F w)

lemma lintegral_xi (F) {I : Set F.Time} (hI : MeasurableSet I) :
    ∫⁻ ω, C.xi F ω I ∂C.P = gammaTotal F I := by
  rw [← C.mean F]
  exact (Measure.bind_apply hI (C.xi F).aemeasurable).symm

variable {F : Level} {g : F.Time → ℝ}

lemma ae_integrable (hg : Integrable g (gammaTotal F)) :
    ∀ᵐ ω ∂C.P, Integrable g (C.xi F ω) := by
  rw [← C.mean F] at hg
  exact Measure.ae_integrable_of_integrable_comp hg

lemma integrable_xi (hg : Integrable g (gammaTotal F)) :
    Integrable (fun ω => ∫ x, g x ∂C.xi F ω) C.P := by
  rw [← C.mean F, Measure.comp_eq_comp_const_apply] at hg
  exact hg.integral_comp

lemma integral_xi (hg : Integrable g (gammaTotal F)) :
    ∫ ω, ∫ x, g x ∂C.xi F ω ∂C.P = ∫ x, g x ∂gammaTotal F := by
  rw [← C.mean F, Measure.comp_eq_comp_const_apply] at hg ⊢
  exact (Kernel.integral_comp hg).symm

end Casting

variable {E : Type*} [CostSpace E]

/-- A lattice-isometric realization inside depth space. -/
structure Record (S : Scores E) (C : Casting) where
  read : Lp ℝ 1 C.P →ₗᵢ[ℝ] E
  read_pos (f) : read f⁺ = (read f)⁺
  read_cost (f) : cost (read f) = ∫ ω, f ω ∂C.P
  read_e (F w) : read ((C.e_integrable F w).toL1 _) = S.coin F w
  read_xi {F : Level} {g : F.Time → ℝ} (hg : Integrable g (gammaTotal F)) :
    read ((C.integrable_xi hg).toL1 _) = S.D F (hg.toL1 _)

namespace Record
variable {S : Scores E} {C : Casting} (R : Record S C)

lemma read_nonneg_iff {f} : 0 ≤ R.read f ↔ 0 ≤ f := by
  rw [← posPart_eq_self, ← R.read_pos, R.read.injective.eq_iff, posPart_eq_self]

lemma read_le_iff {f g} : R.read f ≤ R.read g ↔ f ≤ g := by
  rw [← sub_nonneg, ← map_sub, read_nonneg_iff, sub_nonneg]

lemma read_inf (f g) : R.read (f ⊓ g) = R.read f ⊓ R.read g := by
  rw [inf_eq_sub_posPart_sub, map_sub, R.read_pos, map_sub, inf_eq_sub_posPart_sub (R.read f)]

end Record

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
