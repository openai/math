module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Mod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Buying residue records on an octave
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open Filter MeasureTheory Reading
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N : Type}
variable {w : Window p N} {L : Type} [Finite L] [Nonempty L] {s : w.State L} {x : L → X}
variable {a : Apt N} {t : ℝ} {v : Plane}
local notation "R" => AinfC p

structure Octave (p : ℕ) where
  u : Plane
  r : ℝ
  hu : u ≠ 0
  hr : 0 < r

def Octave.band (o : Octave p) := slab o.u o.r (p*o.r)

def Octave.μ (o : Octave p) := (Λ Plane).restrict o.band

def Octave.ask (o : Octave p) (v : Plane) := o.band.indicator (⟪v, ·⟫)

def target (v q : Plane) := ENNReal.ofReal ⟪v,q⟫

@[fun_prop] lemma measurable_target (v : Plane) : Measurable (target v) := by
  unfold target; fun_prop

def loss (o : Octave p) (v : Plane) (g : Plane → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q, target v q - g q ∂o.μ

variable (o : Octave p)

section
omit [Fact p.Prime]

namespace Octave

lemma ne {q} (hq : q ∈ o.band) : q ≠ 0 := by
  have := o.hr.trans hq.1
  rintro rfl; simp at this

lemma depth (v) : IsDepth (o.ask v) :=
  (IsDepth.of_continuous (by fun_prop)).indicator isOpen_slab

lemma inner (v) : Integrable (⟪v, ·⟫) o.μ :=
  integrableOn_inner_slab o.hu o.hr v

lemma target_finite (v) : (∫⁻ q, target v q ∂o.μ) ≠ ∞ :=
  (o.inner v).lintegral_lt_top.ne

lemma int (v) : Integrable (fun q => (o.ask v q)⁺) (Λ Plane) :=
  ((integrable_indicator_iff measurableSet_slab).mpr (o.inner v)).pos_part

lemma ae : ∀ᵐ q ∂o.μ, q ∈ o.band := ae_restrict_mem measurableSet_slab

/-- Pay only on the band. -/
lemma pay {f g : Plane → ℝ≥0∞}
    (on : ∀ q, q ∈ o.band → f q ≤ g q) (off : ∀ q, q ∉ o.band → f q = 0) :
    (∫⁻ q, f q ∂Λ Plane) ≤ ∫⁻ q, g q ∂o.μ := by
  unfold μ
  rw [← lintegral_indicator (show MeasurableSet o.band from measurableSet_slab)]
  apply lintegral_mono
  intro q
  by_cases h : q ∈ o.band
  · simpa [h] using on q h
  simp [off q h]

end Octave

lemma loss_finite (v g) : loss o v g ≠ ∞ :=
  ne_top_of_le_ne_top (o.target_finite v) (lintegral_mono fun _ => tsub_le_self)

lemma loss_anti {g h} (hle : ∀ q, q ∈ o.band → h q ≤ g q) :
    loss o v g ≤ loss o v h :=
  lintegral_mono_ae (o.ae.mono fun q hq => tsub_le_tsub_left (hle q hq) _)

lemma mul_loss {c : ℝ≥0∞} (hc : c ≠ ∞) (v g) :
    c * loss o v g = ∫⁻ q, c * (target v q - g q) ∂o.μ :=
  (lintegral_const_mul' _ _ hc).symm

end

def residueVal (p k : ℕ) (y : X → ℤ) (i : X) := (y i : ZMod (p^k))

def amount (p : ℕ) [Fact p.Prime] (k : ℕ) (y : X → ℤ) : Reading p X :=
  digit k (fun i => y i)

lemma valid_amount (k) (y : X → ℤ) : (amount p k y).Valid := valid_digit ..

variable [Nontrivial N] [VerticalSystem]
variable [TestAPI] [DigitLaws]

lemma residue_held {k} {y : X → ℤ}
    (h : w.Free s (w.pull x (w.test a t (amount p k y) (o.ask v)))) :
    w.Held s (a.atTime t v) (residueVal p k y ∘ x) := by
  have h₁ := w.accepts_test (valid_amount ..) (o.depth v) h
  refine copy_mod h₁.1 o.hu o.hr (.of_forall fun q hq => ?_)
  simpa [Octave.ask, show q ∈ o.band from hq, amount] using h₁.2 q (o.ne hq)

lemma residue_cost (hx : w.Held s (0,t) x) (a v k) (y : X → ℤ) :
    w.gap s (w.record (a.atTime t v) (residueVal p k y ∘ x)) ≤
      k * loss o v ((w.spectrum s).full a t x y) := by
  let cl := w.pull x (w.test a t (amount p k y) (o.ask v))
  refine ((w.held_iff.mp (residue_held o (State.Free.refl _ cl))).gapLim_right s).trans ?_
  refine (w.test_cost hx (valid_amount ..) (o.depth v)
    (w.affordable_of_integrable hx (o.int v))).trans ?_
  rw [mul_loss _ (by simp)]
  apply o.pay
  · intro q hq
    rw [Octave.ask,Set.indicator_of_mem hq, show (amount p k y).weight = k from rfl,
      ENNReal.ofReal_natCast]
    unfold Spectrum.full target amount
    refine mul_le_mul' le_rfl (tsub_le_tsub_left ?_ _)
    exact iInf_le _ k
  · intro q hq; simp [Octave.ask,hq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
