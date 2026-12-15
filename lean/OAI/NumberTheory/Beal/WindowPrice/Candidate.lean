module

public import OAI.NumberTheory.Beal.WindowPrice.Price
public import OAI.NumberTheory.Beal.WindowPrice.Frame
public import OAI.NumberTheory.Beal.WindowPrice.Factors
public import OAI.NumberTheory.Beal.Gauss.LocalModel

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith Mean

variable {K : Type} [Field K]

namespace TestPrice
variable {ι : Type*} (p : Mean ι) (b : ι → TestPrice K)

def mean : TestPrice K where
  cost t := p (fun i => (b i).cost t)

private lemma Aff.mean_eq {f : TestPrice K → ℝ} (hf : Aff f) :
    f (mean p b) = p (fun i => f (b i)) := by
  induction hf with
  | const => simp
  | cost => rfl
  | add _ _ h1 h2 => simp only [Mean.add, h1, h2]
  | const_mul _ _ h => simp only [Mean.mul, h]

variable [pr : Profiles] [NumberField K] {v : FinPlace K} {κ : ℝ} {b}
include pr

lemma cost_bdd (h : ∀ i, (b i).At v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    Bdd (fun i => (b i).cost t) := by
  obtain ⟨c, hc⟩ := t.exists_ub v κ
  refine Bdd.of_interval (b := c) (fun i => (h i).cost_nonneg t) fun i => ?_
  simpa only [(h i).cost_zero, zero_add] using
    (h i).cost_le_of_ub (t := t) (c := c) (t' := 0) (fun L => by simpa only [Test.read_zero] using hc L)

private lemma Aff.bdd {f : TestPrice K → ℝ} (hf : Aff f) (h : ∀ i, (b i).At v κ) :
    Bdd (fun i => f (b i)) := by
  induction hf with
  | const => exact Bdd.const _
  | cost t => exact cost_bdd h t
  | add _ _ h1 h2 => exact h1.add h2
  | const_mul _ _ h => exact h.smul _

lemma mean_transfer (h : ∀ i, (b i).At v κ) : (mean p b).Transfer b := by
  refine ⟨fun hf hg he => ?_⟩
  rw [hf.mean_eq, hg.mean_eq]
  exact p.mono (hf.bdd h) (hg.bdd h) he

lemma mean_at (h : ∀ i, (b i).At v κ) : (mean p b).At v κ :=
  (mean_transfer p h).trans h

end TestPrice

namespace Pool
variable [NumberField K] {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) {κ : ℝ}

/-- Cold lab at given scale. -/
def frozen (g : Factor) : ScaledModel v₀ 0 :=
  (Z.coldLab v₀).scale g.val g.property

/-- Thermal lab at given scale. -/
def scaledWarm (v : FinPlace K) (hk : 0 < κ) (g : Factor) (z : Z.Z v κ) : ScaledModel v κ :=
  (Z.thermalLab hk z).scale g.val g.property

/-- Thermal bill at given scale. -/
def thermal (v : FinPlace K) (hk : 0 < κ) (g : Factor) : TestPrice K :=
  TestPrice.mean (Z.mean v κ) fun z => (scaledWarm Z v hk g z).testPrice

lemma thermal_at [Profiles] (v : FinPlace K) (hk : 0 < κ) (g : Factor) :
    (thermal Z v hk g).At v κ :=
  TestPrice.mean_at _ fun _ => ScaledModel.testPrice_at _

variable [pr : Profiles]

def frame : Frame K where
  C := TestPrice.mean factorMean fun g => (frozen Z v₀ g).testPrice
  W v k := if hk : 0 < k then TestPrice.mean factorMean (thermal Z v hk) else (Z.coldLab v).testPrice
  v₀ := v₀
  ι := Factor
  lab := frozen Z v₀
  ice := TestPrice.mean_transfer _ (fun _ => ScaledModel.testPrice_at _)
  warm v k hk := by rw [dite_eq_left hk]; exact TestPrice.mean_at _ (thermal_at Z v hk)

variable {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A)

/-- product formula gap for a test, before fee. -/
def gap (s : Finset (FinPlace K)) (hk : 0 < κ) (g : Factor) : ℝ :=
  ∑ v ∈ s, v.place.weight * ((frozen Z v₀ g).testPrice.cost t - (thermal Z v hk g).cost t)
    - ((frozen Z v₀ g).testPrice.cost (t.discount κ) - (frozen Z v₀ g).testPrice.cost t)

include pr

lemma gap_bdd (s : Finset (FinPlace K)) (hk : 0 < κ) :
    Bdd (gap Z v₀ t s hk) :=
  (Bdd.sum s _ (fun v _ =>
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t).sub
      (TestPrice.cost_bdd (thermal_at Z v hk) t)).smul v.place.weight)).sub
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) (t.discount κ)).sub
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t))

private lemma C_cost :
    (frame Z v₀).C.cost t = factorMean (fun g => (frozen Z v₀ g).testPrice.cost t) := rfl

private lemma W_cost (v : FinPlace K) (hk : 0 < κ) :
    ((frame Z v₀).W v κ).cost t = factorMean (fun g => (thermal Z v hk g).cost t) := by
  simp [frame, hk, TestPrice.mean]

/-- Criterion on scale-by-scale costs. -/
lemma ok
    (same : t.Taps → ∀ g, (frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t)
    (hom : ∀ {a : ℝ}, 0 < a → ∀ g, (frozen Z v₀ g).testPrice.cost (t.scale a) =
      a * (frozen Z v₀ g).testPrice.cost t)
    (dom : t.Pure → ∀ v {κ} (hk : 0 < κ) g z,
      (scaledWarm Z v hk g z).testPrice.cost t ≤ (frozen Z v₀ g).testPrice.cost t)
    (pf : ∀ s, t.Covered s → ∀ {κ} (hk : 0 < κ),
      factorMean (gap Z v₀ t s hk) ≤ κ * t.fee) :
    (frame Z v₀).OK t where
  same g ht := by
    change (frozen Z v₀ g).testPrice.cost t = _
    simp [C_cost, same ht]
    exact same ht g
  hom ha := by simp only [C_cost, hom ha, Mean.mul]
  dom v _ hk ht := by
    rw [C_cost, W_cost _ _ _ _ hk]
    refine factorMean.mono (TestPrice.cost_bdd (thermal_at Z v hk) t)
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t) fun g => ?_
    exact (Z.mean v _).le_const
      (TestPrice.cost_bdd (fun z => (scaledWarm Z v hk g z).testPrice_at) t) (dom ht v hk g)
  pf hk _ ht := by
    rw [← sub_le_iff_le_add']
    have h := pf _ ht hk
    unfold gap at h
    simpa only [C_cost, W_cost _ _ _ _ hk, Mean.sub, Mean.sum, Mean.mul]
      using h

end Pool
end OAI.NumberTheory.Beal.WindowPrice
