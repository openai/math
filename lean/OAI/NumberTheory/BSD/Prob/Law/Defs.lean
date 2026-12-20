module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.BSD

@[ext]
structure Law where
  μ : Measure ℝ
  [finite : IsFiniteMeasure μ]
  int : Integrable (fun x => x) μ

namespace Law

attribute [instance] finite

lemma μ_injective : Function.Injective μ :=
  fun _ _ h => Law.ext h

@[simp] lemma μ_inj {m n : Law} : m.μ = n.μ ↔ m = n :=
  μ_injective.eq_iff

def dirac (x : ℝ) : Law :=
  ⟨Measure.dirac x, integrable_dirac (by finiteness)⟩

lemma μ_dirac (x : ℝ) : (dirac x).μ = Measure.dirac x := rfl

/-- Turn the distribution of an integrable random variable into a law.
Measurability is not a separate hypothesis (integrability already includes AE measurability). -/
def of {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Integrable f μ) : Law :=
  ⟨μ.map f, (integrable_map_measure (by fun_prop) hf.aemeasurable).2 hf⟩

lemma μ_of {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Integrable f μ) : (of μ f hf).μ = μ.map f := rfl

instance : Zero Law := ⟨⟨0, by simp⟩⟩
instance : Inhabited Law := ⟨0⟩
instance : One Law := ⟨dirac 0⟩
instance : Add Law := ⟨fun m n => ⟨m.μ + n.μ, m.int.add_measure n.int⟩⟩
instance : SMul ℝ≥0 Law := ⟨fun c m => ⟨c • m.μ, m.int.smul_measure_nnreal⟩⟩

instance : Mul Law :=
  ⟨fun m n => of (m.μ.prod n.μ) (fun p => p.1 + p.2)
    ((m.int.comp_fst _).add (n.int.comp_snd _))⟩

@[simp] lemma dirac_zero : dirac 0 = 1 := rfl
@[simp] lemma μ_zero : (0 : Law).μ = 0 := rfl
lemma μ_one : (1 : Law).μ = Measure.dirac 0 := rfl
lemma μ_add (m n : Law) : (m+n).μ = m.μ + n.μ := rfl
lemma μ_mul (m n : Law) : (m*n).μ = m.μ ∗ n.μ := rfl
lemma μ_smul (c : ℝ≥0) (m : Law) : (c • m).μ = c • m.μ := rfl

instance : CommSemiring Law where
  nsmul := nsmulRec
  zero_add m := μ_injective (zero_add m.μ)
  add_zero m := μ_injective (add_zero m.μ)
  add_assoc m n l := μ_injective (add_assoc m.μ n.μ l.μ)
  add_comm m n := μ_injective (add_comm m.μ n.μ)
  mul_assoc m n l := μ_injective (Measure.conv_assoc m.μ n.μ l.μ)
  mul_comm m n := μ_injective (Measure.conv_comm m.μ n.μ)
  zero_mul m := μ_injective (Measure.zero_conv m.μ)
  mul_zero m := μ_injective (Measure.conv_zero m.μ)
  one_mul m := μ_injective (Measure.dirac_zero_conv m.μ)
  mul_one m := μ_injective (Measure.conv_dirac_zero m.μ)
  left_distrib m n l := μ_injective (Measure.conv_add m.μ n.μ l.μ)
  right_distrib m n l := μ_injective (Measure.add_conv m.μ n.μ l.μ)

instance : Module ℝ≥0 Law :=
  Function.Injective.module ℝ≥0
    (⟨⟨μ, rfl⟩, μ_add⟩ : Law →+ Measure ℝ)
    μ_injective μ_smul

instance : Algebra ℝ≥0 Law :=
  have h (c : ℝ≥0) (m n : Law) : (c • m) * n = c • (m*n) :=
    μ_injective (Measure.conv_smul_left m.μ n.μ c)
  Algebra.ofModule h (fun _ _ _ => by rw [mul_comm, h, mul_comm])

instance : PartialOrder Law := PartialOrder.lift μ μ_injective

lemma μ_le {m n : Law} : m.μ ≤ n.μ ↔ m ≤ n := .rfl

lemma nonneg (m : Law) : 0 ≤ m := bot_le (α := Measure ℝ)

def restrict (m : Law) (s : Set ℝ) : Law := ⟨m.μ.restrict s, m.int.restrict⟩

def shift (m : Law) (a : ℝ) : Law := m * dirac a

def scale (m : Law) (a : ℝ) : Law := of m.μ (fun x => a*x) (m.int.const_mul a)

def rev (m : Law) : Law := m.scale (-1)

def amp (m : Law) (c : ℝ) : Law := c.toNNReal • m

def mass (m : Law) : ℝ := m.μ.real univ

def normed (m : Law) : Law := m.amp m.mass⁻¹

def mean (m : Law) : ℝ := ∫ x, x ∂m.μ

def absMean (m : Law) : ℝ := ∫ x, |x| ∂m.μ

def call (m : Law) (s : ℝ) : ℝ := ∫ x, max (x-s) 0 ∂m.μ

def put (m : Law) (s : ℝ) : ℝ := ∫ x, max (s-x) 0 ∂m.μ

def tail (m : Law) (s : ℝ) : ℝ := m.μ.real (Ioi s)

def tail' (m : Law) (s : ℝ) : ℝ := m.μ.real (Ici s)

def Sq (m : Law) : Prop := Integrable (fun x => x^2) m.μ

def second (m : Law) : ℝ := ∫ x, x^2 ∂m.μ

def Upper (m : Law) (b : ℝ) : Prop := ∀ᵐ x ∂m.μ, x ≤ b

def Lower (m : Law) (b : ℝ) : Prop := ∀ᵐ x ∂m.μ, b ≤ x

lemma μ_restrict (m : Law) (s : Set ℝ) : (m.restrict s).μ = m.μ.restrict s := rfl

lemma μ_shift (m : Law) (a : ℝ) : (m.shift a).μ = m.μ.map (fun x => x+a) :=
  Measure.conv_dirac ..

lemma μ_scale (m : Law) (a : ℝ) : (m.scale a).μ = m.μ.map (fun x => a*x) := rfl

lemma μ_rev (m : Law) : m.rev.μ = m.μ.map (fun x => -x) := by simp [rev, μ_scale]

lemma μ_amp (m : Law) (c : ℝ) : (m.amp c).μ = c.toNNReal • m.μ := rfl

lemma call_int (m : Law) (s : ℝ) : Integrable (fun x => max (x-s) 0) m.μ :=
  (m.int.sub (integrable_const s)).sup (integrable_const _)

lemma put_int (m : Law) (s : ℝ) : Integrable (fun x => max (s-x) 0) m.μ :=
  ((integrable_const s).sub m.int).sup (integrable_const _)

@[simp] lemma mass_nonneg (m : Law) : 0 ≤ m.mass := measureReal_nonneg

@[simp] lemma call_nonneg (m : Law) (s : ℝ) : 0 ≤ m.call s :=
  integral_nonneg fun _ => le_max_right ..

@[simp] lemma put_nonneg (m : Law) (s : ℝ) : 0 ≤ m.put s :=
  integral_nonneg fun _ => le_max_right ..

/-- Topology of weak convergence plus convergence of absolute first moments,
implemented via convergence of the strike transforms, mass and mean. -/
instance : TopologicalSpace Law :=
  TopologicalSpace.induced (fun m : Law => (m.mass,m.mean,m.call)) inferInstance

/-- Ultimate uniform integrability with bounded masses. For an ultrafilter, equivalent
to existence of a limit law. -/
def UI {ι : Type*} (l : Filter ι) (m : ι → Law) : Prop :=
  (∃ C : ℝ, ∀ᶠ i in l, (m i).mass ≤ C) ∧
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ᶠ i in l, (m i).call T + (m i).put (-T) ≤ ε

lemma dirac_add (a b : ℝ) : dirac (a+b) = dirac a * dirac b :=
  μ_injective (Measure.dirac_conv_dirac ..).symm

end BSD.Law
