module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Modular
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Sector growth API

Puffy (polynomially bounded) series estimates meet hasty
(rapidly decaying) cusp bounds to make integrable dominators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate


open MeasureTheory Sector

variable {α β : Type*} {S : Set α} {f g : α → ℂ → ℂ} {m n : ℤ}

def thickness (z : ℂ) : ℝ := 1 + ‖z‖

lemma thickness_one (z) : 1 ≤ thickness z := by simp [thickness]
lemma thickness_pos (z) : 0 < thickness z := lt_of_lt_of_le zero_lt_one (thickness_one z)

lemma thickness_le {z : ℂ} (hz : z ∈ wide) : thickness z ≤ 4 * z.im := by
  have := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (pos hz)] at this
  unfold thickness
  linarith [hz.1, hz.2]

structure Snow (S : Set α) (n : ℤ) (f : α → ℂ → ℂ) : Prop where
  meas : ∀ a ∈ S, AEStronglyMeasurable (f a) (volume.restrict wide)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ S, ∀ z ∈ wide, ‖f a z‖ ≤ C * thickness z ^ n

def Puffy (S : Set α) (f : α → ℂ → ℂ) := ∃ n, Snow S n f

def Hasty (S : Set α) (f : α → ℂ → ℂ) := ∀ n, Snow S n f

namespace Snow

lemma mono (h : Snow S m f) (le : m ≤ n) : Snow S n f := by
  obtain ⟨C,p,k⟩ := h.bound
  exact ⟨h.meas,C,p,fun a ha z hz => (k a ha z hz).trans (mul_le_mul_of_nonneg_left
    (zpow_right_mono₀ (thickness_one z) le) p)⟩

lemma congr (h : Snow S n f) (e : ∀ a ∈ S, ∀ z ∈ wide, f a z = g a z) : Snow S n g := by
  obtain ⟨C,p,k⟩ := h.bound
  exact ⟨fun a ha => (h.meas a ha).congr
    ((ae_restrict_mem wide_open.measurableSet).mono (e a ha)), C,p,
    fun a ha z hz => by rw [← e a ha z hz]; exact k a ha z hz⟩

lemma «conj» (h : Snow S n f) : Snow S n (fun a z => conj (f a z)) := by
  obtain ⟨C,p,k⟩ := h.bound
  exact ⟨fun a ha => Complex.continuous_conj.comp_aestronglyMeasurable (h.meas a ha),
    C,p,fun a ha z hz => by simpa using k a ha z hz⟩

lemma add (h : Snow S n f) (k : Snow S n g) : Snow S n (fun a z => f a z + g a z) := by
  obtain ⟨C,p,l⟩ := h.bound
  obtain ⟨D,q,r⟩ := k.bound
  exact ⟨fun a ha => (h.meas a ha).add (k.meas a ha), C+D, add_nonneg p q,
    fun a ha z hz => by
      rw [add_mul]; exact (norm_add_le ..).trans (add_le_add (l a ha z hz) (r a ha z hz))⟩

lemma mul (h : Snow S m f) (k : Snow S n g) : Snow S (m+n) (fun a z => f a z * g a z) := by
  obtain ⟨C,p,l⟩ := h.bound
  obtain ⟨D,q,r⟩ := k.bound
  refine ⟨fun a ha => (h.meas a ha).mul (k.meas a ha), C*D, mul_nonneg p q, fun a ha z hz => ?_⟩
  rw [norm_mul, zpow_add₀ (thickness_pos z).ne', mul_mul_mul_comm C D]
  exact mul_le_mul (l a ha z hz) (r a ha z hz) (norm_nonneg _) ((norm_nonneg _).trans (l a ha z hz))

lemma comp (h : Snow S n f) {T : Set β} (r : β → α) (hr : Set.MapsTo r T S) :
    Snow T n (fun a => f (r a)) := by
  obtain ⟨C,p,l⟩ := h.bound
  exact ⟨fun a ha => h.meas _ (hr ha), C,p,fun a ha => l _ (hr ha)⟩

end Snow

namespace Puffy

lemma congr (h : Puffy S f) (e : ∀ a ∈ S, ∀ z ∈ wide, f a z = g a z) : Puffy S g := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,h.congr e⟩

lemma bounded (C : ℝ)
    (m : ∀ a ∈ S, AEStronglyMeasurable (f a) (volume.restrict wide))
    (h : ∀ a ∈ S, ∀ z ∈ wide, ‖f a z‖ ≤ C) : Puffy S f :=
  ⟨0,m,max 0 C,le_max_left ..,fun a ha z hz => by
    rw [zpow_zero,mul_one]; exact le_max_of_le_right (h a ha z hz)⟩

lemma const (c : ℂ) : Puffy S (fun _ _ => c) :=
  bounded ‖c‖ (fun _ _ => aestronglyMeasurable_const) (fun _ _ _ _ => le_rfl)

lemma mul (h : Puffy S f) (k : Puffy S g) : Puffy S (fun a z => f a z * g a z) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,k⟩ := k
  exact ⟨_,h.mul k⟩

lemma comp (h : Puffy S f) {T : Set β} (r : β → α) (hr : Set.MapsTo r T S) :
    Puffy T (fun a => f (r a)) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,h.comp r hr⟩

lemma inv_im : Puffy S (fun _ z => (z.im : ℂ)⁻¹) :=
  bounded 2 (fun _ _ => (by fun_prop : Measurable _).aestronglyMeasurable)
    (fun _ _ z hz => by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pos hz),
        inv_le_iff_one_le_mul₀ (pos hz)]
      linarith [hz.2])

end Puffy

namespace Hasty

lemma congr (h : Hasty S f) (e : ∀ a ∈ S, ∀ z ∈ wide, f a z = g a z) : Hasty S g :=
  fun n => (h n).congr e

lemma «conj» (h : Hasty S f) : Hasty S (fun a z => conj (f a z)) :=
  fun n => (h n).conj

lemma add (h : Hasty S f) (k : Hasty S g) : Hasty S (fun a z => f a z + g a z) :=
  fun n => (h n).add (k n)

lemma mul (h : Hasty S f) (k : Puffy S g) : Hasty S (fun a z => f a z * g a z) := by
  obtain ⟨m,k⟩ := k
  intro n
  simpa using (h (n-m)).mul k

lemma mul_left (h : Hasty S f) (k : Puffy S g) : Hasty S (fun a z => g a z * f a z) :=
  (h.mul k).congr fun _ _ _ _ => mul_comm ..

lemma comp (h : Hasty S f) {T : Set β} (r : β → α) (hr : Set.MapsTo r T S) :
    Hasty T (fun a => f (r a)) := fun n => (h n).comp r hr

lemma meas (h : Hasty S f) (a) (ha : a ∈ S) :
    AEStronglyMeasurable (f a) (volume.restrict wide) := (h 0).meas a ha

lemma dominator (h : Hasty S f) :
    ∃ g : ℂ → ℝ, Integrable g ∧ ∀ a ∈ S, ∀ z ∈ wide, ‖f a z‖ ≤ g z := by
  obtain ⟨C,_,k⟩ := (h (-3)).bound
  refine ⟨_, Integrable.const_mul ?_ C,k⟩
  simp only [thickness, ← Real.rpow_intCast]
  push_cast
  exact integrable_one_add_norm (by rw [Module.finrank_eq_card_basis Complex.basisOneI]; norm_num)

lemma integrable (h : Hasty S f) (a) (ha : a ∈ S) :
    IntegrableOn (f a) wide := by
  obtain ⟨g,i,k⟩ := h.dominator
  exact i.integrableOn.mono' (h.meas a ha)
    ((ae_restrict_mem wide_open.measurableSet).mono (k a ha))

lemma of_exp {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (m : ∀ a ∈ S, ContinuousOn (f a) wide)
    (k : ∀ a ∈ S, ∀ z ∈ wide, ‖f a z‖ ≤ C * Real.exp (-(b*z.im))) :
    Hasty S f := by
  intro n
  let l := (-n).toNat
  refine Snow.mono (m := -l) ⟨fun a ha =>
    (m a ha).aestronglyMeasurable wide_open.measurableSet, C * (4/b)^l * l.factorial,
    by positivity, fun a ha z hz => (k a ha z hz).trans ?_⟩ (by omega)
  have h := thickness_pos z
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hi := pos hz
  calc
    _ ≤ C * Real.exp (-(b*z.im)) * ((4/b)*(b*z.im))^l := by
      gcongr
      exact (thickness_le hz).trans (by field_simp; exact le_rfl)
    _ = C * (4/b)^l * ((b*z.im)^l / Real.exp (b*z.im)) := by
      rw [Real.exp_neg,mul_pow]; ring
    _ ≤ _ := by
      gcongr
      rw [div_le_iff₀ (by positivity),mul_comm _ (Real.exp _), ← div_le_iff₀ (by positivity)]
      exact Real.pow_div_factorial_le_exp _ (by positivity) _

end Hasty
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
