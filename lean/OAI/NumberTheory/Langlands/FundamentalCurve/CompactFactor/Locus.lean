module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Output
public import OAI.NumberTheory.Langlands.PoissonPush

/-!
# Finite-place density data and tests at a level
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve.CompactFactor

open LocalLaw _root_.MeasureTheory Set Topology Function

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

/-- A choice of quotient. -/
structure Factor (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] where
  G : Type
  [group : Group G]
  [topology : TopologicalSpace G]
  [itg : IsTopologicalGroup G]
  [sep : T2Space G]
  σ : SU2 →ₜ* G
  q : D →ₜ* G
  surj : Surjective σ
  ker_surj : ∀ g, ∃ d ∈ kerTime D, q d = g

attribute [instance] Factor.group Factor.topology Factor.itg Factor.sep

def Saturated (N : Subgroup D) (s : Set D) :=
  ∀ n ∈ N, ∀ x ∈ s, n * x ∈ s

def slice (t : ℝ) : Set D := {x | time x = t}

lemma compact_slice (t : ℝ) : IsCompact (slice (D := D) t) :=
  isProperMap_time.isCompact_preimage isCompact_singleton

def param (t : ℝ) := Real.exp (-t / 2)
lemma param_mem {t : ℝ} (ht : 0 < t) : param t ∈ Ioo 0 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩


namespace Factor

variable (F : Factor D)

def val (t : ℝ) (x : D) := SU2.poissonPush F.σ (param t) (F.q x)
def peak (t : ℝ) := SU2.poissonPush F.σ (param t) 1
def dens (t : ℝ) : Measure D :=
  vol.withDensity (fun x => ENNReal.ofReal (F.val t x))

structure Law : Prop where
  lower (t : ℝ) (ht : 0 ≤ t) (s : Set D) (hs : MeasurableSet s) (hsub : s ⊆ slice t)
    (hoff : 1 ∉ s) : F.dens t s ≤ lam s
  upper (t : ℝ) (ht : 0 ≤ t) (s : Set D) (hs : MeasurableSet s) (hsub : s ⊆ slice t)
    (hoff : t = 0 → ∀ x ∈ s, F.q x ≠ 1) : lam s ≤ F.dens t s

structure LawAt (N : Subgroup D) : Prop where
  kill (n) (hn : n ∈ N) : F.q n = 1
  lower (t : ℝ) (ht : 0 ≤ t) (s : Set D) (hs : IsOpen s) (hsat : Saturated N s)
    (hsub : s ⊆ slice t) (hoff : 1 ∉ s) : F.dens t s ≤ lam s
  upper (t : ℝ) (ht : 0 ≤ t) (s : Set D) (hs : IsOpen s) (hsat : Saturated N s)
    (hsub : s ⊆ slice t) (hoff : t = 0 → ∀ x ∈ s, F.q x ≠ 1) :
    lam s ≤ F.dens t s

lemma measurable (t) : Measurable (F.val t) := by
  borelize F.G
  exact (SU2.measurable_poissonPush F.surj _).comp (map_continuous F.q).measurable

lemma nonneg (t x) : 0 ≤ F.val t x :=
  SU2.poissonPush_nonneg _ (Real.exp_pos _).le _

lemma density_apply {t} {s : Set D} (hs : MeasurableSet s) :
    F.dens t s = ∫⁻ x in s, ENNReal.ofReal (F.val t x) ∂vol :=
  withDensity_apply _ hs

lemma val_eq {t x} (h : F.q x = 1) : F.val t x = F.peak t := by
  rw [val, peak, h]

lemma peak_attained {t} (h : (slice (D := D) t).Nonempty) :
    ∃ x ∈ slice t, F.q x = 1 := by
  obtain ⟨x,hx : time x = t⟩ := h
  obtain ⟨y,hy,hq⟩ := F.ker_surj (F.q x)⁻¹
  exact ⟨y*x, show time _ = _ by rw [time_mul,(mem_kerTime _).mp hy,hx,zero_add],
    by rw [map_mul,hq,inv_mul_cancel]⟩

lemma val_mul {t n x} (h : F.q n = 1) : F.val t (n*x) = F.val t x := by
  simp [val,h]

variable {t : ℝ} (ht : 0 < t)
include ht

lemma continuous : Continuous (F.val t) :=
  (SU2.continuous_poissonPush F.surj (param_mem ht)).comp (map_continuous F.q)

lemma peak_lt {x} (h : F.q x ≠ 1) : F.val t x < F.peak t :=
  SU2.poissonPush_peak F.surj (param_mem ht) h

lemma peak_le (x) : F.val t x ≤ F.peak t := by
  classical
  exact if h : F.q x = 1 then (F.val_eq h).le else (F.peak_lt ht h).le

variable {F} {N : Subgroup D}

lemma LawAt.integral (h : F.LawAt N) {s : Set D} (hs : IsOpen s) (hsat : Saturated N s)
    (hsub : s ⊆ slice t) : ∫ x in s, F.val t x ∂vol = (lam s).toReal := by
  have hl := h.lower t ht.le s hs hsat hsub (fun he => ht.ne (time_one.symm.trans (hsub he)))
  have hu := h.upper t ht.le s hs hsat hsub (fun he => (ht.ne' he).elim)
  rw [hu.antisymm hl, F.density_apply hs.measurableSet]
  exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (F.nonneg t))
    (F.continuous ht).aestronglyMeasurable

end OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Factor
