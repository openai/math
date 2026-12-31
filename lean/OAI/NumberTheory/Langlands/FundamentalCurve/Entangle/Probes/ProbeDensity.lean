module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ProbeLimit
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Approximation of probes by integer probes, retaining a fixed deck. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open Filter Topology

namespace Probes

variable {ι I K : Type}

/-- Integer coordinates. -/
def Integral (X : Probes ι I) :=
  ∀ i, ∃ v : ι → ℤ, X.col i = fun j => (v j : ℝ)

/-- An integer family containing a fixed deck of integer probes. -/
structure Carries (X : Probes ι I) (Z : Probes ι K) : Prop where
  integral : X.Integral
  contains (k : K) : ∃ i, X.block i = Z.block k ∧ X.col i = Z.col k

variable (X : Probes ι I) (Z : Probes ι K)

def raster (s : ℝ) : Probes ι I where
  block := X.block
  col i j := (⌊s * X.col i j⌋ : ℤ)

lemma raster_integral (s) : (X.raster s).Integral :=
  fun i => ⟨fun j => ⌊s * X.col i j⌋, rfl⟩

def augment (s : ℝ) := (X.raster s).sum Z

lemma augment_carries (hZ : Z.Integral) (s) : (X.augment Z s).Carries Z where
  integral := by
    rintro (i|k)
    · exact X.raster_integral s i
    · exact hZ k
  contains k := ⟨.inr k,rfl,rfl⟩

private lemma raster_lim (x : ℝ) :
    Tendsto (fun s : ℝ => s⁻¹ * (⌊s*x⌋ : ℝ)) atTop (𝓝 x) := by
  have hlo : Tendsto (fun s : ℝ => x - s⁻¹) atTop (𝓝 x) := by
    simpa using tendsto_inv_atTop_zero.const_sub x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    apply (le_inv_mul_iff₀ hs).mpr
    rw [mul_sub, mul_inv_cancel₀ hs.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact (inv_mul_le_iff₀ hs).mpr (Int.floor_le _)

lemma augment_conv :
    Conv atTop (fun s => (X.augment Z s).scale s⁻¹) (X.sum (Z.scale 0)) where
  block _ := rfl
  col := by
    apply tendsto_pi_nhds.mpr
    rintro (i|k)
    · exact tendsto_pi_nhds.mpr fun j => raster_lim _
    · exact tendsto_inv_atTop_zero.smul (tendsto_const_nhds (x:=Z.col k))

variable [Fintype ι] [Fintype I] [Fintype K]

lemma eventually_augment_pd (hx : X.test ∈ interior (tests ι)) :
    ∀ᶠ s in atTop, (X.augment Z s).test ∈ interior (tests ι) := by
  have ht := (X.augment_conv Z).test
  have h : (X.sum (Z.scale 0)).test ∈ interior (tests ι) := by simpa
  filter_upwards [eventually_gt_atTop 0, ht.eventually (isOpen_interior.mem_nhds h)] with s hs hpd
  have := (tests_cone ι).smul_int (pow_pos hs 2) hpd
  rwa [scale_test, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_smul] at this

private lemma open_subset_convex_of_dense {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {s t : Set V} (hs : IsOpen s) (ht : Convex ℝ t)
    (h : s ⊆ closure t) : s ⊆ t := by
  intro x hx
  have hn : (interior t).Nonempty := by
    rw [ht.interior_nonempty_iff_affineSpan_eq_top]
    apply top_unique
    rw [←hs.affineSpan_eq_top ⟨x,hx⟩, affineSpan_le]
    exact h.trans (closure_minimal (subset_affineSpan ..)
      (AffineSubspace.closed_of_finiteDimensional _))
  have h' := interior_maximal h hs
  rw [ht.interior_closure_eq_interior_of_nonempty_interior hn] at h'
  exact interior_subset (h' hx)

lemma sym_pd {M N : Test ι} (he : sym M = sym N)
    (hm : M ∈ interior (tests ι)) : N ∈ interior (tests ι) := by
  rwa [interior_iff_posDef,←he, ←interior_iff_posDef]

lemma pd_induction (hZ : Z.Integral) (P : Test ι → Prop)
    (hadd : ∀ {x y}, P x → P y → P (x+y))
    (hsmul : ∀ {a : ℝ}, 0 < a → ∀ {x}, P x → P (a • x))
    (hsym : ∀ {x y}, sym x = sym y → P x → P y)
    (hb : ∀ {J : Type} [Fintype J] (Y : Probes ι J), Y.Carries Z →
      Y.test ∈ interior (tests ι) → P Y.test) :
    interior (tests ι) ⊆ {x | P x} := by
  apply open_subset_convex_of_dense isOpen_interior
  · intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl|ha
    · simpa [show b = 1 by simpa using hab]
    rcases hb.eq_or_lt with rfl|hb
    · simpa [show a = 1 by simpa using hab]
    exact hadd (hsmul ha hx) (hsmul hb hy)
  · intro M hm
    obtain ⟨X,he⟩ := exists_eq (interior_subset hm)
    have hx : X.test ∈ interior (tests ι) := sym_pd (by rw [he,sym_sym]) hm
    have ht : Tendsto (fun s => ((X.augment Z s).scale s⁻¹).test + (M - sym M))
        atTop (𝓝 M) := by
      have h := (X.augment_conv Z).test
      rw [sum_test,scale_test, he] at h
      simpa using h.add_const (M - sym M)
    apply mem_closure_of_tendsto ht
    filter_upwards [X.eventually_augment_pd Z hx,eventually_gt_atTop 0] with s hp hs
    rw [scale_test]
    refine hsym ?_ (hsmul (pow_pos (inv_pos.mpr hs) 2)
      (hb _ (X.augment_carries Z hZ s) hp))
    simp
