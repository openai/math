module

public import OAI.Optimization.Langlands.AffineElim
public import OAI.NumberTheory.Langlands.AffineEnd
import Mathlib.Analysis.Convex.Combination

/-!
# Finite certificates for infimal convolutions

Product readings, convex clause step of Paper VII W1. We use Fourier-Motzkin
with certificates; this also provides convex hull membership directly.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Bose

open Optimization.Langlands

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

/-- Total fee of an endpoint tuple. -/
private def price (p : ι → AffineEnd E) : (ι → E) →ᵃ[ℝ] ℝ where
  toFun v := ∑ i, aff (p i) (v i)
  linear := ∑ i, (affMap (p i)).linear.comp (LinearMap.proj i)
  map_vadd' x y := by
    simp only [vadd_eq_add, LinearMap.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (affMap (p i)).map_vadd _ _

private theorem price_apply (p : ι → AffineEnd E) (v : ι → E) :
    price p v = ∑ i, aff (p i) (v i) := rfl

private def total : (ι → AffineEnd E) →ₗ[ℝ] ((ι → E) →ᵃ[ℝ] ℝ) where
  toFun := price
  map_add' p q := by
    ext v
    simp only [AffineMap.coe_add, Pi.add_apply, price_apply, aff_add, Finset.sum_add_distrib]
  map_smul' c p := by
    ext v
    simp only [AffineMap.coe_smul, Pi.smul_apply, price_apply, aff_smul, Finset.mul_sum,
      smul_eq_mul, RingHom.id_apply]

private def addAll : (ι → E) →ₗ[ℝ] E where
  toFun v := ∑ i, v i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]

private theorem addAll_single [DecidableEq ι] (i : ι) (x : E) :
    addAll (Pi.single i x) = x := by
  change ∑ j, (Pi.single i x : ι → E) j = x
  simp [Pi.single_apply]

private theorem slopes_eq {p : ι → AffineEnd E}
    (h : ∀ v ∈ (LinearMap.ker addAll), (total p).linear v = 0) (i j : ι) :
    (p i).1 = (p j).1 := by
  classical
  apply ext_inner_right ℝ
  intro x
  have hs (i) : (total p).linear (Pi.single i x) = ⟪(p i).1, x⟫ := by
    change (∑ j, (affMap (p j)).linear.comp (LinearMap.proj j)) (Pi.single i x) = _
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, affMap_linear]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · exact fun _ _ ne => by rw [Pi.single_eq_of_ne ne, inner_zero_right]
    · simp
  rw [← hs, ← hs, ← sub_eq_zero, ← map_sub]
  apply h
  rw [LinearMap.mem_ker, map_sub, addAll_single, addAll_single, sub_self]

public theorem aff_sum_pos (x : E) (c : ι → ℝ) (v : ι → E) :
    aff (x, ∑ i, c i) (∑ i, v i) = ∑ i, aff (x, c i) (v i) := by
  simp only [aff, inner_sum, Finset.sum_add_distrib]

variable [Nonempty ι] {s : ι → Finset (AffineEnd E)}

private theorem desc {f : (ι → E) →ᵃ[ℝ] ℝ}
    (hf : f ∈ convexHull ℝ (total '' (Set.univ.pi fun i => (s i : Set (AffineEnd E)))))
    (h : ∀ v ∈ (LinearMap.ker addAll), f.linear v = 0) :
    ∃ e : AffineEnd E, (∀ v, f v = aff e (addAll v)) ∧
      ∃ c : ι → ℝ, e.2 = ∑ i, c i ∧
        ∀ i, (e.1, c i) ∈ convexHull ℝ (s i : Set (AffineEnd E)) := by
  rw [← LinearMap.image_convexHull] at hf
  obtain ⟨p, hp, rfl⟩ := hf
  let i₀ : ι := Classical.ofNonempty
  rw [convexHull_pi] at hp
  refine ⟨((p i₀).1, ∑ i, (p i).2), fun v => ?_, fun i => (p i).2, rfl, fun i => ?_⟩
  · change (∑ i, aff (p i) (v i)) = aff _ (∑ i, v i)
    rw [aff_sum_pos]
    exact Finset.sum_congr rfl fun i _ => by rw [slopes_eq h i₀ i]
  · change ((p i₀).1, (p i).2) ∈ _
    rw [slopes_eq h i₀ i]
    exact hp i (Set.mem_univ _)

/-- Any minorant `g` of the infimal convolution of finitely many max-affine functions
is bounded above by another max-affine function, presented by a finite family `t`.
Each endpoint in `t` has a certificate splitting its fee with the same spatial
position on each factor, via convex combinations in the respective `s i`.
Thus the max actually gives the infimal convolution. -/
public theorem convolution_minorant [FiniteDimensional ℝ E] (hs : ∀ i, (s i).Nonempty)
    {g : E → ℝ} (hg : ∀ v : ι → E,
      g (∑ i, v i) ≤ ∑ i, (s i).sup' (hs i) (fun e => aff e (v i))) :
    ∃ (t : Finset (AffineEnd E)) (ht : t.Nonempty),
      (∀ x, g x ≤ t.sup' ht (fun e => aff e x)) ∧
      ∀ e ∈ t, ∃ c : ι → ℝ, e.2 = (∑ i, c i) ∧
        ∀ i, (e.1, c i) ∈ convexHull ℝ (s i : Set (AffineEnd E)) := by
  classical
  let A := Set.univ.pi (fun i => (s i : Set (AffineEnd E)))
  have hA : A.Finite := Set.Finite.pi (fun i => (s i).finite_toSet)
  have hker : (LinearMap.ker (addAll : (ι → E) →ₗ[ℝ] E)).FG :=
    Module.Finite.iff_fg.mp inferInstance
  obtain ⟨u, hu, sub, kill, cap⟩ := AffineElim.capture hker (hA.image total)
  have low (v : ι → E) : ∃ f ∈ total '' A, g (addAll v) ≤ f v := by
    choose p hp hp' using fun i => Finset.exists_mem_eq_sup' (hs i) (fun e => aff e (v i))
    exact ⟨total p, ⟨p, fun i _ => hp i, rfl⟩,
      (hg v).trans_eq (Finset.sum_congr rfl fun i _ => hp' i)⟩
  choose e he he' using fun f : u => desc (sub f.2) (kill f.1 f.2)
  let := hu.fintype
  let t := Finset.univ.image e
  have high (x : E) : ∃ d ∈ t, g x ≤ aff d x := by
    let i : ι := Classical.ofNonempty
    obtain ⟨f, hf, h⟩ := cap (Pi.single i x) (g x) (fun v hv => by
      have hh : addAll v = 0 := hv
      obtain ⟨f, hf, h⟩ := low (v + Pi.single i x)
      rw [map_add, hh, addAll_single, zero_add] at h
      exact ⟨f, hf, h⟩)
    have hx := he ⟨f, hf⟩ (Pi.single i x)
    rw [addAll_single] at hx
    exact ⟨_, Finset.mem_image_of_mem e (Finset.mem_univ _), h.trans_eq hx⟩
  have ht : t.Nonempty := by
    obtain ⟨d, hd, _⟩ := high 0
    exact ⟨d, hd⟩
  refine ⟨t, ht, fun x => ?_, fun d hd => ?_⟩
  · obtain ⟨d, hd, h⟩ := high x
    exact h.trans (Finset.le_sup' (fun e => aff e x) hd)
  · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hd
    exact he' f


variable {t : Finset (AffineEnd E)} {d : AffineEnd E}

public theorem aff_le_of_mem_convexHull {s : Set (AffineEnd E)} {x : E} {b : ℝ}
    (h : ∀ e ∈ s, aff e x ≤ b) (hd : d ∈ convexHull ℝ s) : aff d x ≤ b :=
  convexHull_min (fun e he => h e he)
    (convex_halfSpace_le (affEval x).isLinear b) hd

/-- A criterion for affine bounds, also by Fourier-Motzkin. -/
public theorem aff_le_sup'_iff [FiniteDimensional ℝ E] (ht : t.Nonempty) :
    (∀ x, aff d x ≤ t.sup' ht (fun e => aff e x)) ↔
    ∃ c, d.2 ≤ c ∧ (d.1, c) ∈ convexHull ℝ (t : Set (AffineEnd E)) := by
  constructor
  · intro h
    let F : AffineEnd E →ᵃ[ℝ] (E →ᵃ[ℝ] ℝ) :=
      affMap.toAffineMap - AffineMap.const ℝ _ (affMap d)
    obtain ⟨u, _, sub, kill, cap⟩ :=
      AffineElim.capture Module.Finite.fg_top (t.finite_toSet.image F)
    rw [← AffineMap.image_convexHull] at sub
    obtain ⟨f, hf, hf'⟩ := cap 0 0 (fun v _ => by
      rw [add_zero]
      obtain ⟨e, he, he'⟩ := Finset.exists_mem_eq_sup' ht (fun e => aff e v)
      exact ⟨F e, ⟨e, he, rfl⟩, sub_nonneg.mpr ((h v).trans_eq he')⟩)
    obtain ⟨e, he, rfl⟩ := sub hf
    change 0 ≤ aff e 0 - aff d 0 at hf'
    rw [aff_zero, aff_zero, sub_nonneg] at hf'
    have he' : e.1 = d.1 := by
      apply ext_inner_right ℝ
      intro v
      have hk : (affMap e - affMap d).linear v = 0 := kill _ hf v (Submodule.mem_top)
      rwa [AffineMap.sub_linear, LinearMap.sub_apply, affMap_linear, affMap_linear,
        sub_eq_zero] at hk
    exact ⟨e.2, hf', by rw [← he']; exact he⟩
  · rintro ⟨c, hc, hd⟩ x
    have h : aff d x ≤ aff (d.1, c) x := by simpa only [aff, add_le_add_iff_left] using hc
    exact h.trans (aff_le_of_mem_convexHull (fun _ he => Finset.le_sup' (fun e => aff e x) he) hd)

end OAI.NumberTheory.Langlands.Bose
