module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Average
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Rate

/-!
# Recognition tools: average limits and transfer
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price

open Abelian Trace Moon Sonar Real Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
open Recognition Sums

@[expose] def Fast (f : FinitePrime K → ℂ) (z : ℂ) : Prop :=
  ∃ Z, Rate (aggregate q f) 0 0 z Z

@[expose] def Quotes (f : FinitePrime K → ℂ) (z : ℂ) : Prop :=
  ∀ s ∈ cofinite,
    Tendsto (fun X => average f (sample q s (Set.Iic X))) atTop (𝓝 z)

@[expose] def sizeAt (a : ℝ) (v : FinitePrime K) : ℝ :=
  (q v : ℝ) ^ a

variable {f g : FinitePrime K → ℂ} {z w : ℂ}

private lemma via (F : Frame K) (s : Set (FinitePrime K)) :
    (∑ᶠ v ∈ s, f v) = ∑ᶠ u ∈ F.index ⁻¹' s, f (F.index u) := by
  convert (finsum_mem_image (f := f) (s := F.index ⁻¹' s) F.index.injective.injOn) using 1
  rw [Set.image_preimage_eq _ F.index.surjective]

theorem aggregate_via (F : Frame K) :
    aggregate q f = aggregate F.q (fun u => f (F.index u)) := by
  ext n : 1
  unfold aggregate
  rw [via F]
  simp_rw [F.q_eq]
  rfl

theorem quotes_via (F : Frame K)
    (h : ∀ s ∈ cofinite, Tendsto
      (fun X => average (fun u => f (F.index u)) (sample F.q s (Set.Iic X))) atTop (𝓝 z)) :
    Quotes f z := by
  intro s hs
  apply (h (F.index ⁻¹' s) (F.index.injective.tendsto_cofinite hs)).congr
  intro X
  symm
  have eq : F.index ⁻¹' sample q s (Set.Iic X) = sample F.q (F.index ⁻¹' s) (Set.Iic X) := by
    ext; simp [sample, F.q_eq]
  rw [← eq, average, via F, average,
    F.index.bijective.bijOn_preimage.ncard_eq]

namespace Fast

lemma quotes (h : Fast f z) : Quotes f z := by
  let := choices K
  obtain ⟨_,h⟩ := h
  rw [aggregate_via (standard K)] at h
  exact quotes_via (standard K) (fun _ hs => Scan.initial h hs)

lemma congr (h : Fast f z) (e : f =ᶠ[cofinite] g) : Fast g z := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.congr_eventually (aggregate_eventually e)⟩

lemma sub (h : Fast f z) (k : Fast g w) : Fast (fun v => f v - g v) (z - w) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,k⟩ := k
  refine ⟨_, ((h.mono le_rfl (le_max_left x y)).sub
    (k.mono le_rfl (le_max_right x y))).congr ?_⟩
  intro n _
  simp_rw [(goodQ_q K).aggregate_sum, Finset.sum_sub_distrib]

lemma low (h : f =O[cofinite] sizeAt (-1/2)) : Fast f 0 := by
  obtain ⟨C,h⟩ := h.bound
  refine ⟨0, Rate.of_lower le_rfl le_rfl le_rfl ((goodQ_q K).growth (C := C) ?_)⟩
  filter_upwards [h] with v hv
  rwa [sizeAt,Real.norm_of_nonneg (by positivity),
    show (-1/2:ℝ) = 0 - 1/2 by ring] at hv

end Fast

namespace Quotes

lemma unique (h : Quotes f z) (k : Quotes f w) : z = w :=
  tendsto_nhds_unique (h _ univ_mem) (k _ univ_mem)

lemma add (h : Quotes f z) (k : Quotes g w) : Quotes (fun v => f v + g v) (z + w) := by
  intro s hs
  apply ((h _ hs).add (k _ hs)).congr
  intro X
  have i : (sample q s (Set.Iic X)).Finite :=
    ((goodQ_q K).preimage (finite_initial X)).subset
      (fun v hv => ⟨(goodQ_q K).ge v,hv.2⟩)
  unfold average
  rw [finsum_mem_add_distrib i,add_div]

lemma close (h : Quotes f z) (e : (fun v => g v - f v) =O[cofinite] sizeAt (-1/2)) :
    Quotes g z := by simpa using (Fast.low e).quotes.add h

private lemma avgOne {ι : Type} {s : Set ι} (h : 0 < s.ncard) :
    average (fun _ => 1) s = 1 := by
  have i : s.Finite := by_contra fun e =>
    h.ne' (Set.Infinite.ncard e)
  rw [average, finsum_mem_eq_finite_toFinset_sum _ i]
  rw [Set.ncard_eq_toFinset_card _ i] at h ⊢
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self (by exact_mod_cast h.ne')]

lemma one : Quotes (K:=K) (fun _ => 1) 1 := by
  let := choices K
  refine quotes_via (standard K) (fun s hs => tendsto_const_nhds.congr' ?_)
  filter_upwards [Scan.initial_card hs] with X hx using (avgOne hx).symm

lemma reads (h : Quotes f z) (b : f =O[cofinite] sizeAt 0) : Reads f z := by
  refine ⟨?_,h⟩
  obtain ⟨C,d⟩ := b.bound
  exact ⟨C, by simpa [sizeAt] using d⟩

end Quotes

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
