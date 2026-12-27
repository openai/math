module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Family


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb


open Filter Topology _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Lat

variable {P : Probe.{u}} [P.Saturated]

section Single

variable {X Y Z : Lat P}

/-- Convergence in operator-cost and rank. -/
structure Converges (F : ℕ → (X ⟶ Y)) (f : X ⟶ Y) : Prop where
  arch : Tendsto (fun n ↦ (F n).arch) atTop (𝓝 f.arch)
  rank : Tendsto (fun n ↦ (F n - f).rank) atTop (𝓝 0)

variable {F G : ℕ → (X ⟶ Y)} {f g : X ⟶ Y}

theorem unique_of_rank
    (hf : Tendsto (fun n ↦ (F n - f).rank) atTop (𝓝 0))
    (hg : Tendsto (fun n ↦ (F n - g).rank) atTop (𝓝 0)) : f = g := by
  rw [← sub_eq_zero, ← rank_eq_zero_iff]
  refine le_antisymm ?_ (f-g).rank_nonneg
  rw [← add_zero (0 : ℝ)]
  refine ge_of_tendsto' (hf.add hg) (fun n ↦ ?_)
  rw [rank_sub_comm (F n) f]
  exact rank_triangle ..

namespace Converges

theorem unique (hf : Converges F f) (hg : Converges F g) : f = g :=
  unique_of_rank hf.rank hg.rank

theorem congr (hf : Converges F f) (h : F =ᶠ[atTop] G) : Converges G f where
  arch := hf.arch.congr' (h.mono fun _ e ↦ by rw [e])
  rank := hf.rank.congr' (h.mono fun _ e ↦ by rw [e])

theorem const (f : X ⟶ Y) : Converges (fun _ ↦ f) f :=
  ⟨tendsto_const_nhds, by simp⟩

theorem comp {G : ℕ → (Y ⟶ Z)} {g : Y ⟶ Z}
    (hf : Converges F f) (hg : Converges G g) :
    Converges (fun n ↦ F n ≫ G n) (f ≫ g) where
  arch := tendsto_cost_comp hf.arch hg.arch
  rank := by
    have h := hf.rank.add hg.rank
    rw [zero_add] at h
    exact squeeze_zero (fun _ ↦ Hom.rank_nonneg _) (fun _ ↦ rank_sub_comp ..) h

theorem add (hf : Converges F f) (hg : Converges G g) :
    Converges (fun n ↦ F n + G n) (f + g) where
  arch := hf.arch.add hg.arch
  rank := by
    have h := hf.rank.add hg.rank
    rw [zero_add] at h
    refine squeeze_zero (fun _ ↦ Hom.rank_nonneg _) (fun n ↦ ?_) h
    rw [add_sub_add_comm]
    exact rank_add ..

theorem neg (hf : Converges F f) : Converges (fun n ↦ -F n) (-f) where
  arch := hf.arch.neg
  rank := by simpa only [neg_sub_neg, rank_sub_comm f] using hf.rank

theorem sub (hf : Converges F f) (hg : Converges G g) :
    Converges (fun n ↦ F n - G n) (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem integral (hf : Converges F f) (h : ∀ᶠ n in atTop, (F n).Integral) :
    f.Integral := integral_of_arch_limit hf.arch h

theorem denom_tail (hf : Converges F f) (N : ℕ) :
    (f - F N).denom ≤ ∑' n, (F (N+n+1) - F (N+n)).denom :=
  D_seq_tail_le hf.arch N

end Converges

theorem rank_tail_le (hf : Tendsto (fun n ↦ (F n).arch) atTop (𝓝 f.arch)) (N : ℕ) :
    ENNReal.ofReal (f - F N).rank ≤
      ∑' n, ENNReal.ofReal (F (N+n+1) - F (N+n)).rank := by
  let d (n : ℕ) := F (N+n+1) - F (N+n)
  let R := ∑' n, ENNReal.ofReal (d n).rank
  change _ ≤ R
  by_cases hR : R = ⊤
  · simp [hR]
  rw [ENNReal.ofReal_le_iff_le_toReal hR]
  have h : Tendsto (N + ·) atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left ..) tendsto_id
  refine rank_le_of_tendsto (F := fun n ↦ F (N+n) - F N)
    ((hf.comp h).sub_const _) (.of_forall fun n ↦ ?_)
  rw [show F (N+n) - F N = ∑ j ∈ Finset.range n, d j by
    simp only [d, Nat.add_assoc]
    exact (Finset.sum_range_sub (fun j ↦ F (N+j)) n).symm]
  refine (rank_sum _ _).trans ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal hR,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Hom.rank_nonneg _)]
  exact ENNReal.sum_le_tsum _

theorem Converges.series_tail (hf : Converges (fun n ↦ ∑ j ∈ Finset.range n, F j) f) (N : ℕ) :
    ENNReal.ofReal (f - ∑ j ∈ Finset.range N, F j).rank ≤ ∑' n, ENNReal.ofReal (F (N+n)).rank ∧
    (f - ∑ j ∈ Finset.range N, F j).denom ≤ ∑' n, (F (N+n)).denom := by
  simpa only [Finset.sum_range_succ, add_sub_cancel_left] using
    And.intro (rank_tail_le hf.arch N) (hf.denom_tail N)

end Single

variable {I : Type*} {u : I → ℝ} {X Y : I → Lat P}
  {F : ∀ i, ℕ → (X i ⟶ Y i)} {f : ∀ i, X i ⟶ Y i}

/-- Families tame at parameter |u| + n whose successive differences
decay stretched-exponentially in rank. -/
structure Rapid (u : I → ℝ) (F : ∀ i, ℕ → (X i ⟶ Y i)) : Prop where
  tame : Tame (fun p : I × ℕ ↦ |u p.1| + p.2) (fun p ↦ F p.1 p.2)
  diff : StretchedSeq u
    (fun p ↦ ENNReal.ofReal (F p.1 (p.2 + 1) - F p.1 p.2).rank)

namespace Rapid

theorem first (h : Rapid u F) : Tame u (fun i ↦ F i 0) := by
  refine (h.tame.reindex (fun i ↦ (i,0))).mono ?_
  simpa using (Poly.refl u).abs

theorem increments (h : Rapid u F) :
    Tame (fun p : I × ℕ ↦ |u p.1| + p.2)
      (fun p ↦ F p.1 (p.2 + 1) - F p.1 p.2) := by
  refine Tame.sub ((h.tame.reindex (fun p : I × ℕ ↦ (p.1, p.2+1))).mono ?_) h.tame
  simpa [← add_assoc] using
    (Poly.refl (fun p : I × ℕ ↦ |u p.1| + p.2)).add (Poly.const _ 1)

theorem weight_decay (h : Rapid u F) :
    Weight (fun p : I × ℕ ↦ u p.1) (fun p ↦ 0 - (p.2 : ℝ))
      (fun p ↦ (F p.1 (p.2 + 1) - F p.1 p.2).arch) := by
  have low := h.diff
  refine Weight.unpad_stretched_rank (v := fun p ↦ (p.2 : ℝ)) ?_
    (fun p ↦ (F p.1 (p.2 + 1) - F p.1 p.2).costRank.toCostShrink) ?_
  · simp only [Nat.abs_cast]
    apply h.increments.weight.of_le_add (p := fun p ↦ p.2) _ (by simp)
    exact (Poly.refl _).of_le' (by simp)
  · simpa only [Nat.abs_cast]

private theorem exists_arch_limit (h : Rapid u F) :
    ∃ g, Weight u (fun _ ↦ 0) g ∧
      ∀ i, Tendsto (fun n ↦ (F i n).arch) atTop (𝓝 (g i)) := by
  let d (i : I) (n : ℕ) := (F i (n+1) - F i n).arch
  let G := Grading.nat u
  have hd : Weight G.param (G.decay (fun _ ↦ 0)) (fun p ↦ d p.1 p.2) := by
    refine (h.weight_decay.reindex (fun p : Σ _ : I, ℕ => (p.1,p.2))).mono ?_
    exact (Poly.refl _).of_le' fun _ ↦ le_add_of_nonneg_right (ell_nonneg _)
  refine ⟨_, (Weight.tsum G (F := d) hd).add h.first.weight, fun i ↦ ?_⟩
  have lim := (Weight.summable G (F := d) hd i).hasSum.tendsto_sum_nat
  have eq (n : ℕ) : ∑ j ∈ Finset.range n, d i j = (F i n).arch - (F i 0).arch :=
    Finset.sum_range_sub (fun n ↦ (F i n).arch) n
  simpa only [eq, sub_add_cancel] using lim.add_const (F i 0).arch

theorem stretched_rank (h : Rapid u F)
    (lim : ∀ i, Tendsto (fun n ↦ (F i n).arch) atTop (𝓝 (f i).arch)) :
    StretchedSeq u (fun p ↦ ENNReal.ofReal (F p.1 p.2 - f p.1).rank) := by
  refine h.diff.tail.of_le fun p ↦ ?_
  rw [rank_sub_comm]
  exact rank_tail_le (lim p.1) _

theorem exists_limit (h : Rapid u F) :
    ∃ f, Tame u f ∧ ∀ i, Converges (F i) (f i) := by
  obtain ⟨g, w, lim⟩ := h.exists_arch_limit
  obtain ⟨f, den, e⟩ := h.tame.denom.exists_limit h.diff lim
  rw [← funext e] at w lim
  refine ⟨f, ⟨w, den⟩, fun i ↦ ⟨lim i, ?_⟩⟩
  have l := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp
    ((h.stretched_rank lim).tendsto_atTop i)
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (Hom.rank_nonneg _),
    ENNReal.toReal_zero] using l

theorem of_rank_limit (h : Rapid u F)
    (lim : ∀ i, Tendsto (fun n ↦ (F i n - f i).rank) atTop (𝓝 0)) :
    Tame u f ∧ ∀ i, Converges (F i) (f i) := by
  obtain ⟨g, ht, hc⟩ := h.exists_limit
  rw [funext (fun i ↦ unique_of_rank (lim i) (hc i).rank)]
  exact ⟨ht, hc⟩

theorem reindex (h : Rapid u F) {J : Type*} (r : J → I) :
    Rapid (fun j ↦ u (r j)) (fun j ↦ F (r j)) where
  tame := h.tame.reindex (fun p : J × ℕ ↦ (r p.1, p.2))
  diff := h.diff.reindex (fun p : J × ℕ ↦ (r p.1, p.2))

theorem series
    (h : Tame (fun p : I × ℕ ↦ |u p.1| + p.2) (fun p ↦ F p.1 p.2))
    (low : StretchedSeq u (fun p ↦ ENNReal.ofReal (F p.1 p.2).rank)) :
    Rapid u (fun i n ↦ ∑ j ∈ Finset.range n, F i j) where
  tame := by
    refine Tame.finset_sum (f := fun (p : I × ℕ) j ↦ F p.1 j) _ ?_ ?_
    · simp only [Finset.card_range]
      exact (Moderate.refl _).of_le' (by simp)
    · refine (h.reindex
        (fun p : Σ p : I × ℕ, ↥(Finset.range p.2) ↦ (p.1.1,p.2))).mono ?_
      refine (Poly.refl _).of_le' fun p ↦ ?_
      rw [abs_of_nonneg (by positivity)]
      exact add_le_add le_rfl (Nat.cast_le.mpr (Finset.mem_range.mp p.2.property).le)
  diff := by simpa [Finset.sum_range_succ]

theorem exp
    (h : Tame (fun p : I × ℕ ↦ |u p.1| + p.2) (fun p ↦ F p.1 p.2))
    (low : ∀ i n, (F i (n+1) - F i n).rank ≤ Real.exp (-(n:ℝ))) :
    Rapid u F where
  tame := h
  diff := (Stretched.exp _ _).of_le (fun p ↦ ENNReal.ofReal_le_ofReal (low p.1 p.2))

end Rapid

theorem exists_limit_rank
    (h : Tame (fun p : I × ℕ ↦ |u p.1| + p.2) (fun p ↦ F p.1 p.2))
    (low : ∀ i n, (F i (n+1) - F i n).rank ≤ Real.exp (-(n:ℝ))) :
    ∃ f, Tame u f ∧
      (∀ i, Tendsto (fun n ↦ (F i n - f i).rank) atTop (𝓝 0)) ∧
      ∀ i, (∀ n, (F i n).Integral) → (f i).Integral := by
  obtain ⟨f, hf, lim⟩ := (Rapid.exp h low).exists_limit
  exact ⟨f, hf, fun i ↦ (lim i).rank, fun i hi ↦ (lim i).integral (.of_forall hi)⟩

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
