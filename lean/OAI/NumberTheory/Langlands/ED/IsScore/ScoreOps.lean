module

public import OAI.NumberTheory.Langlands.ED.Score
import OAI.NumberTheory.Langlands.ED.Width.WidthPSD
import OAI.NumberTheory.Langlands.ED.Width.WidthPolar

/-!
# Effective domains and limits of scores
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Filter Topology

variable {d : Type} {r : Width d → ℝ}

namespace IsScore

theorem add (hr : IsScore r) (W U : Width d) : r (W + U) = r W + r U := by
  obtain ⟨L,hL⟩ := hr.repr
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← hL, ← hL, ← hL, Width.complex_add, ← map_add]
  rfl

theorem zero (hr : IsScore r) : r 0 = 0 := by
  simpa using (hr.add 0 0).symm

theorem neg (hr : IsScore r) (W : Width d) : r (-W) = -r W := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hr.add, neg_add_cancel, hr.zero]

theorem sub (hr : IsScore r) (W U : Width d) : r (W - U) = r W - r U := by
  rw [sub_eq_add_neg, hr.add, hr.neg, sub_eq_add_neg]

theorem smul (hr : IsScore r) (c : ℚ) (W : Width d) :
    r (c • W) = c • r W :=
  map_rat_smul (⟨⟨r, hr.zero⟩, hr.add⟩ : Width d →+ ℝ) c W

theorem sum {ι : Type*} (hr : IsScore r) (s : Finset ι) (W : ι → Width d) :
    r (∑ i ∈ s, W i) = ∑ i ∈ s, r (W i) :=
  map_sum (⟨⟨r, hr.zero⟩, hr.add⟩ : Width d →+ ℝ) W s

theorem nonneg (hr : IsScore r) [Finite d] {W : Width d}
    (h : W.Nonneg) : 0 ≤ r W := by
  obtain ⟨n,x,rfl⟩ := h.exists_sum_sq
  rw [hr.sum]
  exact Finset.sum_nonneg fun _ _ => hr.sq _

theorem upper (hr : IsScore r) [Fintype d] {w : ℝ}
    (hne : (effective r w).Nonempty) : Upper (effective r w) where
  nonempty := hne
  up W U hW hUW := by
    have hn := hr.nonneg hUW
    rw [hr.sub] at hn
    exact lt_of_lt_of_le hW (add_le_add le_rfl (sub_nonneg.mp hn))
  down := by
    classical
    intro W hW
    have hc : Continuous fun c : ℚ => w + r (W - c • (1 : Width d)) := by
      simp_rw [hr.sub, hr.smul, Rat.smul_def]
      fun_prop
    have he : ∀ᶠ c in 𝓝[>] (0 : ℚ), 0 < w + r (W - c • (1 : Width d)) :=
      (hc.continuousWithinAt).eventually (lt_mem_nhds (by simpa [effective] using hW))
    obtain ⟨c, hc, hc'⟩ := (he.and self_mem_nhdsWithin).exists
    refine ⟨_, hc, ?_⟩
    simpa using Width.positive_one.smul hc'

theorem zero_mem (hr : IsScore r) {w : ℝ} (hw : 0 < w) :
    0 ∈ effective r w := by simpa [effective, hr.zero]

variable [Finite d]

theorem ext {s : Width d → ℝ} (hr : IsScore r) (hs : IsScore s)
    (h : ∀ x, r (Width.sq x) = s (Width.sq x)) : r = s := by
  funext W
  induction W using Width.sq_induction with
  | square => apply h
  | add U V hU hV => rw [hr.add, hs.add, hU, hV]
  | neg U hU => rw [hr.neg, hs.neg, hU]

theorem tendsto {ι : Type*} {l : Filter ι} {s : ι → Width d → ℝ}
    (hr : IsScore r) (hs : ∀ᶠ i in l, IsScore (s i))
    (h : ∀ x, Tendsto (fun i => s i (Width.sq x)) l (𝓝 (r (Width.sq x)))) (W : Width d) :
    Tendsto (fun i => s i W) l (𝓝 (r W)) := by
  induction W using Width.sq_induction with
  | square => apply h
  | add U V hU hV =>
    rw [hr.add]
    exact (hU.add hV).congr' (hs.mono fun _ hi => (hi.add U V).symm)
  | neg U hU =>
    rw [hr.neg]
    exact hU.neg.congr' (hs.mono fun _ hi => (hi.neg U).symm)

end IsScore
end OAI.NumberTheory.Langlands.ED
