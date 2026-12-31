module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Hush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Cooling
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Firing

/-!
Subtraction of a positive null seam preserves rectangularity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR


section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

def loss (i j : ℕ) (p : Seam K) : Box ℝ :=
  Finsupp.single i p.mass + Finsupp.single j p.flip.mass

namespace Weight
variable (t : Weight) {i j k : ℕ}

/-- Width shift upon subtraction of a seam. -/
def drench (i j : ℕ) (p : Seam K) := t.lift (-loss i j p)

theorem drench_atBox (i j : ℕ) (p : Seam K) (B : Box (Pole K)) :
    (t.drench i j p).atBox B = (t.atBox B).drench i j p := by
  unfold drench atBox
  rw [lift_lift, lift_lift, add_comm]

theorem drench_i (ne : i ≠ j) (p : Seam K) :
    (t.drench i j p).w i = t.w i - p.mass := by
  simp [drench, lift_w, loss, ne, sub_eq_add_neg]

theorem drench_j (ne : i ≠ j) (p : Seam K) :
    (t.drench i j p).w j = t.w j - p.flip.mass := by
  simp [drench, lift_w, loss, ne.symm, sub_eq_add_neg]

theorem drench_other (ki : k ≠ i) (kj : k ≠ j) (p : Seam K) :
    (t.drench i j p).w k = t.w k := by
  simp [drench, lift_w, loss, ki, kj]

theorem drench_coeff {I : Finset ℕ} (hi : i ∈ I) (hj : j ∈ I) (p : Seam K) :
    (t.drench i j p).coeff I = t.coeff I :=
  coeff_congr _ rfl rfl (fun _ hk =>
    t.drench_other (ne_of_mem_of_not_mem hi hk).symm (ne_of_mem_of_not_mem hj hk).symm p)

theorem drench_vol (ne : i ≠ j) (p : Seam K) :
    (t.drench i j p).vol =
      max (t.w i - p.mass) 0 * max (t.w j - p.flip.mass) 0 * t.coeff {i,j} := by
  rw [vol_two _ ne, drench_i _ ne, drench_j _ ne, drench_coeff _ (by simp) (by simp)]

theorem drench_zero (i j) : t.drench i j (0 : Seam K) = t := by
  simp [drench, loss, lift_zero]

theorem drench_more (i j) (p q : Seam K) :
    (t.drench i j p).drench i j q = t.drench i j (p+q) := by
  unfold drench
  rw [lift_lift, ← neg_add]
  congr 2
  simp only [loss, map_add, Finsupp.single_add]
  exact add_add_add_comm ..

end Weight

variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}
variable [Fine K] [T2Space K] [HaveEdgeGeometry]

theorem Rect.far_cost (h : Rect t W) (ne : i ≠ j)
    {p : Seam K} (hp : 0 ≤ p) {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    rk (sieve W i j (Far p u v) B) ≤ ((t.drench i j p).atBox B).vol := by
  rcases hp.eq_or_lt with eq|lt
  · rw [← eq, Weight.drench_zero, ← h.len]
    exact rk_mono sieve_le
  rw [Weight.drench_atBox, Weight.drench_vol _ ne]
  obtain ⟨a,b⟩ := fire lt hu hv (fun _ _ => id)
  exact h.cool ne a b sieve_le (fun _ _ _ _ => sieve_hit)

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}

namespace Price
variable [Fine K] [HaveEdgeGeometry]
variable {R : Rates K} (h : Price (coin R) t W) {p : Seam K}
include h

theorem soak_rk (ne : i ≠ j) (hs : Hush R p) :
    rk (soak W i j p B) = ((t.drench i j p).atBox B).vol := by
  apply le_antisymm
  · exact (rk_mono (sieve_inc (fun _ _ r => r.2.2))).trans
      (h.toRect.far_cost ne hs.1 le_rfl le_rfl)
  · rw [Weight.drench_atBox, Weight.drench_vol _ ne]
    exact h.soak_lower ne hs

theorem soak_eq (ne : i ≠ j) (hs : Hush R p) {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    soak W i j p = sieve W i j (Far p u v) := by
  funext B
  refine eq_of_le_of_rk_ge (sieve_inc (fun _ _ r => r.2.2)) ?_
  rw [h.soak_rk ne hs]
  exact h.toRect.far_cost ne hs.1 hu hv

theorem soak_pull (ne : i ≠ j) (hs : Hush R p) (le : B ≤ C) :
    W B ⊓ soak W i j p C = soak W i j p B := by
  rw [h.soak_eq ne hs (sub_nonneg.mpr (le i)) (sub_nonneg.mpr (le j))]
  exact h.toRect.sieve_trace ne le (fun _ _ r => ⟨r.1.symm,r.2.1.symm⟩)

theorem soak_rect (ne : i ≠ j) (hs : Hush R p) :
    Rect (t.drench i j p) (soak W i j p) where
  len _ := h.soak_rk ne hs
  meet B C := by
    refine le_antisymm ?_
      (le_inf (h.toRect.sieve_mono inf_le_left) (h.toRect.sieve_mono inf_le_right))
    rw [← h.soak_pull ne hs (inf_le_left (a := B) (b := C)), ← h.meet]
    exact le_inf (inf_le_inf sieve_le sieve_le) inf_le_left

end Price

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
