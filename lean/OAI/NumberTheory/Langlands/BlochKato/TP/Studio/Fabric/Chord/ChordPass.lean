module
import OAI.NumberTheory.Langlands.PlacesRational

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

/-!
# Uniform star debit from chord guards

Use pins on two distinct fibers to move arbitrary amounts from any
bounded-span leaf constraint to the root. Cost linear in height and
payout.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric


variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {P : Packets K} {b : ℕ → ℝ}
  {F : Fabric R (Paint K)}
  (c : F.Chord) (cov : F.Covered) (ok : (P.bed b).OK)
  (mono : ∀ ⦃j i⦄, j ≠ i → ∀ ⦃p : Seam K⦄, 0 ≤ p → HasCompactSupport p → ∀ ⦃x : Pin⦄, 0 ≤ x → F.Monic {seam j i p} (tack K i x))

include c cov ok mono

theorem Chord.strum (T : ℝ) (n : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃i j⦄, i ≠ j → ∀ ⦃p : Seam K⦄, 0 ≤ p →
      (∀ z, p z ≠ 0 → |z.1.toAdd| ≤ T) →
      ∀ ⦃H⦄, (∀ z, p z ≤ H) →
      ∀ ⦃x : ℝ⦄, 0 ≤ x →
      F.Debit (P.bed b) (seam i j p)
        (Finsupp.single i (-x) + Finsupp.single j (C * (H+x))) := by
  let h (v : Place ℚ) := (2*T+3*(v.period+1))/(1/2)^2 * Real.exp T
  let d := Real.exp T / (1-1/2)^2
  let k v := max (h v) d
  have kn v : 0 ≤ k v := le_max_of_le_right (by unfold d; positivity)

  obtain ⟨v,w,vw⟩ : ∃ v w : Place ℚ, v ≠ w := ⟨.finite (Classical.ofNonempty),.infinite (Classical.ofNonempty), by simp⟩
  refine ⟨k v + k w, add_nonneg (kn _) (kn _), ?_⟩
  intro i j ne p hn hs H hh x hx
  have Hn : 0 ≤ H := (hn 1).trans (hh _)
  let G a := k a * (H+x)
  have gn a : 0 ≤ G a := mul_nonneg (kn _) (add_nonneg Hn hx)
  rw [← seam_turn j i p]
  have pn : 0 ≤ turn p := Seam.flip_nonneg.mpr hn
  have ps z (nz : turn p z ≠ 0) : |z.1.toAdd| ≤ T := by
    rw [Seam.turn_eq_flip, Seam.flip_apply] at nz
    rw [← abs_neg]
    exact hs z⁻¹ (right_ne_zero_of_mul nz)
  have ph z : turn p z ≤ Real.exp T * H := by
    by_cases t : turn p z = 0
    · rw [t]; positivity
    rw [Seam.turn_eq_flip, Seam.flip_apply]
    exact mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs _).trans (ps z t))) (hh _) (hn _) (by positivity)

  have rel a : F.Relay (seam j i (turn p)) (tack K i (x • Pin.base a))
      (tack K j (G a • Pin.base a)) := by
    refine ⟨mono ne.symm pn (Seam.InBox.compact ps) (smul_nonneg hx (Pin.base_nonneg a)), ?_⟩
    rw [Set.pair_comm]

    refine c ne.symm pn (lo := -T) (L := 2*T) (by positivity)
      (fun z hz => by
        rw [show -T + 2*T = T by ring]
        exact abs_le.mp (ps z hz.ne')) ph a (η:=1/2) (by norm_num) (by norm_num) hx ?_ ?_
    · rw [← mul_assoc]
      exact mul_le_mul (le_max_left (h a) d) (le_add_of_nonneg_right hx) Hn (kn _)
    · rw [neg_neg, mul_div_right_comm]
      exact mul_le_mul (le_max_right (h a) d) (le_add_of_nonneg_left Hn) hx (kn _)
  simp only [tack_eq] at rel
  have inf : G v • Pin.base v ⊓ G w • Pin.base w = 0 := by
    apply le_antisymm
    · intro y
      by_cases e : y.rational = v
      · exact min_le_of_right_le (by simp [e,vw])
      · exact min_le_of_left_le (by simp [e])
    · exact le_inf (smul_nonneg (gn _) (Pin.base_nonneg v)) (smul_nonneg (gn _) (Pin.base_nonneg w))
  have u := Fabric.Debit.step cov ok (rel v) (rel w)
    (by rw [← Pole.pin_inf,inf,map_zero]) (b:=x) (by simp) (by simp)
  rw [add_mul]
  simpa using u

theorem Chord.passes : F.Passes (P.bed b) (shortRoad K) := by
  intro i j p h hp hc x hx
  change HasCompactSupport p at hc
  obtain ⟨T, ht⟩ := Seam.exists_box hc
  obtain ⟨H, hH⟩ := (hc.isCompact_range p.continuous).bddAbove
  obtain ⟨C, -, hc⟩ := c.strum cov ok mono (max T 0) (le_max_right _ _)
  exact ⟨_,hc h hp (ht.mono (le_max_left ..)) (fun _ => hH (Set.mem_range_self _)) hx⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
