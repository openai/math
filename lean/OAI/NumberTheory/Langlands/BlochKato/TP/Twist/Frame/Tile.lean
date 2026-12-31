module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Clip

/-!
# Tile with small bands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

namespace Frame

variable [Finite μ]

/-- To cover [0,s], cover [0,d] and each short tile [a,b] of [d,s],
with rational a. -/
lemma tile {d ε : ℚ} {s : ℝ} (he : 0 < ε)
    {t p} {U : g.Slice} (low : F.slot t p (d, 0) ≤ U)
    (high : ∀ (a : ℚ) (b : ℝ), d ≤ a → a ≤ b → b ≤ s → b ≤ a + (ε : ℝ) →
      F.slot t p (b, -(a : ℝ)) ≤ U) :
    F.slot t p (s, 0) ≤ U := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((s - d) / ε)
  rw [div_lt_iff₀ (Rat.cast_pos.mpr he)] at hn
  suffices ∀ n : ℕ, ∀ b : ℝ, b ≤ s → b ≤ d + n * (ε : ℝ) → F.slot t p (b, 0) ≤ U by
    apply this n s le_rfl (by linarith)
  intro i
  induction i with
  | zero =>
    intro b _ h
    simp at h
    exact (F.slot_mono (I := (b, 0)) (J := (d, 0)) t le_rfl ⟨h, le_rfl⟩).trans low
  | succ i ih =>
    intro b hb h
    let a : ℚ := d + i * ε
    have ha : d ≤ a := le_add_of_nonneg_right (by positivity)
    have e : (a : ℝ) = d + i * (ε : ℝ) := by simp [a]
    rcases le_total b (a : ℝ) with k | k
    · exact ih b hb (k.trans e.le)
    push_cast at h
    exact (F.slot_cover (J := (a, 0)) (K := (b, -(a : ℝ))) a ⟨min_le_left .., le_rfl⟩ ⟨le_rfl, min_le_left ..⟩ t p).trans
      (sup_le (ih a (k.trans hb) e.le) (high a b ha k hb (by linarith)))

lemma sup_slack {d : ℝ} (hd : 0 ≤ d) {S T : g.Slice} {t p}
    (h : ∀ ε : ℚ, 0 < ε → S ≤ F.slot t p (d + ε, 0) ⊔ T) :
    S ≤ F.slot t p (d, 0) ⊔ T := by
  apply sup_le_iff.mp (Slice.eq_of_rank_le le_sup_left _).ge |>.2
  let L (x) := F.slot t p (x, 0)
  let v := vol (p.full (A := A))
  let Δ := (L d ⊔ T ⊔ S).rank - (L d ⊔ T).rank
  rw [← sub_nonpos]
  change Δ ≤ 0
  by_contra! hp
  have hv : 0 < v + 1 := add_pos_of_nonneg_of_pos (vol_nonneg _) one_pos
  obtain ⟨ε, he, hε⟩ := exists_rat_btwn (div_pos hp hv)
  rw [lt_div_iff₀ hv] at hε
  have k := h ε (Rat.cast_pos.mp he)
  have m : L d ≤ L (d + ε) := F.slot_mono _ le_rfl ⟨by simpa using he.le, le_rfl⟩
  apply lt_irrefl Δ
  calc
    Δ ≤ (L (d + ε) ⊔ T).rank - (L d ⊔ T).rank :=
      sub_le_sub_right (Slice.rank_mono (sup_le (sup_le_sup m le_rfl) k)) _
    _ ≤ (L (d + ε)).rank - (L d).rank := by
      linarith only [Slice.modular (L (d + ε)) T, Slice.modular (L d) T,
        Slice.rank_mono (inf_le_inf m (le_refl T))]
    _ = ε * v := by
      rw [F.slot_rank, F.slot_rank]
      simp [extent, v, hd, add_nonneg hd he.le, add_mul]
    _ < Δ := by linarith only [he, hε]

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
