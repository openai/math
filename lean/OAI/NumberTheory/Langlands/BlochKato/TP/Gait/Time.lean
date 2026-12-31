module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Run

/-!
# Dyadic schedules
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K]
  {l : ℕ → Label K} {k m : ℕ → ℕ}

lemma dy_pos (k : ℕ) : 0 < dy k := pow_pos (by decide) _

lemma dy_mono : Monotone dy := fun _ _ h => Nat.pow_le_pow_right (by decide) h

lemma swift_iff : swift k ↔ ∃ d : ℕ, ∀ᶠ n in uf.f, dy (k n) ≤ n ^ d := by
  rw [swift_dy]
  unfold POL' POL
  rw [huge_N.moderate_iff]
  have g (d : ℕ) : |uf.cls (fun n => (dy (k n) : ℝ))| ≤ N ^ d ↔
      ∀ᶠ n in uf.f, dy (k n) ≤ n ^ d := by
    unfold N
    constructor
    · intro h
      ultra [h] with n h
      rw [abs_of_nonneg (Nat.cast_nonneg _)] at h
      exact_mod_cast h
    · intro h
      ultra [h] with n h
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h
  exact exists_congr g

lemma swift.of_le (h : swift k) (a : m ≤ᶠ[uf.f] k) : swift m := by
  obtain ⟨d,h⟩ := swift_iff.mp h
  exact swift_iff.mpr ⟨d, (a.and h).mono fun _ ⟨i,j⟩ => (dy_mono i).trans j⟩

lemma swift.sup (h : swift k) (g : swift m) : swift (k ⊔ m) := by
  obtain ⟨d,h⟩ := swift_iff.mp h
  obtain ⟨e,g⟩ := swift_iff.mp g
  apply swift_iff.mpr
  refine ⟨max d e,?_⟩
  filter_upwards [h,g, uf_le (eventually_gt_atTop 0)] with n a b c
  change dy (max _ _) ≤ _
  rw [dy_mono.map_max]
  exact max_le (a.trans (Nat.pow_le_pow_right c (le_max_left _ _)))
    (b.trans (Nat.pow_le_pow_right c (le_max_right _ _)))

/-- Arbitrarily large power depth, dyadic and polynomial. -/
lemma exists_swift_ge (d : ℕ) :
    ∃ k, swift k ∧ ∀ᶠ n in uf.f, n ^ d ≤ dy (k n) := by
  refine ⟨fun n => Nat.log 2 (n^d) + 1, swift_iff.mpr ⟨d+1, ?_⟩, ?_⟩
  · filter_upwards [uf_le (eventually_ge_atTop 2)] with n hn
    rw [dy,pow_succ,pow_succ]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) hn
  · exact Eventually.of_forall fun n => (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

lemma following_mono (l : ℕ → Label K) (a : m ≤ᶠ[uf.f] k) :
    following l m ≤ᶠ[uf.f] following l k :=
  a.mono fun n h => (l n).next_mono h

lemma dy_next_bounds (l : Label K) (k : ℕ) :
    dy k * dy l.lag ≤ 2 * dy (l.next k) ∧ dy (l.next k) ≤ dy k * dy l.lag := by
  change 2^k * 2^l.lag ≤ _ ∧ _ ≤ 2^k * 2^l.lag
  rw [← pow_add, mul_comm]
  constructor
  · rw [dy, ← pow_succ]
    exact dy_mono (by unfold Label.next; omega)
  · exact dy_mono (Nat.sub_le _ _)

lemma Drive.following_swift (dr : Drive l k) : Gait.swift (following l k) := by
  obtain ⟨_,_,h⟩ := dr.cheap
  obtain ⟨d,g⟩ := swift_iff.mp dr.swift
  apply swift_iff.mpr
  refine ⟨d+d,?_⟩
  filter_upwards [h,g] with n i j
  rw [pow_add]
  exact (dy_next_bounds ..).2.trans (Nat.mul_le_mul j (i.day.trans j))

lemma tendsto_dy_of_reaches (a : ∀ᶠ n in uf.f, n ≤ 10 * dy (k n)) :
    Tendsto (fun n => dy (k n)) uf.f atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [a,uf_le (eventually_ge_atTop (10*b))] with n i j
  omega

lemma Drive.tendsto_dy (dr : Drive l k) : Tendsto (fun n => dy (k n)) uf.f atTop :=
  tendsto_dy_of_reaches dr.reaches

lemma Drive.tendsto_dy_following (dr : Drive l k) :
    Tendsto (fun n => dy (following l k n)) uf.f atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [dr.tendsto_dy.eventually (eventually_ge_atTop (2*b))] with n h
  have g : dy (k n) ≤ 2 * dy (following l k n) :=
    (Nat.le_mul_of_pos_right _ (dy_pos _)).trans (dy_next_bounds ..).1
  omega

lemma Label.Valid.drive {l : Label K} (v : l.Valid) (hk : swift k)
    (a : ∀ᶠ n in uf.f, n ≤ 10 * dy (k n)) : Drive (fun _ => l) k where
  swift := hk
  reaches := a
  valid := Eventually.of_forall fun _ => v
  cheap :=
    let ⟨_,_,e⟩ := l.eventually_cheap
    ⟨_, _, (tendsto_dy_of_reaches a).eventually e⟩

lemma Drive.mono (dr : Drive l k) (km : k ≤ᶠ[uf.f] m) (hm : Gait.swift m) : Drive l m where
  swift := hm
  reaches := (dr.reaches.and km).mono fun _ ⟨h,g⟩ =>
    h.trans (Nat.mul_le_mul_left _ (dy_mono g))
  valid := dr.valid
  cheap :=
    let ⟨_,_,e⟩ := dr.cheap
    ⟨_,_, (e.and km).mono fun _ ⟨h,g⟩ => h.mono (dy_mono g)⟩

lemma Label.Valid.exists_drive_ge {l : Label K} (v : l.Valid) (hk : swift k) :
    ∃ m, Drive (fun _ => l) m ∧ k ≤ᶠ[uf.f] m := by
  obtain ⟨p,hp,g⟩ := exists_swift_ge 1
  refine ⟨k ⊔ p, v.drive (hk.sup hp) ?_, Eventually.of_forall fun _ => le_max_left _ _⟩
  filter_upwards [g] with n h
  rw [pow_one] at h
  exact h.trans ((dy_mono (le_max_right (k n) _)).trans (Nat.le_mul_of_pos_left _ (by decide)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
