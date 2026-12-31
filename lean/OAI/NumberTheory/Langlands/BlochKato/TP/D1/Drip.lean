module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Glare
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Fret

import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Entropy loss on a beam tends to zero when adding a small fee
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

variable {S : Finset (Place ℚ)}
  {k : ℝ} {x y : ℕ} {a c : ℝ} {d : Paint K}

variable (K) in
abbrev coin (S : Finset (Place ℚ)) (δ) := Pole.pin K (Pixel.stamp S δ)

@[simp] lemma coin_width (δ) : Pole.width (coin K S δ) = S.card * δ := by
  simp [coin]

lemma coin_nn {δ} (h : 0 ≤ δ) : 0 ≤ coin K S δ :=
  mark_nonneg.mp (toll_nn 0 h)

lemma coin_pos (n : S.Nonempty) {δ} (h : 0 < δ) : 0 < coin K S δ := by
  refine lt_of_le_of_ne (coin_nn h.le) fun e => ?_
  have m := n.card_pos
  have t : 0 < Pole.width (coin K S δ) := by rw [coin_width]; positivity
  rw [← e,map_zero] at t
  exact lt_irrefl _ t

lemma fresh_coin {v} (out : v ∉ S) {δ z} (p : 0 ≤ δ) (n : 0 ≤ z) :
    freshPole K v z ⊓ coin K S δ = 0 := by
  apply le_antisymm _ (le_inf (fresh_nn _ n) (coin_nn p))
  refine ⟨fun w => ?_,inf_le_left⟩
  by_cases e : w.rational = v
  · exact le_trans inf_le_right (show Pixel.stamp S δ w ≤ 0 by simp [Pixel.stamp_apply,e,out])
  · exact le_trans inf_le_left (show z * Pin.base v w ≤ 0 by simp [e])

namespace Star
open scoped _root_.Topology

variable {q : Floor K} {b : Boom K} {m : ℕ → ℝ} {h : Space b q x y m d} {G : ℝ}

lemma drip (s : Star h G arc) (n : S.Nonempty) {r} (rp : 0 < r)
    {A : Fabric E.R (Paint K)} {u : ℕ → ℝ}
    (w : Woven q u A) (ch : A.Chord) (fin : ∀ e, weight E A ∅ e 0 ≠ ⊤)
    (wle : u ≤ m) (wy : u y = 0) {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (a : s.Beam) (U : Pole K) ⦃e⦄, e = d + mark y U →
      ∀ (le : e ≤ e + toll K S y (r * δ)), 4 * loss E A a.cuts le < ε := by
  obtain ⟨v,out⟩ := S.exists_notMem
  obtain ⟨t,mass,tp⟩ := exists_gt (max (s.u + s.m) 0) |>.imp fun t l => max_lt_iff.mp l
  let X := freshPole K v t
  have xp := fresh_pos (K:=K) v tp
  let W := freshPole K v (1 - q.w d y)
  let f := d + mark x X + mark y W
  have ws := h.mono (g:=u) fun i _ => wle i
  have fs : Space b q x y u f := (ws.addMark x xp.le).slide _
  have wide : q.w f y = 1 := by simp [f,W,h.ne.symm]

  obtain ⟨N,large⟩ := ENNReal.exists_nat_mul_gt pos.ne'
    (ENNReal.mul_ne_top (by norm_num : (4:ℝ≥0∞) ≠ ⊤) (fin f))
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), (N:ℝ) * (S.card * (r*δ)) ≤ 1 :=
    (show Continuous (fun δ => (N:ℝ) * (S.card * (r*δ))) by fun_prop).continuousWithinAt.eventually
      (ge_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin,small] with δ d0 mul a U e eq le
  let Y := coin K S (r*δ)
  have yn : 0 < Y := coin_pos n (mul_pos rp d0)
  by_contra! bad
  refine large.not_ge ((mul_le_mul' le_rfl bad).trans ?_)
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [← nsmul_eq_mul]
  have k : Space b q x y u (e + mark y Y) := eq.symm ▸ (ws.slide U).slide Y
  refine (nsmul_le_nsmul_right (w.loss_beam k a.needle.pos a.needle.short a.tax yn le
    rfl xp.le (by rw [a.mass,fresh_width]; exact mass.le) (waive_leader w ch h.ne a.needle.nn
      a.needle.short (by simp) (Set.mem_insert ..) v
      (fun _ => fresh_coin out (mul_pos rp d0).le) tp)) N).trans ?_
  rw [show _ + mark x _ = f + mark y (U+Y-W) by
    rw [eq,map_sub,map_add]; unfold f; abel]
  refine w.weight_multiple fs.lit yn.le _ (Pole.width_nonneg yn.le)
    (by simp [wy]) N ?_
  rwa [wy,wide,zero_add,coin_width]

end Star

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
