module
public import OAI.NumberTheory.HeckeWeil.T.Bridge.Sector

/-!
# Finite-hub rectangular bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

open Mosaic Gen Gen.Ctx
open Shuttle (front sep_front)

namespace Bottleneck

variable {X I R K : Type} [Finite X] [Field K]
variable {n : ℕ} {r : ℝ} {s : Finset Plane}

lemma cap_mono (h : Nat.card X ≤ Nat.card I) [Nonempty X] : capacity X ≤ capacity I :=
  Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr h)

lemma count [Nonempty R] (b : X → I) (w : I → ℝ)
    (hw : ∑ᶠ x, Real.exp (-w (b x)) ≤ Nat.card R) (m : Pattern b n) :
    capacity (Col m) ≤ n * capacity R + m.mark (w ∘ b) := by
  let := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype] at hw
  let p (_i : Fin n) (x : X) := Real.exp (-w (b x))
  have mass (y : Col m) : ∏ i, p i (y.val i) = Real.exp (-m.mark (w ∘ b)) := by
    have hs : (View.copy (0 : Plane) b).Score (w ∘ b) :=
      .site 0 (fun _ _ h => congrArg w (h rfl))
    rw [← Marginal.on hs y.property]
    simp [p, ← Real.exp_sum, tsumScore]
  have : Nat.card (Col m) * Real.exp (-m.mark (w ∘ b)) ≤ (Nat.card R : ℝ) ^ n := calc
    _ = ∑ y : Col m, ∏ i, p i (y.val i) := by simp [mass, Nat.card_eq_fintype_card]
    _ ≤ ∑ y : Fin n → X, ∏ i, p i (y i) := by
      rw [← Finset.sum_image (f := fun y : Fin n → X => ∏ i, p i (y i))
        Subtype.val_injective.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
    _ = ∏ i, ∑ x, p i x := by simp [Finset.prod_univ_sum]
    _ ≤ _ := by
      simpa [p] using pow_le_pow_left₀ (by positivity) hw n
  have hpos : (0 : ℝ) < Nat.card (Col m) := Nat.cast_pos.mpr Nat.card_pos
  have l := Real.log_le_log (by positivity) this
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at l
  unfold capacity
  linarith

/-- The bridge pays the archimedean hub premium. If the column count fell
short of the row count, that shortfall times the displacement can itself be
paid for by hub-gain error. -/
lemma charge {n w j m hot d t u D x R Δ : ℝ}
    (hn : 0 < n) (hw : 0 ≤ w) (hd : 0 < d) (ht : 0 < t) (hu : 0 ≤ u)
    (bridge : w * n * (m - u) - n * hot ≤
      (2 * d * w - t / 2 + t ^ 2 / d) * max (n * R) D)
    (gain : n * (m - j - u) ≤ 2 * d * D)
    (count : D ≤ n * (R + Δ))
    (cl : D ≤ n * x)
    (row : R ≤ x) :
    w * j - hot + t / 2 * R ≤
      w * (2 * d * Δ + 2 * u + 2 * |j + 2 * d * R - m|) + t ^ 2 / d * x := by
  have dev := mul_le_mul_of_nonneg_left (le_abs_self (j + 2 * d * R - m)) hn.le
  have top : 2 * d * max (n * R) D ≤ 2 * d * n * (R + Δ) + n * (u + |j + 2 * d * R - m|) := by
    rcases le_total (n * R) D with h | h
    · rw [max_eq_right h]
      have nn : 0 ≤ n * (u + |j + 2 * d * R - m|) := by positivity
      linear_combination 2 * d * count + nn
    · rw [max_eq_left h]; linear_combination 2 * d * count + gain + dev
  have mid : max (n * R) D ≤ n * x := max_le (by gcongr) cl
  apply le_of_mul_le_mul_left _ hn
  linear_combination bridge + w * top + w * dev + t / 2 * le_max_left (n * R) D + t ^ 2 / d * mid

variable [Finite I] [Finite R] {g : Gen K R} {b : g.X → I}

variable [NumberField K] [Nonempty R] {H : ExactPrice Site K}
variable {t : ℝ} {ht : 0 < t} (τ : Thermal H big ht)
variable {S : Finset (Place K)}

/-- Sum of local weighted hub quotes. -/
def hot (S : Finset (Place K)) (g : Gen K R) (r J : ℝ) :=
  ∑ v ∈ S, v.weight * (τ.localLaw v).hubReal r (g.map (emb v)) J

lemma thermal (hg : g.Full) (tile : g.TilesBy b) (hs : g.In s) (hn : 0 < n)
    {m : Pattern b n} (ne : cargo g m ≠ 0) (r J : ℝ) :
    (∑ v ∈ S, v.weight * (τ.localLaw v).cash (small g m r J) (emb v ∘ cargo g m)) +
      weight S * ink g m ≤ n * hot τ S g r J + weight S * (n * loss r t s I) := by
  rw [hot, weight, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_left_comm _ v.weight, ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.weight_pos.le
  have map : emb v ∘ cargo g m = cargo (g.map (emb v)) (b := b) m := by
    ext; simp [cargo, Gen.map]
  rw [map]
  have hc : (localTariff v ht).c ≤ t := by
    rw [Tariff.c, localTariff_lam]
    split <;> linarith
  exact upper (g.map (emb v)) (b := b) m ⟨tile.tiles, tile.tag, tile.const⟩ hs hn hc
    (hg.map _).tensor_ne_zero (map ▸ emb_ne v ne) (τ.localLaw v) r J

omit [NumberField K] [Finite I] in
lemma recount (H : ExactPrice Site K) (hg : g.Full) (tile : g.TilesBy b) (hn : 0 < n)
    {m : Pattern b n} (ne : cargo g m ≠ 0) (r M ε : ℝ)
    (good : n * (H.law.hubReal r g M - ε) ≤ H.law.cash (plain g m r M) (cargo g m) + ink g m)
    (w : I → ℝ) (hw : ∑ᶠ x, Real.exp (-w (b x)) ≤ Nat.card R)
    {η : ℝ} (hη : 0 < η) {u : g.X → ℝ} (hu : g.view.Score u)
    (eqn : ∀ x, u x = g.s x + η * w (b x)) :
    capacity (Col m) ≤ n * (capacity R +
      (H.law.hubReal r (g.rescore u hu) M - H.law.hubReal r g M + ε) / η) := by
  have tile' : (g.rescore u hu).TilesBy b := by
    refine ⟨tile.tiles, tile.tag, fun x y e => ?_⟩
    exact (eqn x).trans <|
      (congrArg₂ (fun a j => a + η * w j) (tile.const e) e).trans (eqn y).symm
  have stamp : ink (g.rescore u hu) (b := b) m = ink g m + η * m.mark (w ∘ b) := by
    simp [ink, Marginal.mark, tsumScore, rescore, eqn, Finset.sum_add_distrib, Finset.mul_sum]
  have q := base_upper (g.rescore u hu) (b := b) m tile' hn hg.tensor_ne_zero ne H.law r M
  rw [stamp] at q
  change H.law.cash (plain g m r M) (cargo g m) + _ ≤ _ at q
  refine (count b w hw m).trans ?_
  rw [mul_add, add_le_add_iff_left, ← mul_div_assoc, le_div_iff₀ hη]
  linear_combination q + good

lemma loss_nn (r : ℝ) (ht : 0 < t) (s : Finset Plane) (I : Type) :
    0 ≤ loss r t s I :=
  mul_nonneg (tariffUnit_nonneg _ ht.le _) (Real.log_natCast_nonneg _)

lemma finite_hub (r : ℝ) (hS : Admissible S) (hg : g.Full) (hs : g.In s)
    (hint : ∀ v : Place K, v ∉ S → ∀ i x, v.abv (g.T i x) ≤ 1)
    (tile : g.TilesBy b) (w : I → ℝ) (hw : ∑ᶠ x, Real.exp (-w (b x)) ≤ Nat.card R)
    {η : ℝ} (hη : 0 < η) {u : g.X → ℝ} (hu : g.view.Score u)
    (eqn : ∀ x, u x = g.s x + η * w (b x)) {d : ℝ} (hd : 0 < d) (J M : ℝ) (eq : M = J + 2 * d)
    {ε : ℝ} (he : 0 < ε) :
    weight S * H.law.hubReal r g J - hot τ S g r J + t / 2 * capacity R ≤
      weight S * (2 * d * ((H.law.hubReal r (g.rescore u hu) M - H.law.hubReal r g M + ε) / η) +
        2 * (ε + 2 * loss r t s I) +
        2 * |H.law.hubReal r g J + 2 * d * capacity R - H.law.hubReal r g M|) +
      t ^ 2 / d * capacity g.X := by
  obtain ⟨n, hn, m, ne, good⟩ := pick g tile hg.tensor_ne_zero H.toPrice r M he
  change n * (H.law.hubReal _ _ _ - ε) ≤ H.law.cash _ _ + _ at good
  have hc : (Tariff.cold K).c ≤ t := by simpa [Tariff.c, Tariff.cold] using ht.le
  have scrubbed : n * (H.law.hubReal r g M - ε - loss r t s I) ≤
      H.law.cash (small g m r M) (cargo g m) + ink g m := by
    have dwn : -(n * loss r t s I) ≤
        H.law.cash (small g m r M) (cargo g m) - H.law.cash (plain g m r M) (cargo g m) :=
      (abs_le.mp (gap m H.law hc g.sep hs tile.tag r M ne)).1
    linear_combination good + dwn
  have hr := (rect m g.sep tile.tiles).push (cloud r)
  have lo := loss_nn r ht s I
  refine charge (D := capacity (Col m)) (Nat.cast_pos.mpr hn) (weight_nn _) hd ht
    (by positivity) ?_ ?_ (recount H hg tile hn ne r M ε good w hw hη hu eqn) ?_
      (cap_mono hg.card_le)
  · have snd : Sound S (cargo g m) := by
      refine ⟨ne, fun v o x => ?_⟩
      rw [cargo, map_prod]
      exact Finset.prod_le_one₀ (fun _ _ => v.abv.nonneg _) (fun _ _ => hint v o ..)
    have move := Shuttle.rectangle τ hS snd hd (δ := hub d)
      (by rw [norm_hub, abs_of_pos hd]) hr (hub J)
    have step : hub J + hub d + hub d = hub M := by
      rw [eq, two_mul, ← add_assoc]
      change WithLp.toLp 2 (J + d + d, ((0 : Plane) + 0) + 0) = _
      rw [zero_add, zero_add]; rfl
    rw [step, show capacity (Rows n R) = _ from cap_pow R n] at move
    refine le_trans ?_ move
    change _ ≤ τ.debt S (small g m r J) (small g m r M) _
    unfold Thermal.debt
    linear_combination thermal τ (S := S) hg tile hs hn ne r J +
      mul_le_mul_of_nonneg_left scrubbed (weight_nn S)
  · have cg : H.law.cash (small g m r M) (cargo g m) ≤
        H.law.cash (small g m r J) (cargo g m) +
          dist (hub J) (hub M) * capacity (Col m) :=
      Shuttle.cap_gain H hr ne (hub J) (hub M)
    rw [dist_hub, show |J - M| = 2 * d by rw [abs_of_nonpos (by linarith)]; linarith] at cg
    linear_combination cg + scrubbed + upper g m tile hs hn hc hg.tensor_ne_zero ne H.law r J
  · rw [← cap_pow]
    exact cap_mono (Nat.card_le_card_of_injective _ Subtype.val_injective)

end Bottleneck

end OAI.NumberTheory.HeckeWeil.T
