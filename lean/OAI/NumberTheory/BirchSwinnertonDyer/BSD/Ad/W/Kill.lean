module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.EnergyCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Standard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Impl.Collar

/-!
# Killing estimate for dense samples

At small spacing `h`, a `Shape` sample has centers dense within h³
and contains a ball radius h¹³ at each center.
Bounded discrepancies, subharmonic when positive and nonpositive on holes,
are then ≤ h¹⁰ in the interior (`kill`).

Proof: each point near a hole enjoys a fixed fractional gain from the
maximum in an O(h) ball, by the log barrier. Use this at a point maximizing
(discrepancy)*(distance to boundary)¹¹.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W

section
variable {S : Type} [MetricSpace S] [Surface S]

/-- Geometry of samples at scale h. Radius `h^3` through the depth-two disks,
centers `h^3`-dense, and each hole contains a ball of radius `h^13`. -/
structure Shape (s : Sample S) (h : ℝ) : Prop where
  pos : 0 < h
  lt : h < 1
  cover (x : S) : ∃ i, dist x (s.center i) ≤ h^3
  room : s.H.Room (Real.exp 2)
  radius (i) (z) : ‖z‖ ≤ Real.exp 2 → dist ((s.H.hole i).map z) (s.center i) ≤ h^3
  inner (i) : closedBall (s.center i) (h^13) ⊆ (s.H.hole i).disk

/-- Thin sample: additionally radius ≤ h¹¹ while card ≤ h⁻⁹. -/
structure Thin (s : Sample S) (h : ℝ) : Prop extends Shape s h where
  small (i) (z) : ‖z‖ ≤ Real.exp 2 → dist ((s.H.hole i).map z) (s.center i) ≤ h^11
  card : Nat.card s.ι * h^9 ≤ 1

variable {s : Sample S} {h : ℝ}

lemma Shape.ball (hs : Shape s h) (i) :
    (s.H.hole i).disk ⊆ closedBall (s.center i) (h^3) :=
  image_subset_iff.mpr fun z hz => hs.radius i z
    ((mem_closedBall_zero_iff.mp hz).trans (Real.one_le_exp (by norm_num)))

lemma Thin.ball (hs : Thin s h) (i) :
    (s.H.hole i).disk ⊆ closedBall (s.center i) (h^11) :=
  image_subset_iff.mpr fun z hz => hs.small i z
    ((mem_closedBall_zero_iff.mp hz).trans (Real.one_le_exp (by norm_num)))

end

abbrev tiny : Filter ℝ := 𝓝[>] (0 : ℝ)

lemma tiny_Ioo {x : ℝ} (hx : 0 < x) : ∀ᶠ h in tiny, 0 < h ∧ h < x :=
  Ioo_mem_nhdsGT hx

lemma tiny_tendsto : Tendsto id tiny (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma tiny_pow (k : ℕ) (hk : k ≠ 0 := by positivity) :
    Tendsto (fun h => h^k) tiny (𝓝 0) := by
  simpa [hk] using tiny_tendsto.pow k

lemma tiny_dom (C : ℝ) (a b : ℕ) (hab : b < a := by decide) :
    ∀ᶠ h in tiny, C * h^a ≤ h^b := by
  obtain ⟨k, hk, rfl⟩ := exists_pos_add_of_lt' hab
  have ht : Tendsto (fun h => C*h^k) tiny (𝓝 0) := by
    simpa using (tiny_pow k hk.ne').const_mul C
  filter_upwards [tiny_Ioo zero_lt_one, ht.eventually (ge_mem_nhds zero_lt_one)]
    with h hh h'
  rw [add_comm b, pow_add, ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hh.1.le _) h'

private lemma log_gain {h : ℝ} (hp : 0 < h) (hl : h < 1)
    {ε D : ℝ} (hD : 0 ≤ D) {f : ℂ → ℝ}
    (hc : ContinuousOn f (closedBall 0 h))
    (hf : ∀ z ∈ closedBall 0 h, ε < f z → SubAt f z)
    (hi : ∀ z ∈ closedBall 0 (h^14), f z ≤ ε)
    (ho : ∀ z ∈ closedBall 0 h, f z ≤ ε + D)
    {z} (hz : z ∈ closedBall 0 (h^2)) :
    f z ≤ ε + (12/13)*D := by
  have hg := Real.log_neg hp hl
  let A := D / (-13*Real.log h)
  have hA : 0 ≤ A := div_nonneg hD (by linarith)
  have he := div_mul_cancel₀ D (show -13*Real.log h ≠ 0 by linarith)
  change A * _ = D at he
  refine (Impl.disk_barrier (by positivity) hA
    (pow_le_pow_of_le_one hp.le hl.le (by decide)) (by nlinarith)
    hc (fun z hz => hf _ hz.le) hi ?_ hz).trans ?_
  · intro z hz
    rw [Real.log_pow]
    exact (ho z (sphere_subset_closedBall hz)).trans (by push_cast; linarith)
  · rw [Real.log_pow, Real.log_pow]
    linarith

variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S]

variable (S) in
private lemma local_gain :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ h in tiny, ∀ s : Sample S, Shape s h →
      ∀ (p : S) (f : S → ℝ) (ε D : ℝ), 0 ≤ D →
      ContinuousOn f (closedBall p (B*h)) →
      (∀ z ∈ closedBall p (B*h), ε < f z → z ∈ s.H.free ∧ SubAt f z) →
      (∀ z ∈ closedBall p (B*h), f z ≤ ε + D) →
      f p ≤ ε + (12/13)*D := by
  obtain ⟨K,hK,hstd⟩ := compact_standard (isCompact_univ (X:=S)) zero_lt_one
  refine ⟨K+1, by positivity, ?_⟩
  filter_upwards [tiny_dom K 3 2, tiny_dom K 14 13] with h hlo hhi s hs p f ε D hD hc hf hb
  obtain ⟨i,hi⟩ := hs.cover p
  obtain ⟨c,he,hs'⟩ := hstd (s.center i) trivial
  rw [← he] at hi
  have hd : MapsTo c (closedBall 0 h) (closedBall p ((K+1)*h)) := by
    refine mapsTo_iff_image_subset.mpr ((hs'.outer hs.lt.le).trans (closedBall_subset_closedBall' ?_))
    rw [dist_comm]
    linarith [pow_le_of_le_one hs.pos.le hs.lt.le (show 3 ≠ 0 by decide)]
  have hh := c.hol.mono ((closedBall_subset_closedBall hs.lt.le).trans hs'.domain)
  obtain ⟨z,hz,rfl⟩ := hs'.inner (pow_le_one₀ hs.pos.le hs.lt.le)
    ((mul_le_mul_of_nonneg_left hi K.2).trans hlo)
  refine log_gain hs.pos hs.lt hD (hc.comp hh.continuousOn hd)
    (fun w hw h => (hf _ (hd hw) h).2.comp (hh w hw)) ?_ (fun _ hw => hb _ (hd hw)) hz
  intro w hw
  have hw' := closedBall_subset_closedBall
    (pow_le_of_le_one hs.pos.le hs.lt.le (by decide)) hw
  by_contra! hl
  have hn := hs'.outer (pow_le_one₀ hs.pos.le hs.lt.le) (mem_image_of_mem _ hw)
  rw [he] at hn
  exact s.H.mem_free.mp (hf _ (hd hw') hl).1 i
    (hs.inner i (closedBall_subset_closedBall hhi hn))

private lemma near_weight {r t a b : ℝ} (hr : 0 < r) (ht : (255/256)*r ≤ t)
    (ha : 0 < a) (h : t^11*b ≤ r^11*a) :
    b ≤ (16/15)*a := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [← mul_le_mul_iff_right₀ (pow_pos ht' 11)]
  refine h.trans ?_
  calc
    _ ≤ ((255/256)*r)^11 * ((16/15)*a) := by
      rw [mul_pow, mul_mul_mul_comm]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    _ ≤ _ := by gcongr

def Suppressed (s : Sample S) (h R D : ℝ) : Prop :=
  ∀ (x : S) (f : S → ℝ) (ε : ℝ),
    ContinuousOn f (closedBall x R) →
    (∀ z ∈ closedBall x R, ε < f z → z ∈ s.H.free ∧ SubAt f z) →
    (∀ z ∈ closedBall x R, f z ≤ ε + D) →
    f x ≤ ε + h^10

variable (S) in
lemma kill {R : ℝ} (hR : 0 < R) (D : ℝ) :
    ∀ᶠ h in tiny, ∀ s : Sample S, Shape s h → Suppressed s h R D := by
  obtain ⟨B,hB,hg⟩ := local_gain S
  have hend : ∀ᶠ h in tiny, (256*(B*h))^11 * D ≤ R^11 * h^10 := by
    filter_upwards [tiny_dom ((256*B)^11 * D / R^11) 11 10] with h hd
    rw [div_mul_eq_mul_div, div_le_iff₀' (pow_pos hR _)] at hd
    rw [← mul_assoc, mul_pow, mul_right_comm]
    exact hd
  filter_upwards [hg,hend] with h hg hend s hs x f ε hc hf hb
  have hx := mem_closedBall_self (x:=x) hR.le
  let w z := R - dist z x
  have hw : Continuous w := by unfold w; fun_prop
  obtain ⟨p,hp,hmax⟩ := isClosed_closedBall.isCompact.exists_isMaxOn ⟨_,hx⟩
    ((hw.continuousOn.pow 11).mul (hc.sub (continuousOn_const (c:=ε))))
  have hp' : 0 ≤ w p := sub_nonneg.mpr hp
  suffices hle : w p ^ 11 * (f p - ε) ≤ R^11 * h^10 by
    have hx' : w x = R := by simp [w]
    rw [add_comm, ← sub_le_iff_le_add, ← mul_le_mul_iff_right₀ (pow_pos hR 11)]
    simpa [hx'] using ((hmax hx).trans hle)
  have := hs.pos
  rcases le_or_gt (f p - ε) 0 with hpe|hpe
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hpe).trans (by positivity)
  rcases le_or_gt (w p) (256*(B*h)) with hl|hl
  · apply le_trans _ hend
    gcongr
    linarith [hb p hp]
  have hp'' : 0 < w p := lt_trans (show 0 < 256*(B*h) from by positivity) hl
  have hw' z (hz : z ∈ closedBall p (B*h)) : (255/256)*w p ≤ w z := by
    unfold w at *
    linarith [dist_triangle z p x, mem_closedBall.mp hz]
  have hsub : closedBall p (B*h) ⊆ closedBall x R :=
    fun z hz => sub_nonneg.mp (show 0 ≤ w z from le_trans (by positivity) (hw' z hz))
  have h := hg s hs p f ε ((16/15)*(f p - ε)) (by positivity) (hc.mono hsub)
    (fun z hz => hf z (hsub hz)) (fun z hz =>
      sub_le_iff_le_add'.mp (near_weight hp'' (hw' z hz) hpe (hmax (hsub hz))))
  linarith only [h,hpe]

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
