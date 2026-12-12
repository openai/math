module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.WidthLaw
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldPages
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Presentation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Gain
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# The mirror bound, from unfolding and the twist theorem

The lower bound is obtained as in `t:mirrorgain` (without explicit evaluation).
For downstream use we prove `MirrorBound`.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

variable [WidthLaw] [PriceHull] (hu : UnfoldPages)

section Double

variable {K : Type} [Field K] [Finite K] {T : ℝ} {K₀ K₁ S : Finset Plane}

def sites (K₁ S : Finset Plane) : Option K₁ → Pages S :=
  Twist.double Subtype.val revealSite S

omit [WidthLaw] [PriceHull] in
lemma not_number_field : ¬ NumberField K := fun _ => not_finite K

include hu in
/-- The unfolding lower bound on the doubled diagonal (in bits). -/
lemma lower (h : MirrorData T K₀ K₁ S) (p : TensorPrice.Price K Plane) (hd : p.d = dist)
    {t : Obj K (Pages S) → ℝ} (ht : Twist.Laws p t) :
    (mixed T K₀ K₁ + Flat.width K₁) * bits K ≤ t (Raw.label K (sites K₁ S) K).obj := by
  classical
  obtain ⟨r, h₁, h₂, htip, hprice⟩ := hu not_number_field h.controls p hd ht _
    (Raw.label_ne K (sites K₁ S) K)
  apply le_trans _ hprice
  have hr : Set.range (sites K₁ S) =
      (insert (page2 S revealSite) (K₁.image (page1 S)) : Finset (Pages S)) := by
    ext
    simp [Set.mem_range, sites, Twist.double, Option.exists, eq_comm]
  rw [r.label, ← WidthLaw.eq_width r _ _ hr]
  exact mul_le_mul_of_nonneg_right (mixed_le h p hd r h₁ h₂ htip) (bits_nonneg _)

end Double

omit [WidthLaw] [PriceHull] in
lemma pos_log_q {q : ℕ} [Fact q.Prime] : 0 < Real.log q :=
  Real.log_pos (by exact_mod_cast (Fact.out : q.Prime).one_lt)

variable (htwist : Twist.Statement)
include hu htwist

/-- The limit exists and is bounded below by the truncated angular integral,
for the normalized mirror cost `Cₙ / (n log q)`. -/
lemma mirror_limit {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane} (h : MirrorData T K₀ K₁ S) :
    ∃ z,
      (∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular)
        ≤ z ∧
      Tendsto (fun n =>
        (J.center (baseView q n S K₁ ⊔ View.copy revealSite permuted) -
         J.center (baseView q n S K₁)) / (n * Real.log q)) atTop (𝓝 z) := by
  have hk := h.subset h.origin
  have : Nonempty (↥K₁) := ⟨⟨0, hk⟩⟩
  have hb : revealSite ∉ S := fun hx => by
    have := h.lower _ hx
    norm_num [revealSite] at this
  let p := J.toTensorPrice not_number_field
  have hd : p.d = dist := J.toTensorPrice_d _
  obtain ⟨t, ht, lim⟩ := htwist h.controls p hd
  have bq : bits (ZMod q) = Real.log q / Real.log 2 := by
    rw [bits, Real.logb, Nat.card_zmod]
  have lq := pos_log_q (q := q)
  have l₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)

  refine ⟨t (Raw.label (ZMod q) (sites K₁ S) (ZMod q)).obj / bits (ZMod q) - Flat.width K₁,
    (truncated_le_mixed h).trans (le_sub_iff_add_le.mpr ?_), ?_⟩
  · exact (le_div_iff₀ (by rw [bq]; positivity)).mpr (lower hu h p hd ht)

  -- The limit formula for the twist gives exactly convergence of the revealed cost,
  -- after converting bits to nats and subtracting both independent diagonal prices.
  apply (((lim (Subtype.val : K₁ → Plane) _ hb (ZMod q)).div_const
    (bits (ZMod q))).sub_const (Flat.width K₁)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let y := rawAfter q n S K₁ revealSite
  have pr : p y.obj = J.real y.lay y.val / Real.log 2 :=
    J.toTensorPrice_apply _ y.lay y.val
  change ((p y.obj - _) / _) / _ - _ = _
  rw [pr, center_after J h.shared hk, center_base J h.shared hk,
    WidthLaw.plane p hd, bq, bits, Real.logb]
  field_simp
  ring

/-- Mirror bound from unfolding and twist. -/
public theorem mirrorBound_of : MirrorBound := by
  intro q _ J T K₀ K₁ S h
  obtain ⟨z, hz, ht⟩ := mirror_limit hu htwist J h
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one h.one_le
  have slack :=
    lt_of_lt_of_le (sub_lt_sub_left
      (div_lt_div_of_pos_right (by norm_num : (4 : ℝ) < 5) hT) _)
      ((full_le_truncated hT).trans hz)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (le_mem_nhds slack)] with n hn hle
  rw [← mul_assoc]
  exact (le_div_iff₀' (mul_pos (by positivity) pos_log_q)).mp hle

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
