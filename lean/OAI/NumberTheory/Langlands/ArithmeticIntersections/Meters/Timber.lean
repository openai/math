module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Line.LineDip

/-!
# Profiles and energy limits
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open MeasureTheory Set Filter Real
open scoped Topology

structure Timber where
  a : ℝ
  b : ℝ
  M : ℝ
  crest : Crest
  pos : 0 < a
  lt : a < b
  le : b ≤ M*a

namespace Timber

variable (t : Timber)

def lo := -log (t.M * t.a)
def hi := -log t.a

lemma one_lt : 1 < t.M :=
  lt_of_mul_lt_mul_right (by rw [one_mul]; exact t.lt.trans_le t.le) t.pos.le

lemma low : t.lo ≤ -log t.b := neg_le_neg (log_le_log (t.pos.trans t.lt) t.le)
lemma order : t.lo ≤ t.hi := t.low.trans (neg_le_neg (log_le_log t.pos t.lt.le))

lemma len : t.hi - t.lo = log t.M := by
  rw [hi,lo,log_mul (zero_lt_one.trans t.one_lt).ne' t.pos.ne']
  ring

def L (s : ℕ) := latch (t.crest.σ s) t.a t.b

def moment (n : ℕ) :=
  match t.crest with
  | .sharp => log (t.b/t.a)
  | .tent u => ∫ v in Ioc (-log t.b) (-log t.a), latch u t.a t.b v ^ n

lemma tends (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun s => ∫ v in Ioc t.lo t.hi, t.L s v ^ n) atTop (𝓝 (t.moment n)) := by
  have h s : (∫ v in Ioc t.lo t.hi, t.L s v ^ n) = ∫ v in Ioc (-log t.b) (-log t.a), t.L s v ^ n := by

    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc t.low le_rfl) ?_
    intro v hv
    rw [L,latch_eq_zero _ t.pos (t.pos.trans t.lt) (fun k => hv.2 (Ioo_subset_Ioc_self k)),zero_pow hn]
  simp only [h]
  unfold L moment
  cases t.crest with
  | sharp =>
    simpa [Crest.σ] using tendsto_latch t.pos t.lt.le (continuous_id'.pow n)
  | tent => exact tendsto_const_nhds

def profile (m h : ℝ) (s : ℕ) (v : ℝ) := m + h * t.L s v

lemma energy (m m' h h' : ℝ) :
    Tendsto (fun s => Line.energy t.lo t.hi (t.profile m h s) (t.profile m' h' s)) atTop
      (𝓝 (warmth (t.moment 2) (t.moment 1) (log t.M) (m-m') (h-h'))) := by
  unfold warmth
  refine ((((t.tends 2 (by decide)).const_mul _).add
    (((t.tends 1 (by decide)).const_mul _).const_mul _)).add_const _).congr fun s => ?_
  have hl n : IntegrableOn (fun v => t.L s v ^ n) (Ioc t.lo t.hi) :=
    ((continuous_latch ..).pow n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [show (m-m')^2 * log t.M = ∫ _ in Ioc t.lo t.hi, (m-m')^2 by
    rw [setIntegral_const, smul_eq_mul,volume_real_Ioc_of_le t.order,t.len,mul_comm]]

  rw [← integral_const_mul, ← integral_const_mul (h-h'), ← integral_const_mul,
    ← integral_add ((hl 2).const_mul _) (((hl 1).const_mul _).const_mul _),
    ← integral_add _ (integrable_const _)]
  · unfold Line.energy
    exact integral_congr_ae (.of_forall fun v => by simp only [profile]; ring)
  exact ((hl 2).const_mul _).add (((hl 1).const_mul _).const_mul _)

def fee (f g : ℝ → ℝ) (H : ℝ) :=
  (Line.fee t.lo t.hi f g H).toReal

def score (f g : ℝ → ℝ) (H : ℝ) :=
  4*H*(t.fee f g H - (t.fee f f 0 + t.fee g g 0)/2 - H*log t.M)

lemma base {B} {f} (hf : Line.Valid t.lo t.hi B f) :
    t.fee f f 0 = Line.cost t.lo t.hi f := by
  rw [fee, (Line.price t.order hf hf le_rfl).zero rfl,Line.gap_self]
  ring

def Bar (f : ℕ → ℝ → ℝ) := ∃ b, ∀ s, Line.Valid t.lo t.hi b (f s)

lemma Bar.score {t : Timber} {f g} (hf : t.Bar f) (hg : t.Bar g) {r}
    (e : Tendsto (fun s => Line.energy t.lo t.hi (f s) (g s)) atTop (𝓝 r))
    {H : ℕ → ℝ} (hH : Tendsto H atTop atTop) :
    Tendsto (fun s => t.score (f s) (g s) (H s)) atTop (𝓝 r) := by

  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  unfold Timber.score
  simp only [fun s => t.base (ha s), fun s => t.base (hb s), ← t.len]
  refine dip_limit (B := max a b) (g := fun s => Line.gap t.lo t.hi (f s) (g s)) hH e ?_
  filter_upwards [hH.eventually (eventually_ge_atTop 0)] with s hs
  exact Line.price t.order
    ⟨(ha s).continuous, fun u h => Icc_subset_Icc_right (le_max_left _ _) ((ha s).bound u h)⟩
    ⟨(hb s).continuous, fun u h => Icc_subset_Icc_right (le_max_right _ _) ((hb s).bound u h)⟩ hs

lemma bar {m h} (hm : 0 ≤ m) (hh : 0 ≤ h) : t.Bar (t.profile m h) := by
  refine ⟨m+h,fun _ => ⟨continuous_const.add (continuous_const.mul (continuous_latch ..)),fun _ _ =>
    ⟨add_nonneg hm (mul_nonneg hh (latch_nonneg ..)), ?_⟩⟩⟩
  exact add_le_add le_rfl (mul_le_of_le_one_right hh (latch_le ..))

lemma score_const {x y} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {H : ℕ → ℝ} (hH : Tendsto H atTop atTop) :
    Tendsto (fun s => t.score (fun _ => x) (fun _ => y) (H s)) atTop (𝓝 (log t.M * (x-y)^2)) := by
  apply Bar.score ⟨x,fun _ => .const ⟨hx,le_rfl⟩⟩ ⟨y,fun _ => .const ⟨hy,le_rfl⟩⟩ _ hH
  rw [Line.energy_const t.order,t.len]
  exact tendsto_const_nhds

end Timber
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
