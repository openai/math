module

public import OAI.NumberTheory.Langlands.BlochKato.Radar.JetLaws
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Reduction
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Prefix
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Cap
public import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI

/-!
# Cokernel lower line

Contact gives a primitive lower linear bound for a scalar step,
with bounded error. Such lower bounds interact well with
upper linear bounds elsewhere.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Model _root_.MeasureTheory Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

namespace Transverse

/-- Lower linear bound of slope a, in time t/s. -/
def Below (s : ℝ) (f : ℝ → ℝ≥0∞) (a : ℝ≥0∞) : Prop :=
  ∃ c < (⊤ : ℝ≥0∞), ∀ t, 0 ≤ t → e+ (t/s) * a ≤ f t + c

variable {s : ℝ} {f g : ℝ → ℝ≥0∞} {a b : ℝ≥0∞}

lemma Below.compare (h : Below s f a) (hs : 0 < s) (u : ∀ t, 0 ≤ t → f t ≤ e+ (t/s) * b) :
    a ≤ b := by
  obtain ⟨c,hc,h⟩ := h
  exact compare_slope hc fun n => by
    simpa [hs.ne'] using ((h (n*s) (by positivity)).trans (add_le_add (u _ (by positivity)) le_rfl))

lemma Below.mono (h : Below s f a) {d : ℝ≥0∞} (hd : d < ⊤) (u : ∀ t, 0 ≤ t → f t ≤ g t + d) :
    Below s g a := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨d+c,ENNReal.add_lt_top.mpr ⟨hd,hc⟩,fun t ht => by
    rw [← add_assoc]
    exact (h t ht).trans (add_le_add (u t ht) le_rfl)⟩

lemma Below.drop (h : Below s f (a+b)) (hb : b < ⊤)
    (u : ∀ t, 0 ≤ t → f t ≤ g t + e+ (t/s) * b) :
    Below s g a := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun t ht => ?_⟩
  rw [← ENNReal.add_le_add_iff_right (ENNReal.mul_lt_top (a := e+ (t/s)) ENNReal.ofReal_lt_top hb).ne,
    ← mul_add, add_right_comm]
  exact (h t ht).trans (add_le_add (u t ht) le_rfl)

end Transverse

namespace Radar.JetLaws

open Transverse

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {R : Radar F} [F.Sound] [AxisAPI] [RRAPI] {M : F.Model}
    {x : F.Generic} {p : Nat.Primes} {s t : ℝ} {d : B.D}
    (k : R.JetLaws)

include k

lemma triangle_tip (hm : M.Admissible) (hx : F.Regular x) (hp : p ∈ B.good) (z)
    (hs : 0 < s) (ht : 0 ≤ t) :
    R.j p z (M.tip x) (F.triangle p s t (M.tip x)) = e+ (rk x * t^2/(2*s)) := by
  simpa [sect_tip] using k.triangle hm (F.rr.regular_bot.cell hx bot_le) hp z hs ht

lemma triangle_all [BasicAPI] (hm : M.Admissible) (hp : p ∈ B.good) (z)
    (hs : 0 < s) (ht : 0 ≤ t) :
    R.j p z M.val (F.triangle p s t M.val) = e+ (t^2/(2*s)) := by
  simpa [F.basic.rk_top] using k.triangle_tip hm F.rr.regular_top hp z hs ht

lemma triangle_all_le [BasicAPI] (hm : M.Admissible) (hp : p ∈ B.good) (z)
    (hs : 0 < s) (t) :
    R.j p z M.val (F.triangle p s t M.val) ≤ e+ (t^2/(2*s)) := by
  rcases le_total t 0 with h|h
  · simp [F.triangle_nonpos p s h]
  exact (k.triangle_all hm hp z hs h).le

lemma contact_all (hm : M.Admissible) (hd : Cap d) (hp : p ∈ B.good) :
    ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s → ∀ t,
      R.j p z (F.triangle p s t (twist (-d) M).val)
        (F.triangle p s (t + B.foot z s d) M.val) = 0 := by
  simpa [F.ax.sect_all] using k.contact hm (F.rr.regular_bot.cell F.rr.regular_top bot_le)
    hd.nonneg hd.compact hp

lemma below_scalar [BasicAPI] (a : F.AdmFacts) (hm : M.Admissible) (hd : Cap d) (hp : p ∈ B.good) :
    ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s →
      Below s (cok (R.j p z) p s M.val (twist d M).val) (e+ (B.foot z s d)) := by
  have hn := a.twist hm d
  filter_upwards [k.contact_all hn hd hp] with z hz s hs
  let f := B.foot z s d
  have hf : 0 ≤ f := B.foot_nonneg z hs.le hd.nonneg
  refine ⟨e+ (f^2/(2*s)), ENNReal.ofReal_lt_top, fun t ht => ?_⟩
  have low : e+ (t^2/(2*s)) ≤ cok (R.j p z) p s M.val (twist d M).val t + e+ ((t-f)^2/(2*s)) := by
    have h := hz hs (t - B.foot z s d)
    rw [twist_neg,sub_add_cancel] at h
    rw [← k.triangle_all hn hp z hs ht,
      (R.j p z).split' (show M.val ≤ (twist d M).val from twist_ge hd.nonneg M)]
    exact add_le_add le_rfl (((R.j p z).anti_right_zero h).trans (k.triangle_all_le hm hp z hs _))
  change e+ (t/s) * e+ f ≤ _
  rw [← ENNReal.add_le_add_iff_right (show e+ ((t-f)^2/(2*s)) ≠ ⊤ from ENNReal.ofReal_ne_top)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    show t/s*f + (t-f)^2/(2*s) = t^2/(2*s) + f^2/(2*s) by field_simp; ring,
    ENNReal.ofReal_add (by positivity) (by positivity), add_right_comm (cok ..)]
  exact add_le_add low le_rfl

end Radar.JetLaws
end OAI.NumberTheory.Langlands.BlochKato
