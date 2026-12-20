module
public import OAI.NumberTheory.BSD.RADCOM.C11.SpectralSplit.Exhaust
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-!
# Bounded quartet: finiteness and optimizer selection

A tame valuation (slope bounds for increments from bottom and to top)
gives finite energy for each exposed degree. The EI law of the quartet
product is available in this case.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped Topology

variable {L : Type*} [RankLat L] {b d : Deg L ℝ} {s t : ℝ} {x y : L}

open Energy OAI.NumberTheory.ShaFiniteness
variable {i : Bool}

namespace Exposed

variable (h : Exposed b d i)
include h

lemma score_twist (hx : b.Reg x) (t : ℝ) : d.score t x = (twist b i).score t x := by
  unfold Deg.score
  rw [h.agree hx, twist_deg]

lemma hi_max (hb : Regular b) (t : ℝ) (hx : d.Reg x) :
    d.score t x ≤ d.score t ((twist b i).hi t) := by
  obtain ⟨y, hy, hm⟩ := h.max hb.full.bot (le_refl 0) t
  simp only [Deg.charge_zero] at hm
  apply (hm x hx).trans
  have g := hb.full_twist i
  rw [h.score_twist hy, h.score_twist (g.hi_reg t)]
  exact (g.opt_iff.mp (g.hi_opt t)).2 _ hy

lemma feasible (hb : Regular b) : d.Feasible where
  nonempty := ⟨_, h.reg hb.full.bot⟩
  bdd := ⟨_, fun _ hx => by simpa only [Deg.score, zero_mul, sub_zero] using h.hi_max hb 0 hx⟩

lemma hi_H (hb : Regular b) (t : ℝ) :
    d.H t = d.score t ((twist b i).hi t) :=
  ((h.feasible hb).opt_iff.mpr ⟨h.reg ((hb.full_twist i).hi_reg t), fun _ => h.hi_max hb t⟩).2.symm

lemma abs_inc (hb : Regular b) (hx : b.Reg x) (hy : b.Reg y) (hxy : x ≤ y) :
    |d.deg y - d.deg x| = b.deg y - b.deg x := by
  have ha : |sign i| = 1 := by cases i <;> simp [sign]
  rw [h.agree hx, h.agree hy, ← mul_sub, abs_mul, ha, one_mul,
    abs_of_nonneg (sub_nonneg.mpr (hb.mono hx hy hxy))]

omit h in
private lemma int_tail {f : ℝ → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hf : Continuous f) (hz : ∀ t, C < t → f t = 0) :
    IntegrableOn f (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hc]
  exact hf.integrableOn_Ioc.union
    (integrableOn_zero.congr_fun (fun t ht => (hz t ht).symm) measurableSet_Ioi)

lemma eFin (hb : Regular b) (htame : Tame b) (hd : d.EBase) : d.EFin := by
  obtain ⟨C, hc, he⟩ := htame
  have hf := h.feasible hb
  refine ⟨hd, (hd.small_iff_int hf).mpr
    ⟨int_tail hc hf.continuous_H ?_,
     int_tail hc (hf.continuous_put.comp continuous_neg) ?_⟩⟩
  · intro t ht
    apply le_antisymm _ (hd.H_nonneg hf t)
    rw [h.hi_H hb, Deg.score, sub_nonpos]
    have hx := (hb.full_twist i).hi_reg t
    have hr := h.abs_inc hb hb.full.bot hx bot_le
    rw [hd.deg_bot, hb.full.deg_bot, sub_zero, sub_zero] at hr
    exact (le_abs_self _).trans (hr.le.trans ((he _ hx).1.trans
      (mul_le_mul_of_nonneg_right ht.le (len_nonneg _))))
  · intro t ht
    apply le_antisymm _ (Deg.put_nonneg hf hd.top (-t))
    change d.put (-t) ≤ 0
    rw [Deg.put, h.hi_H hb]
    unfold Deg.score
    have hx := (hb.full_twist i).hi_reg (-t)
    have hr := h.abs_inc hb hx hb.full.top le_top
    have hs := (neg_le_abs _).trans (hr.le.trans ((he _ hx).2.trans
      (mul_le_mul_of_nonneg_right ht.le (sub_nonneg.mpr (len_mono le_top)))))
    linarith only [hs]

end Exposed

variable {B : Blocks} {v : Dims B} {X Y : Form v}
variable {D : Index → Deg L (Form v)}

lemma Quartet.eigood (q : Quartet b D X Y) (hb : Regular b) (htame : Tame b) :
    (prod D).EIGood 0 := by
  apply q.good
  intro j
  have hx := (q.first j).eFin hb htame ((q.base j).test q.xpos)
  have hy := (q.second j).eFin hb htame ((q.base j).test q.ypos)
  rw [Deg.test_add]
  exact (hx.add hy).small

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
