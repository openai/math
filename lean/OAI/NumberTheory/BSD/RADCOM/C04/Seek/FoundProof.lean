module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Evaluate
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Launch
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Required
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Sound
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Catalog
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Basic

/-!
# Saturating the fixed-generator calls
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open Filter Topology Real OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C04.Join

namespace Expedition

variable {E : Curve} {g : ℕ} {e : Expedition E g}

/-- Actual call in clipped lift, in trial units. -/
private def tender (e : Expedition E g) (z : ℝ) (f : Target E g) (u : ℝ) (i : SeekIdx g) : ℝ :=
  gap ((e.trial z).roll (e.test z f) 0 (u+1) i) (anchor u) / len ((e.trial z).C i)

private lemma watch_eq (z : ℝ) (f : Target E g) {u : ℝ} (hu : 0 ≤ u) (i : SeekIdx g)
    (hp : 0 < len ((e.trial z).C i)) :
    e.watch f u i z = e.rank i z * (1 - e.tender z f u i) := by
  unfold watch Play.watch Play.hcut
  rw [gap_strike _ _ hu, ← match_gen e z f i]
  unfold tender
  change (len ((e.trial z).C i) - gap ((e.trial z).roll (e.test z f) 0 _ i) _) / e.weight i =
    len ((e.trial z).C i) / e.weight i * _
  field_simp

namespace Ok
variable (h : e.Ok) {f : Target E g}
include h

private lemma gen_call [Catalog] (hf : f.Allowed e.W) (z : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∀ᶠ i in seekFilter g, gap (e.test z f i.2) (anchor u) = f.call e.W u := by
  filter_upwards [h.ready, h.fits hf] with i hi hfit
  trans gap (canonical (f.val (e.stage i.2).S)) (canonical (anchor u))
  · rw [canonical_anchor]; rfl
  rw [gap_canonical]
  exact Catalog.call _ hi.toBasic f hf hfit u hu

variable [Navigate]

private lemma gen_cap (hf : f.Allowed e.W) (z : ℝ) :
    (e.trial z).bounds (e.test z f) 0 1 :=
  (h.sound hf).mono fun _ hi => cap_canonical.mpr hi.cap

private lemma gen_band (hf : f.Allowed e.W) (z : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (e.trial z).bounds (e.test z f) 0 (u+1) :=
  (h.gen_cap hf z).mono le_rfl (le_add_of_nonneg_left hu)

variable [Advance] [Bins] [Search.Required]

private lemma rank_pos (z : ℝ) :
    ∀ᶠ i in seekFilter g, 0 < e.rank i z :=
  (h.rank_limit z).eventually (lt_mem_nhds (exp_pos _))

private lemma scale_le (z : ℝ) {a b : SeekIdx g → ℝ} (le : a ≤ᵃ[seekFilter g] b) :
    (fun i => e.rank i z * a i) ≤ᵃ[seekFilter g] (fun i => e.rank i z * b i) :=
  le.mul_of_bdd ((h.rank_pos z).mono fun _ hi => hi.le) (h.rank_limit z).isBoundedUnder_le

variable [Orders]

private lemma glue {a b : Target E g} (hf : f.Allowed e.W)
    (ha : a.Allowed e.W) (hb : b.Allowed e.W) {u : ℝ} (hu : 0 ≤ u)
    (z : ℝ)
    (sum : ∀ᶠ i in seekFilter g, cadd (e.test z a i.2) (e.test z b i.2) = e.test z f i.2) :
    (fun i => e.watch f u i z) ≤ᵃ[seekFilter g]
      (fun i => e.watch a u i z + e.watch b u i z + exp (-z) * (-1)) := by
  let x : (e.trial z).Test := fun n => cadd (e.test z a n) (e.test z b n)
  have hx : (e.trial z).bounds x 0 (u+1) := by
    filter_upwards [sum, h.gen_band hf z hu] with i heq hcap
    dsimp only [x]
    exact heq.symm ▸ hcap
  have le : (fun i => e.tender z a u i + e.tender z b u i) ≤ᵃ[seekFilter g]
      e.tender z f u := by
    refine ((h.trial_sound z).super_call (h.gen_band ha z hu) (h.gen_band hb z hu) hx hu).trans
      (.of_eventually ?_)
    filter_upwards [sum] with i heq
    simp only [tender, Trial.roll, Trial.raw, heq, le_refl]
  apply ((h.scale_le z le).add (h.rank_limit z).ge_ale).mono_sub
  filter_upwards [h.len_pos z] with i hp
  rw [watch_eq z _ hu i hp, watch_eq z _ hu i hp, watch_eq z _ hu i hp]
  exact le_of_eq (by ring)

variable [Catalog]

private lemma sharp (hf : f.Allowed e.W) {u : ℝ} (hu : 0 ≤ u) :
    Offer (seekFilter g) (g+1) (e.watch f u) (1 - f.call e.W u) := by
  have t : Tendsto (fun k : ℕ => 1 - exp (-f.width / 2^k) * f.call e.W u)
      atTop (𝓝 (1 - f.call e.W u)) := by
    have s : Tendsto (fun k : ℕ => exp (-f.width / 2^k)) atTop (𝓝 1) :=
      (exp_zero ▸ (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).rexp)
    simpa only [one_mul] using tendsto_const_nhds.sub (s.mul_const (f.call e.W u))
  refine Offer.closed t ?_
  clear t
  intro k
  induction k generalizing f with
  | zero => simpa using h.first_offer hf hu
  | succ k ih =>
    rcases f.width_nonneg.eq_or_lt with zero | pos
    · simpa [← zero] using h.first_offer hf hu
    obtain ⟨a,b,ha,hb,wa,wb,add,sum⟩ := Catalog.halves f hf pos
    rw [show 1 - _ * _ = (1 - exp (-a.width / 2^k) * a.call e.W u) +
                 (1 - exp (-b.width / 2^k) * b.call e.W u) + (-1) from ?_]
    · refine (((ih ha).add (ih hb)).add (Offer.exponential _)).of_ale fun z =>
        h.glue hf ha hb hu z ?_
      filter_upwards [h.ready, h.fits hf] with i hi hfit
      exact (canonical_cadd _ _).symm.trans
        (congrArg canonical (sum _ hi.toBasic rfl hfit).symm)
    · rw [wa, wb, add, pow_succ', ← neg_div, div_div]
      ring

private lemma watch_limit (hf : f.Allowed e.W) {u : ℝ} (hu : 0 ≤ u) (z : ℝ) :
    Tendsto (fun i => e.watch f u i z) (seekFilter g) (𝓝 (exp (-z) * (1 - f.call e.W u))) := by
  refine (h.sharp hf hu).saturate (fun t => ?_) (h.watch_anti f u)
  have low : (fun _ => 1 - f.call e.W u) ≤ᵃ[seekFilter g] (fun i => 1 - e.tender t f u i) := by
    apply ((h.trial_sound t).call_bound (h.gen_band hf t hu) u).mono_sub
    filter_upwards [h.gen_call hf t hu] with i hi
    rw [hi, tender, sub_sub_sub_cancel_left]
  refine ((h.rank_limit t).mul_const _).ge_ale.trans ((h.scale_le t low).trans (.of_eventually ?_))
  filter_upwards [h.len_pos t] with i hp using (watch_eq t f hu i hp).ge

private lemma tender_limit (hf : f.Allowed e.W) {u : ℝ} (hu : 0 ≤ u) (z : ℝ) :
    Tendsto (e.tender z f u) (seekFilter g) (𝓝 (f.call e.W u)) := by
  have lim := (tendsto_const_nhds (x := 1)).sub
    ((h.watch_limit hf hu z).div (h.rank_limit z) (exp_pos _).ne')
  rw [mul_div_cancel_left₀ _ (exp_pos _).ne', sub_sub_cancel] at lim
  refine lim.congr' ?_
  filter_upwards [h.len_pos z, h.rank_pos z] with i hp rp
  simp only [Pi.div_apply]
  rw [watch_eq z _ hu i hp, mul_div_cancel_left₀ _ rp.ne', sub_sub_cancel]

private lemma good (hf : f.Allowed e.W) (z : ℝ) : (e.trial z).Good (e.test z f) := by
  refine (h.trial_sound z).good_of_call_and_order (h.gen_cap hf z) (fun u hu _ => ?_)
    (fun hc hx he => h.gen_order hf z hc hx he)
  exact ALE.trans (ALE.of_eventually ((h.gen_call hf z hu).mono fun _ hi => hi.le))
    ((h.tender_limit hf hu z).ge_ale.trans
      ((h.trial_sound z).call_roll (h.gen_band hf z hu) (h.gen_cap hf z) u))

private lemma found : Found e.p e.W e.ε (e.U 0) := by
  have scale : ∀ᶠ i in seekFilter g, 1 ≤ lam i.2 i.1 := by
    filter_upwards [h.ready] with i hi
    refine le_trans (Real.one_le_rpow ?_ (by norm_num)) hi.lam_lo
    rw [← cast_Tn]; exact_mod_cast Tn_pos g _
  refine ⟨h.trial_sound 0, fun s hs => h.good (f := .sim s) hs 0,
    fun q hq => h.good (f := .digit q) hq 0, scale, ?_⟩
  have lim := h.rank_limit 0
  rw [neg_zero, exp_zero] at lim
  filter_upwards [h.starts, h.wt_pos, h.len_pos 0, scale,
    lim.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with i hi hw hl hs hr
  refine hi.height.trans (WithTop.coe_le_coe.mpr ?_)
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_mul_of_one_le_left hl.le hs)) (h.ε_pos _).le
  simpa only [mul_one_div] using (le_div_iff₀' hw).mp hr

end Ok
end Expedition

public theorem foundAPI [Navigate] [Advance] [Bins] [Search.Required]
    [Orders] [Catalog] [Launch] : FoundAPI where
  find p R W C hR hW hp ε hε :=
    Expedition.reduce p R W C hR hW hp ε hε fun _ he => he.found

end OAI.NumberTheory.BSD.RADCOM.Find
