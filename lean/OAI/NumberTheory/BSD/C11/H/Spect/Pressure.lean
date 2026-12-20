module

public import OAI.NumberTheory.BSD.C11.H.Spect.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint
import OAI.NumberTheory.BSD.C03.Slope.TiltBasic
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Spectator interval principle

If adjoining a whole spectator (right factor with degree zero on its
regular cuts) doesn't change interval calls except for rank scaling,
the same applies on any regular spectator *interval*.

Proof: pass from whole spectator to sub then quotient, via the
finite-difference criterion below. We need no closedness, just upper
semicontinuity at the regular endpoints in question.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.Rect.Spect
open HeckeWeil.AR Filter
open scoped Topology

/-! ## Finite differences -/

/-- Iterating an inequality for q(t)−q(t+h) bounded by the previous
difference of another function f, we get monotonicity of q−f. -/
private theorem differences (q f : ℝ → ℝ) (x y : ℝ) (hf : Continuous f)
    (step : ∀ (n : ℕ) (_ : 0 < n) (t : ℝ), let h := (y - x) / n
      q t - q (t+h) ≤ f (t-h) - f t) :
    q x - f x ≤ q y - f y := by
  let h (n : ℕ) := (y-x) / (n : ℝ)
  have lim (t : ℝ) : Tendsto (fun n => q t - f (t - h n)) atTop (𝓝 (q t - f t)) := by
    have hh : Tendsto h atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n => t - h n) atTop (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hh
    exact tendsto_const_nhds.sub (hf.continuousAt.tendsto.comp ht)
  apply le_of_tendsto_of_tendsto (lim x) (lim y)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let g (t) := q t - f (t - h n)
  suffices ∀ k : ℕ, g x ≤ g (x + k * h n) by
    have eq : x + n * h n = y := by
      dsimp [h]
      field_simp
      ring
    simpa only [eq] using this n
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    generalize x + k * h n = t
    dsimp only [g]
    rw [add_sub_cancel_right]
    cash only [step n hn t]

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]

section criterion

variable {D : Degree L} {F : Degree P} {u v : L}

private theorem call_mul_le (hu : D.reg u) (huv : u ≤ v) {t c b : ℝ} (hc : 0 ≤ c)
    (h : ∀ z, D.reg z → u ≤ z → z ≤ v →
      (D.d z - D.d u - t * (len z - len u)) * c ≤ b) :
    D.callBetween u v t * c ≤ b := by
  rcases hc.eq_or_lt with rfl|hc
  · simpa only [mul_zero] using h _ hu le_rfl huv
  rw [← le_div_iff₀ hc]
  exact D.callBetween_le hu huv fun z hz huz hzv =>
    (le_div_iff₀ hc).mpr (h z hz huz hzv)

/-- Rank- and degree-scaling map of one interval to another. -/
private structure Scale (D : Degree L) (F : Degree P) (u v : L)
    (f : L → P) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  mono : Monotone f
  reg {z} : D.reg z → u ≤ z → z ≤ v → F.reg (f z)
  rank {z} : u ≤ z → z ≤ v → len (f z) - len (f u) = (len z - len u) * r
  degree {z} : D.reg z → u ≤ z → z ≤ v → F.d (f z) - F.d (f u) = (D.d z - D.d u) * r

private def EqualCalls (D : Degree L) (F : Degree P) (u v : L) (f : L → P) (r : ℝ) : Prop :=
  ∀ t, F.callBetween (f u) (f v) t = D.callBetween u v t * r

variable {f g : L → P} {r s : ℝ} (hf : Scale D F u v f r)
include hf

private theorem Scale.lower (hu : D.reg u) (huv : u ≤ v) (t : ℝ) :
    D.callBetween u v t * r ≤ F.callBetween (f u) (f v) t := by
  refine call_mul_le hu huv hf.nonneg fun z hz huz hzv => ?_
  have h := F.le_callBetween (hf.reg hz huz hzv) (hf.mono huz) (hf.mono hzv) t
  rw [hf.degree hz huz hzv, hf.rank huz hzv, ← mul_assoc, ← sub_mul] at h
  exact h

variable (hg : Scale D F u v g s) (heq : EqualCalls D F u v g s)
include hg heq

/-- Pass an optimality comparison through the crossed pair.
Here the new interval map `f` is obtained by meeting `g` with a fixed
cut (for steps to right), or joining (for steps to left). -/
private theorem Scale.step (hu : D.reg u) (huv : u ≤ v) (t h : ℝ)
    (hc : (0 ≤ h ∧ ∀ z, u ≤ z → z ≤ v → f z = f v ⊓ g z) ∨
      (h ≤ 0 ∧ ∀ z, u ≤ z → z ≤ v → f z = f u ⊔ g z)) :
    F.callBetween (f u) (f v) t - F.callBetween (f u) (f v) (t+h) ≤
      D.callBetween u v (t-h) * r - D.callBetween u v t * r := by
  rw [sub_le_iff_le_add]
  refine F.callBetween_le (hf.reg hu le_rfl huv) (hf.mono huv) ?_
  intro w hw hlo hhi
  suffices D.callBetween u v t * (r+s) ≤
      D.callBetween u v (t-h) * r + D.callBetween u v t * s +
        F.callBetween (f u) (f v) (t+h) -
        (F.d w - F.d (f u) - t * (len w - len (f u))) by cash only [this]
  rw [← heq t]
  refine call_mul_le hu huv (add_nonneg hf.nonneg hg.nonneg) ?_
  intro z hz huz hzv
  have hz' := hg.reg hz huz hzv
  have hi := F.reg_inf hw hz'
  have hs := F.reg_sup hw hz'
  have hd := F.supermod hw hz'
  have hr := len_val w (g z)
  -- Choose crossed pair a (in f interval), b (in g interval)
  have cross : ∃ a b, F.reg a ∧ F.reg b ∧ f u ≤ a ∧ a ≤ f v ∧
      g u ≤ b ∧ b ≤ g v ∧
      F.d w + F.d (g z) ≤ F.d a + F.d b ∧ len w + len (g z) = len a + len b ∧
      h * (len a - len (f u)) ≤ h * (len (f z) - len (f u)) := by
    rcases hc with ⟨hh,hm⟩ | ⟨hh,hj⟩
    · refine ⟨_,_,hi,hs, le_inf hlo ?_, inf_le_left.trans hhi,
        (hg.mono huz).trans le_sup_right, sup_le (hhi.trans ?_) (hg.mono hzv),
        hd, hr.symm, mul_le_mul_of_nonneg_left (sub_le_sub (len_mono ?_) le_rfl) hh⟩
      · rw [hm u le_rfl huv]; exact inf_le_right.trans (hg.mono huz)
      · rw [hm v huv le_rfl]; exact inf_le_right
      · rw [hm z huz hzv]; exact inf_le_inf hhi le_rfl
    · refine ⟨_,_,hs,hi, hlo.trans le_sup_left, sup_le hhi ?_,
        le_inf ?_ (hg.mono huz), inf_le_right.trans (hg.mono hzv),
        hd.trans_eq (add_comm ..), hr.symm.trans (add_comm ..),
        mul_le_mul_of_nonpos_left (sub_le_sub (len_mono ?_) le_rfl) hh⟩
      · rw [hj v huv le_rfl]; exact (hg.mono hzv).trans le_sup_right
      · refine le_trans ?_ hlo; rw [hj u le_rfl huv]; exact le_sup_right
      · rw [hj z huz hzv]; exact sup_le_sup hlo le_rfl
  obtain ⟨a,b,ha,hb,hal,hah,hbl,hbh,hdeg,hrank,hcost⟩ := cross
  rw [hf.rank huz hzv] at hcost
  cash only [F.le_callBetween ha hal hah (t+h), F.le_callBetween hb hbl hbh t,
    hdeg, congrArg (t * ·) hrank, hcost,
    hg.degree hz huz hzv, congrArg (t * ·) (hg.rank huz hzv),
    mul_le_mul_of_nonneg_right (D.le_callBetween hz huz hzv (t-h)) hf.nonneg]

private theorem Scale.meet (hu : D.reg u) (huv : u ≤ v)
    (hc : Continuous (D.callBetween u v))
    (ht : Tendsto (F.callBetween (f u) (f v)) atTop (𝓝 0))
    (h : ∀ z, u ≤ z → z ≤ v → f z = f v ⊓ g z) :
    EqualCalls D F u v f r := by
  intro t
  refine le_antisymm (sub_nonpos.mp (ge_of_tendsto ht ?_)) (hf.lower hu huv t)
  filter_upwards [eventually_ge_atTop t] with y hy
  refine le_trans (differences _ (fun x => D.callBetween u v x * r) t y
      (hc.mul continuous_const) ?_) ?_
  · intro n hn z
    exact hf.step hg heq hu huv z ((y-t) / n) (.inl ⟨by cash, h⟩)
  · exact sub_le_self _ (mul_nonneg (D.callBetween_nonneg hu huv _) hf.nonneg)

private theorem Scale.join (hu : D.reg u) (hv : D.reg v) (huv : u ≤ v)
    (hc : Continuous (D.callBetween u v))
    (ht : Tendsto (F.putBetween (f u) (f v)) atBot (𝓝 0))
    (h : ∀ z, u ≤ z → z ≤ v → f z = f u ⊔ g z) :
    EqualCalls D F u v f r := by
  intro t
  refine le_antisymm (sub_nonpos.mp (ge_of_tendsto ht ?_)) (hf.lower hu huv t)
  filter_upwards [eventually_le_atBot t] with y hy
  refine le_trans (differences _ (fun x => D.callBetween u v x * r) t y
      (hc.mul continuous_const) ?_) ?_
  · intro n hn z
    exact hf.step hg heq hu huv z ((y-t) / n) (.inr ⟨by cash, h⟩)
  · have hp := mul_nonneg (D.putBetween_nonneg huv hv y) hf.nonneg
    rw [Degree.putBetween, hf.degree hv huv le_rfl, hf.rank huv le_rfl]
    cash only [hp] unfold [Degree.putBetween]

end criterion

/-! ## Application to corners -/

variable {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}
  {u v x : L} {b y : M}

private theorem corner_scale (g : R.Grid D E F) (hE : ∀ z, E.d z = 0)
    (hu : D.reg u) (hx : D.reg x) (hvx : v ≤ x)
    (hb : E.reg b) (hy : E.reg y) (hby : b ≤ y) :
    Scale D F u v (fun z => R.corner z x b y) (len y - len b) where
  nonneg := sub_nonneg.mpr (len_mono hby)
  mono _ _ h := R.corner_mono h le_rfl le_rfl le_rfl
  reg hz _ _ := g.reg_corner hz hx hb hy
  rank huz hzv := by
    have hzx := hzv.trans hvx
    rw [R.len_corner hzx hby, R.len_corner (huz.trans hzx) hby]
    ring
  degree hz huz hzv := by
    have hzx := hzv.trans hvx
    rw [g.d_corner hzx hby hz hx hb hy, g.d_corner (huz.trans hzx) hby hu hx hb hy,
      g.d_box hz hy, g.d_box hz hb, g.d_box hu hy, g.d_box hu hb, hE, hE]
    ring

private theorem box_scale (g : R.Grid D E F) (hE : ∀ z, E.d z = 0)
    (hu : D.reg u) (hy : E.reg y) :
    Scale D F u v (fun z => R.box z y) (len y) := by
  simpa only [corner_bot_right, HeckeWeil.AR.len_bot, sub_zero] using
    corner_scale g hE hu D.reg_top (le_top (a := v)) E.reg_bot hy bot_le

/-- Interval principle for an interval of corners (inside the cell
for a larger active interval with upper endpoint `x`). -/
public theorem corners (hs : R.Spect D F) (g : R.Grid D E F)
    (hE : ∀ z, E.d z = 0) (hF : F.RegularUSC)
    (hu : D.reg u) (hv : D.reg v) (hx : D.reg x) (huv : u ≤ v) (hvx : v ≤ x)
    (hb : E.reg b) (hy : E.reg y) (hby : b ≤ y) (t : ℝ) :
    F.callBetween (R.corner u x b y) (R.corner v x b y) t =
      D.callBetween u v t * (len y - len b) := by
  have hall : EqualCalls D F u v (fun z => R.box z ⊤) (len (⊤ : M)) := by
    simpa only [EqualCalls, box_top_right, total] using hs hu hv huv
  have hc : Continuous (D.callBetween u v) := by exact D.continuous_callBetween hu huv
  have hf := box_scale (v := v) g hE hu hy
  have hsub : EqualCalls D F u v (fun z => R.box z y) (len y) := by
    refine hf.meet (box_scale g hE hu E.reg_top) hall hu huv hc ?_ ?_
    · have h := hf.reg hu le_rfl huv
      exact F.tendsto_callBetween_of_usc h (hf.mono huv) (hF.extd h)
    · intro z _ hzv
      rw [← R.box_inf, inf_eq_right.mpr hzv, inf_top_eq]
  have hk := corner_scale g hE hu hx hvx hb hy hby
  refine hk.join hf hsub hu hv huv hc ?_ ?_ t
  · have h := hk.reg hv huv le_rfl
    exact F.tendsto_putBetween_of_usc (hk.reg hu le_rfl huv) (hk.mono huv) h (hF.extd h)
  · intro z huz _
    rw [sup_comm (R.corner ..), Rect.corner, Rect.corner, ← sup_assoc,
      sup_eq_left.mpr (R.box_mono huz le_rfl)]

/-- Calls of regular intervals scale when adjoining any regular
spectator interval, not just a whole spectator. -/
public theorem corner (hs : R.Spect D F) (g : R.Grid D E F)
    (hE : ∀ z, E.d z = 0) (hF : F.RegularUSC)
    (hu : D.reg u) (hx : D.reg x) (hux : u ≤ x)
    (hb : E.reg b) (hy : E.reg y) (hby : b ≤ y) (t : ℝ) :
    F.callBetween (R.corner u x b y) (R.box x y) t =
      D.callBetween u x t * (len y - len b) := by
  have eq : R.corner x x b y = R.box x y := sup_eq_left.mpr (R.box_mono le_rfl hby)
  rw [← eq]
  exact hs.corners g hE hF hu hx hx hux le_rfl hb hy hby t

end OAI.NumberTheory.BSD.Rect.Spect

/-! ## Penalized spectator -/

namespace OAI.NumberTheory.BSD.Rect.Grid
open HeckeWeil.AR Filter
open scoped Topology

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}
  {a x : L} {b y : M}

private lemma move_targets (g : R.Grid D E F)
    (ha : D.reg a) (hx : D.reg x) (hax : a ≤ x)
    (hb : E.reg b) (hy : E.reg y) (hby : b ≤ y)
    (t : ℝ) (p : Penalty L) (hz : ∀ z ∈ p, a ≤ z ∧ z ≤ x) :
    F.pressureBetween (R.corner a x b y) (R.box x y) t
        (p.push fun z => R.corner z x b y) =
      F.pressureBetween (R.corner a x b y) (R.box x y) t (p.push R.left) := by
  have hh := R.corner_le_box hax hby
  have := Fact.mk hh
  have hw := F.pressureBetween_window (g.reg_corner ha hx hb hy) (g.reg_box hx hy) t
  rw [hw, hw]
  apply congrArg
  simp only [Penalty.window, Penalty.push_push]
  refine p.push_congr fun z hz' => Subtype.ext ?_
  obtain ⟨haz, hzx⟩ := hz z hz'
  dsimp only
  rw [sup_eq_left.mpr (R.corner_mono haz le_rfl le_rfl le_rfl),
    inf_eq_left.mpr (R.corner_le_box hzx hby), sup_comm, sup_inf_assoc_of_le _ hh,
    R.left_inf_box, inf_eq_left.mpr hzx, sup_comm, corner, corner, ← sup_assoc,
    sup_eq_left.mpr (R.box_mono haz le_rfl)]

public theorem spect_penalize_of_pressure (g : R.Grid D E F)
    (hD : D.RegularUSC) (hF : F.RegularUSC)
    (hp : ∀ (t : ℝ) (p : Penalty L), (∀ z ∈ p, D.reg z) →
      F.pressure t (p.push R.left) = D.pressure t p * total M)
    (p : Penalty L) (hz : ∀ z ∈ p, D.reg z) :
    R.Spect (D.penalize p) (F.penalize (p.push R.left)) := by
  intro a x ha hx hax t
  have ha' := g.reg_left ha
  have hx' := g.reg_left hx
  rw [← neg_neg t]
  change F.pressureBetween _ _ (-t) _ = D.pressureBetween _ _ (-t) p * _
  refine tendsto_nhds_unique
    (F.tendsto_pairApprox ha' (R.left_mono hax) hx' (hF _ ha') (hF _ hx') ..)
    (((D.tendsto_pairApprox ha hax hx (hD _ ha) (hD _ hx) (-t) p).mul_const _).congr ?_)
  intro r
  have key (z) (hz' : D.reg z) := hp (-t + r) (pairPen p a z r) (by
    intro y hy
    rw [mem_pairPen] at hy
    rcases hy with hy|rfl|rfl
    · exact hz y hy
    · exact ha
    · exact hz')
  dsimp only [pairApprox]
  rw [← push_pairPen, ← push_pairPen, key a ha, key x hx, sub_mul]

/-- Obtain spectator call invariance from pressure compatibility. -/
public theorem spect_of_pressure (g : R.Grid D E F)
    (hD : D.RegularUSC) (hF : F.RegularUSC)
    (hp : ∀ (t : ℝ) (p : Penalty L), (∀ z ∈ p, D.reg z) →
      F.pressure t (p.push R.left) = D.pressure t p * total M) :
    R.Spect D F := by
  intro a x ha hx hax
  simpa using g.spect_penalize_of_pressure hD hF hp 0 (by simp) ha hx hax

public theorem pressureBetween_corner (g : R.Grid D E F)
    (hE : ∀ x, E.d x = 0)
    (hD : D.RegularUSC) (hF : F.RegularUSC)
    (hp : ∀ (t : ℝ) (p : Penalty L), (∀ z ∈ p, D.reg z) →
      F.pressure t (p.push R.left) = D.pressure t p * total M)
    (ha : D.reg a) (hx : D.reg x) (hax : a ≤ x)
    (hb : E.reg b) (hy : E.reg y) (hby : b ≤ y)
    (t : ℝ) (p : Penalty L) (hz : ∀ z ∈ p, D.reg z ∧ a ≤ z ∧ z ≤ x) :
    F.pressureBetween (R.corner a x b y) (R.box x y) t
        (p.push fun z => R.corner z x b y) =
      D.pressureBetween a x t p * (len y - len b) := by
  have hgrid : R.Grid (D.penalize p) E (F.penalize (p.push R.left)) := by
    simpa [Rect.penalty] using g.penalize p 0
  have hs : R.Spect (D.penalize p) (F.penalize (p.push R.left)) :=
    g.spect_penalize_of_pressure hD hF hp p (fun z h => (hz z h).1)
  rw [move_targets g ha hx hax hb hy hby t p (fun z h => (hz z h).2)]
  exact hs.corner hgrid hE (hF.addRegular (p.push R.left).continuous_cost.neg)
    ha hx hax hb hy hby (-t)

end OAI.NumberTheory.BSD.Rect.Grid
