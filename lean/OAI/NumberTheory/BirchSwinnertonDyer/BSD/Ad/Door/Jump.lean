module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Boot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Pier

/-!
# Jumps

Choose allowable Cauchy steps. For piers in a fixed finite menu,
step geometry at sufficiently large height is good with disk log-cost
at most a constant times the height.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open RS Real Filter _root_.Topology Topology Common.TruncPath

variable {B : Latch} {t : Tip B.U}

/-- A compact-step or arc-step edge, respectively. -/
inductive Jump : Bool → Pier B t → Pier B t → Prop
| town {p q} (h : Nibble p.pt q.pt) : Jump true (.city p) (.city q)
| arc (a w) : Jump false (.city (.aux a)) (.cusp w)

structure Ferry (k : ℕ) (L r : ℝ) (P Q : Pier B t) : Prop where
  gap (τ) : 2*π*τ.im = L → Gap r (P.loc k τ) (Q.loc k τ)
  left (τ) : 2*π*τ.im = L → ContinuousAt (fun z => P.loc k z) τ
  right (τ) : 2*π*τ.im = L → ContinuousAt (fun z => Q.loc k z) τ

private lemma loc_cusp (w : Quill) :
    ∀ᶠ τ in high, ∀ k, ContinuousAt (fun z => (Pier.cusp w : Pier B t).loc k z) τ ∧
      ‖Line.z ((Pier.cusp w : Pier B t).loc k τ)‖ ∈
      Set.Icc (‖qexp τ‖ / 2) (2 * ‖qexp τ‖) := by
  have h : ∀ᶠ z : ℂ in 𝓝 1, ‖z‖ ∈ Set.Icc (1/2) 2 :=
    continuous_norm.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [w.short_loc_high (high_im t.floor),
    qexp_tendsto_zero.eventually (w.clip_nhds h),
    qexp_tendsto_zero.eventually w.short_bend_analytic,
    w.short_qexp_loc] with τ hτ hc hb he k
  refine ⟨(t.continuousAt_mark (hτ k)).comp
    (continuousAt_id.add ((hb k).continuousAt.comp continuous_qexp.continuousAt)),?_⟩
  rw [Pier.loc, Line.z,t.proj_mark (hτ k),he k,Quill.short]
  dsimp
  rw [norm_mul]
  obtain ⟨h1,h2⟩ := hc k
  constructor
  · rw [div_eq_mul_one_div]; gcongr
  · rw [mul_comm 2]; gcongr

private lemma cusp_gap {v : Univ t.base} {d r : ℝ} (hr : 0 < r)
    (a : Arc t.base B.one) (hd : Dock r (Post.aux a).pt)
    (hr' : r ≤ d/8) (h1 : d ≤ 1/4) (h2 : d ≤ t.radius/3)
    (hv : ‖Line.z v‖ ∈ Set.Icc (d/2) (2*d)) :
    Gap r (Post.aux a).pt v := by
  obtain ⟨hl,hu⟩ := hv
  have hr1 : r ≤ 1 := by linarith
  refine ⟨hr,hr1,hd,⟨(show ‖Line.z v‖ ≤ 1 by linarith).trans
    ((one_le_inv₀ hr).mpr hr1), ?_⟩, ?_⟩
  · intro z hz
    rw [Metric.mem_ball,dist_eq_norm] at hz
    refine t.of_lt_radius (by linarith [norm_le_norm_sub_add z (Line.z v)]) ?_
    intro e
    rw [e,zero_sub,norm_neg] at hz
    linarith
  · change 4 * r ≤ ‖Line.z v - 1‖
    have h := norm_le_norm_sub_add 1 (Line.z v)
    rw [norm_one,norm_sub_rev] at h
    linarith

/-- Geometry is good for all large heights. -/
lemma Jump.ferry {c P Q} (h : @Jump B t c P Q) :
    ∀ᶠ L : ℝ in atTop, ∀ d ≥ 2*L, ∀ k, Ferry k L (exp (-d)) P Q := by
  have te : Tendsto (fun L => exp (-L)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      Eventually.of_forall fun _ => exp_pos _⟩
  cases h with
  | town h =>
    filter_upwards [eventually_forall_ge_atTop.mpr (te.eventually (Gap.soon h.1)),
      eventually_ge_atTop 0] with L hL hn d hd k
    exact ⟨fun _ _ => hL _ (by linarith), fun _ _ => continuousAt_const,
      fun _ _ => continuousAt_const⟩
  | arc a w =>
    obtain ⟨b,hb⟩ := eventually_high.mp (loc_cusp (t:=t) w)
    have te' := tendsto_exp_neg_atTop_nhds_zero
    filter_upwards [eventually_forall_ge_atTop.mpr (te.eventually (Dock.soon (Post.aux a).pt)),
      eventually_ge_atTop 0, eventually_gt_atTop (2*π*b),
      te'.eventually_le_const (show (0:ℝ) < 1/8 by norm_num),
      te'.eventually_le_const (div_pos t.radius_pos (by norm_num : (0:ℝ)<3))]
      with L hL hn hi h1 h2 d hd k
    have highτ (τ : ℂ) (e : 2*π*τ.im = L) : b < τ.im :=
      lt_of_mul_lt_mul_left (hi.trans_eq e.symm) (by positivity)
    refine ⟨fun τ e => ?_,fun _ _ => continuousAt_const,
      fun τ e => (hb τ (highτ _ e) k).1⟩
    have he := (hb τ (highτ _ e) k).2
    rw [norm_qexp,e] at he
    apply cusp_gap (exp_pos _) a (hL _ (by linarith)) _ (by linarith) h2 he
    rw [div_eq_mul_one_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (exp_pos _).le)
    rw [← exp_add]; gcongr; linarith

namespace Stock

variable (S : Stock B t) (L : ℝ)

@[expose] def rim := exp (-L/(S.size:ℕ))

lemma rim_pos : 0 < S.rim L := exp_pos _

lemma rim_small (h : 0 < L) : S.rim L < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))

lemma note_height {τ n} (h : ‖S.note τ n‖ = S.rim L) : 2*π*τ.im = L := by
  have he : ((τ - (n:ℂ))/(S.size:ℕ)).im = τ.im / (S.size:ℕ) := by
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_im]; simp
  rw [note,norm_qexp,rim,he, ← mul_div_assoc, ← neg_div, exp_eq_exp] at h
  exact neg_inj.mp (div_left_inj' (by positivity : ((S.size:ℕ):ℝ) ≠ 0) |>.mp h)

lemma note_repr {z : ℂ} (h : z ≠ 0) :
    ∃ τ n, S.note τ n = z ∧ τ.re ∈ Set.Icc 0 1 := by
  let x := qlog z * (S.size:ℕ)
  refine ⟨x - ⌊x.re⌋, -⌊x.re⌋, ?_, ?_⟩
  · rw [note, Int.cast_neg, sub_neg_eq_add, sub_add_cancel, show x / _ = qlog z from
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr S.size.ne_zero),qexp_qlog h]
  · rw [Complex.sub_re, Complex.intCast_re]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- A fixed turn works on a converging sequence; only the limit
has restricted real part. -/
lemma circle {ι : Type*} (u : Ultrafilter ι) {z : ι → ℂ} (h : ∀ i, ‖z i‖ = S.rim L) :
    ∃ (τ : ℂ) (n : ℤ) (t : ι → ℂ),
      Tendsto t u (𝓝 τ) ∧ τ.re ∈ Set.Icc 0 1 ∧ 2*π*τ.im = L ∧
        (∀ i, 2*π*(t i).im = L) ∧ ∀ i, S.note (t i) n = z i := by
  obtain ⟨w,hw,hz⟩ := (isCompact_sphere 0 (S.rim L)).ultrafilter_le_nhds
    (u.map z) (le_principal_iff.mpr
      (show ∀ᶠ i in u, z i ∈ Metric.sphere 0 (S.rim L)
       from Eventually.of_forall fun i => mem_sphere_zero_iff_norm.mpr (h i)))
  replace hz : Tendsto z u (𝓝 w) := hz
  rw [mem_sphere_zero_iff_norm] at hw
  have wn : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ S.rim_pos L)
  obtain ⟨τ,n,hm,hr⟩ := S.note_repr wn
  let t := fun i => τ + qlog (z i / w) * (S.size:ℕ)
  have he (i) : S.note (t i) n = z i := by
    have zn : z i ≠ 0 := norm_pos_iff.mp ((h i).symm ▸ S.rim_pos L)
    unfold t
    rw [note, add_sub_right_comm,add_div,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr S.size.ne_zero),
      qexp_add,qexp_qlog (div_ne_zero zn wn),← note,hm,mul_div_cancel₀ _ wn]
  refine ⟨τ,n,t,?_,hr,S.note_height L (n:=n) (by rwa [hm]),
    fun i => S.note_height L (n:=n) (by rw [he,h]), he⟩
  have hl : Tendsto qlog (𝓝 1) (𝓝 0) := by
    have c : ContinuousAt qlog 1 := continuousAt_const.mul (continuousAt_id.clog (by simp))
    simpa [qlog,Function.Periodic.invQParam] using c.tendsto
  have h' : Tendsto (fun i => z i / w) u (𝓝 1) := by simpa [wn] using hz.div_const w
  simpa using ((hl.comp h').mul_const (S.size.val:ℂ)).const_add τ

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
