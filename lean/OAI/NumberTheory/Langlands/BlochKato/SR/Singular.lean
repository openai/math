module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Flank
public import OAI.NumberTheory.Langlands.BlochKato.SR.Study.Calm

/-!
# Transfer to zero precision

Rather than requiring the diagonal to be good right up to the left
edge, choose destinations on a large fixed rectangle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open Filter Set
open scoped Topology ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

namespace Shot

variable {K : ℝ} (z : Shot R K)

/-- In the chart with main covariance given (before overall scaling),
dummy covariance the identity. -/
def view (P : MainCov ι) := z.p.main z.x (Cov.scale (-z.L) P)

lemma ax_main (s r) :
    z.ax s r = z.p.main z.x (rect (2*z.L+s) (2*z.L+r)) := by
  rw [Ports.main_rect, add_comm _ s, add_comm _ r]
  rfl

lemma view_rect (s r) : z.view (rect s r) = z.ax s r := by
  rw [view, ax_main, rect, rect, Flank.pane, ← smul_smul, Cov.scaling_smul]

def length (x) := (z.st x).span

lemma length_eq (x) : z.length x = z.reach x * √z.τ :=
  (div_mul_cancel₀ _ (Real.sqrt_pos.mpr z.τpos).ne').symm

variable [Nonempty ι]

lemma singular_step (hk : 0 ≤ K)
    {P : MainCov ι} {B} {f} (F : Parcel R f B 1)
    {r t : ℝ} (ht : 0 ≤ t) {s v} (hv : v ≤ r)
    {C} (m : ∀ ℓ h L : ℝ, 0 ≤ h → ℓ*h ≤ (1+t)^2 →
      Mission R K B f (Cov.scale (-L) P) (rect (2*L+s) (2*L+r-2*h)) ℓ (1+t) C)
    (small : z.length (z.view P) + z.length (z.ax s v) ≤ 1+t)
    (cold : z.length (z.view P) * ((r-v)/2) ≤ (1+t)^2) :
    z.balance f (z.ax s v) - z.balance f (z.view P) ≤
      Trip.Cover.shield C B *
        ((1+t) * √(2*z.S s v) +
          z.reach (z.ax s v) * (z.reach (z.view P) + z.reach (z.ax s v))) := by
  let x := z.view P
  let y := z.ax s v
  have T : Terms (z.st x) (z.st y) 1 (z.length x) (z.length y) (z.length y) (1+t) := by
    have nn := (z.st y).span_nn
    refine ⟨le_rfl, le_rfl, le_rfl, nn, ?_, by linarith,
      by rw [one_mul]; exact small, le_rfl, by rw [one_mul]; exact le_rfl⟩
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ nn
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dist_nonneg) zero_le_two
  have M := m _ _ z.L (by linarith) cold
  rw [show 2*z.L+r-2*((r-v)/2) = 2*z.L+v by ring] at M
  have e : z.length y * (z.length x + z.length y) / z.τ =
      z.reach y * (z.reach x + z.reach y) := by
    rw [z.length_eq, z.length_eq, div_eq_iff z.τpos.ne', ← add_mul,
      mul_mul_mul_comm, ← sq, Real.sq_sqrt z.τpos.le]
  have h := z.balance_diff (M.transfer F hk z.bright rfl (z.ax_main s v) T)
  rw [e, one_mul] at h
  exact h

end Shot

namespace Study

open Analysis.Langlands

variable (S : Study R)

def Small (P : MainCov ι) :=
  ∃ c, Tendsto (fun n => (S.z n).reach ((S.z n).view P)) S.l (𝓝 c)

lemma length {c} {x : ∀ n, (S.z n).p.D.X}
    (hx : Tendsto (fun n => (S.z n).reach (x n)) S.l (𝓝 c)) :
    Tendsto (fun n => (S.z n).length (x n)) S.l (𝓝 0) := by
  simp_rw [Shot.length_eq]
  simpa using hx.mul S.adm.time.sqrt

variable [Nonempty ι]

lemma visit {a b ε} (hab : a < b) (hb : b < 0) (r : ℝ) (he : 0 < ε) :
    ∃ s v : S.I → ℝ, ∃ x ∈ Icc a b, ∃ y, y < 0 ∧
      Tendsto s S.l (𝓝 x) ∧ Tendsto v S.l (𝓝 y) ∧
      ∀ᶠ n in S.l, s n ∈ Icc a b ∧ v n ≤ r ∧ (S.z n).S (s n) (v n) ≤ ε := by
  obtain ⟨c,band⟩ := S.theta_band hb a
  let d := min r (-1)
  let E := budget S.claim S.i + 1
  obtain ⟨L,hL,hL'⟩ : ∃ L : ℝ, 0 < L ∧ c*E < (b-a)*(L*ε) := by
    obtain ⟨L,h⟩ := exists_gt (max 0 (c*E / (b-a) / ε))
    refine ⟨L, (max_lt_iff.mp h).1, ?_⟩
    rw [mul_comm (b-a)]
    exact (div_lt_iff₀ (by linarith)).mp ((div_lt_iff₀ he).mp (max_lt_iff.mp h).2)
  have h : ∀ᶠ n in S.l, ∃ p ∈ Icc a b ×ˢ Icc (d-L) d, (S.z n).S p.1 p.2 ≤ ε := by
    filter_upwards [band, S.adm.energy E (by dsimp [E]; linarith), S.wide (d-L)] with n bn en wn
    let z := S.z n
    obtain ⟨s,hs,u⟩ := bn.low hab.le z.continuous_Ev z.Ev_nn
    obtain ⟨v,hv,w⟩ := (ThetaBand.leftBand wn (show d ≤ -1 from min_le_right ..)).low
      (by linarith) (z.continuous_vS s) (z.S_nn s)
    rw [z.arθ_Ev] at u
    rw [sub_sub_cancel, one_mul] at w
    refine ⟨(s,v), ⟨hs,hv⟩, le_of_lt ?_⟩
    exact lt_of_mul_lt_mul_left ((w.trans_lt (lt_of_mul_lt_mul_left
      ((u.trans (mul_le_mul_of_nonneg_left en bn.nn)).trans_lt hL') (by linarith)))) hL.le
  obtain ⟨U,hU,g⟩ := eventually_iff_exists_mem.mp h
  choose! p hp good using g
  obtain ⟨q,hq,t⟩ := S.compact (isCompact_Icc.prod isCompact_Icc)
    (eventually_of_mem hU (fun n => hp n))
  rw [nhds_prod_eq] at t
  refine ⟨_,_,_,hq.1,_,?_,t.fst,t.snd, ?_⟩
  · exact hq.2.2.trans_lt (lt_of_le_of_lt (min_le_right ..) (by norm_num))
  · filter_upwards [hU] with n hn
    exact ⟨(hp n hn).1, (hp n hn).2.2.trans (min_le_left ..), good n hn⟩

lemma axial {x y} (hx : x < 0) (hy : y < 0) {s v : S.I → ℝ}
    (hs : Tendsto s S.l (𝓝 x)) (hv : Tendsto v S.l (𝓝 y))
    {f} (F : R.Tile f) :
    Tendsto (fun n => (S.z n).balance f ((S.z n).ax (s n) (v n))) S.l
      (𝓝 (Age.V f * S.H x + Age.H f * S.V y)) := by
  simp_rw [Shot.balance, Shot.loss_ax, Shot.vis_ax]
  have t := (((S.h_slide hx hs).const_mul (Age.V f)).add
    ((S.v_slide hy hv).const_mul (Age.H f))).add (S.calm hx hy hs hv F)
  rw [add_zero] at t
  exact t

lemma singular_band {P} (hp : S.Small P) {a b} (hab : a < b) (hb : b < 0)
    {f} (F : R.Tile f) {B} (hB : 0 ≤ B) (parcel : Parcel R f B 1)
    {r t C} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (m : ∀ s ∈ Icc a b, ∀ ℓ h L : ℝ, 0 ≤ h → ℓ*h ≤ (1+t)^2 →
      Mission R S.K B f (Cov.scale (-L) P) (rect (2*L+s) (2*L+r-2*h)) ℓ (1+t) C) :
    Upper S.l (fun n => - (S.z n).balance f ((S.z n).view P)) (-(Age.V f * S.H a)) := by
  let D := Trip.Cover.shield C B
  have d : 0 ≤ D := Trip.Cover.shield_nonneg hC hB
  have appro : Tendsto (fun ε => -(Age.V f * S.H a) + D * ((1+t)*√(2*ε))) (𝓝[>] 0)
      (𝓝 (-(Age.V f * S.H a))) := by
    have tε : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((tε.const_mul 2).sqrt.const_mul (1+t)).const_mul D).const_add (-(Age.V f * S.H a))
  apply Upper.approach appro
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨s,v,x,hx,y,hy,hs,hv,g⟩ := S.visit hab hb r he
  have xe := hx.2.trans_lt hb
  have top := S.axial xe hy hs hv F
  have r₁ := S.reach xe hy hs hv
  obtain ⟨_,hp⟩ := hp
  have u := top.neg.add (((r₁.mul (hp.add r₁)).const_add ((1+t)*√(2*ε))).const_mul D)
  rw [zero_mul, add_zero] at u
  have lim : Age.V f * S.H a ≤ Age.V f * S.H x + Age.H f * S.V y :=
    le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (S.mono_h (hab.trans hb) xe hx.1) (Age.V_nonneg F.nonneg))
      (mul_nonneg (Age.H_nonneg F.nonneg) (S.nn_v hy))
  apply ((Upper.lim u).mono (add_le_add (neg_le_neg lim) le_rfl)).cover
  have ls := S.length hp
  have cold := ls.mul ((hv.const_sub r).div_const 2)
  rw [zero_mul] at cold
  have warm := ls.add (S.length r₁)
  filter_upwards [cold.eventually_le_const (show 0 < (1+t)^2 by positivity),
    warm.eventually_le_const (show 0+0 < 1+t by linarith), g] with n hc hw gn
  rw [neg_add_eq_sub, le_sub_iff_add_le, neg_add_eq_sub]
  exact ((S.z n).singular_step S.hk.le parcel ht gn.2.1 (m _ gn.1) hw hc).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left gn.2.2 zero_le_two))
        (by positivity)) le_rfl) d)

/-- Singular bound on tiles sufficiently localized. -/
theorem singular {P} (hp : S.Small P) {z : R.Time} {a} (ha : a < 0)
    (gap : (R.net P z - Real.exp a • 1).PosDef) :
    ∃ W ∈ 𝓝 z, ∀ f, R.Tile f → (∀ y, f y ≠ 0 → y ∈ W) →
      Upper S.l (fun n => - (S.z n).balance f ((S.z n).view P)) (-(Age.V f * S.H a)) := by
  obtain ⟨t,ht,r,g⟩ := Flank.room _ _ _ _ gap
  rw [← Flank.chart_hue] at g
  obtain ⟨W, hw, post⟩ := atlas R _ _ (Flank.smooth_chart _ _ _ _) g
  obtain ⟨S₀,sa,U,u,incl⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨c,d,cd,i⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem sa (gt_mem_nhds ha))
  obtain ⟨b,ab,bd⟩ := exists_between cd.2
  have box : Icc a b ⊆ S₀ ∩ Iio 0 :=
    fun _ hy => i ⟨cd.1.trans_le hy.1, hy.2.trans_lt bd⟩
  have hue : Continuous R.hue := continuous_fst.prodMk (R.continuous_U.comp continuous_snd)
  have pitch : {w : R.Time | |w.1.toAdd-z.1.toAdd| ≤ 1/25} ∈ 𝓝 z := by
    have co : Continuous (fun w : R.Time => |w.1.toAdd-z.1.toAdd|) :=
      (continuous_fst.sub continuous_const).abs
    exact co.continuousAt (ge_mem_nhds (by norm_num))
  have col : {w : R.Time | R.paint w.2 = R.paint z.2} ∈ 𝓝 z :=
    continuous_snd.continuousAt ((R.color _).mem_nhds rfl)
  refine ⟨_, inter_mem (hue.continuousAt u) (inter_mem pitch col), ?_⟩
  intro f F fw
  obtain ⟨B,hB,p⟩ := F.parcel ⟨_,_,fun y hy => (fw y hy).2⟩
  specialize p 0
  rw [slide_zero, vol_zero] at p
  obtain ⟨C,hC,m⟩ := post _ _ S.hk.le hB _ F
  apply S.singular_band hp ab (box ⟨ab.le,le_rfl⟩).2 F hB p ht hC (r := r)
  intro s hs ℓ h L hh cost
  rw [← slide_zero f]
  refine m s (fun y hy => incl ⟨(box hs).1, (fw y hy).1⟩)
    _ _ _ _ _ ht ?_ _ _ _ hh (by linarith) cost
  intro y _
  rw [show R.shift 0 = 1 from rfl, one_mul, Flank.scale, Flank.chart_hue]

end Study
end OAI.NumberTheory.Langlands.BlochKato.SR
