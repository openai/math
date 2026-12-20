module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Ingredients
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Refine
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIContinuity

/-!
# Zooming near an optimizer
-/

noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR Energy OAI.NumberTheory.ShaFiniteness Filter Topology

universe u
namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

variable {B : Energy.Blocks} {v : Dims B} {L : Type u} [RankLat L]
  {d : Deg L (Form v)} {e : Euler v} (hd : d.EIGood e)
include hd

theorem rules : TransportRules d e where
  grade hc _ hx := hd.adm_grade hc.reg hc.good.fClosed hx
  tr _ hc' r _ hx := hd.adm_tr hc'.reg r hc'.good.fClosed hx
  translate hc s _ hx := by
    have ht := hd.grade_translate hc.reg hc.good.toESystem hx s
    simpa only [hd.fd_center_means hc.reg, mul_smul] using ht

omit hd in
public theorem transport : Transport.{u} := ⟨fun h ↦ rules h⟩

variable {ι : Type} [Fintype ι] {a : Side v ι} {f : ι → F L}

section
variable {M : Type u} [RankLat M] {d' : Deg M (Form v)}
  (hd' : d'.EIGood e)
  {tr : L → M} (hi : d.Improve d' tr)
include hd' hi

omit hd in
theorem dist_est (ha : 0 ≤ a) (hf : ∀ i, d.Adm (f i))
    {t : ℝ} (ht : 0 < t) :
    let f' := fun i ↦ pushF tr (f i)
    let I : Side v ι := (1,0)
    let b := a + t • I
    (d'.side f' b).energy = (d.side f b).energy →
      dist (d'.side f' a).opt (pushF tr (d.side f a).opt) ^ 2 / 2 ≤
        (d.side f b).s - t * d.cross e f a I - (d.side f a).s := by
  intro f' I b he
  have hf' : ∀ i, d'.Adm (f' i) := fun i ↦ (hi.adm hd'.fClosed (hf i)).1
  have hi' : (d.side f a).Improve (d'.side f' a) tr :=
    (hi.test ha.1).charges f ha.2
  refine (hi'.dist_opt (hd'.side f' ha).small).trans (sub_le_sub_right ?_ _)
  have hx : d.cross e f a I ≤ d'.cross e f' a I := by
    rw [Deg.cross_test_right, Deg.cross_test_right]
    refine add_le_add le_rfl (Finset.sum_le_sum (fun i _ ↦ ?_))
    exact mul_le_mul_of_nonneg_left
      (Form.monotone_dot zero_le_one (hi.adm hd'.fClosed (hf i)).2) (ha.2 i)
  rw [← show (d'.side f' b).s = (d.side f b).s from congrArg EReal.toReal he,
    le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx ht.le)) ?_
  exact hd'.s_add_side_lower hf' ha ⟨zero_le_one, le_rfl⟩ ht.le

end

omit hd in
theorem near_center
    {M : Type u} [RankLat M] {c : FChain M}
    {tr : L → c.Gr} (g : Grade 1 tr)
    {P x : F L} {s : c.ι → ℝ} (hx : pushF tr x = c.center s)
    (hpair : ∀ y, pair y x = pair (pushF tr y) (c.center s))
    {ε} (h : dist x P ≤ ε / 2) :
    (∃ z, dist (pushF tr P) (c.center z) ≤ ε) ∧
    ∀ y, pair (pushF tr P) (pushF tr y) ≤ pair P y + ε * size y := by
  have hd : dist (pushF tr P) (c.center s) ≤ ε / 2 := by
    refine le_trans ?_ h
    rw [dist_comm x, ← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq,
      ← hpair, ← hx, g.size_pushF_sq, g.size_pushF_sq, one_mul, one_mul]
  refine ⟨⟨s, hd.trans (by linarith [dist_nonneg (x := x) (y := P)])⟩, fun y ↦ ?_⟩
  have hl := (abs_le.mp (abs_pair_sub_left x P y)).2.trans
    (mul_le_mul_of_nonneg_right h (size_nonneg _))
  have hr := (abs_le.mp (abs_pair_sub_left (pushF tr P) (c.center s) (pushF tr y))).2.trans
    (mul_le_mul_of_nonneg_right hd (size_nonneg _))
  have he : size (pushF tr y) = size y :=
    (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp ((g.size_pushF_sq _).trans (one_mul _))
  rw [pair_comm x, hpair, pair_comm (pushF tr y)] at hl
  rw [he] at hr
  linear_combination hl + hr

/-- Choose perturbation to a PD program so that *any* good improvement
with the given energy equality and well-transported approximation to the
perturbed optimizer produces the three desired estimates. -/
theorem choosePerturb (ha : 0 ≤ a) (hf : ∀ i, d.Adm (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Side v ι, b.1.PD ∧ 0 ≤ b ∧
    ∀ {M : Type u} [RankLat M] {c : FChain M}
      {d' : Deg c.Gr (Form v)} {tr : L → c.Gr},
      d'.EIGood e → d.Improve d' tr →
      (d'.side (fun i ↦ pushF tr (f i)) b).energy = (d.side f b).energy →
      ∀ {x s}, dist x (d.side f b).opt < ε/4 →
        pushF tr x = c.center s →
        (∀ y, pair y x = pair (pushF tr y) (c.center s)) →
        Near d f a d' (pushF tr) ε := by
  let I : Side v ι := (1,0)
  let b (t : ℝ) := a + t • I
  let l := 𝓝[>] (0 : ℝ)
  have tid : Tendsto (fun t ↦ t) l (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hb t (ht : 0 < t) : 0 ≤ b t :=
    add_nonneg ha (smul_nonneg ht.le ⟨zero_le_one, le_rfl⟩)
  have tb : Tendsto b l (𝓝 a) := by
    simpa using (tid.smul_const I).const_add a
  have hp : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  have topt := hd.tendsto_opt_side hf ha (hp.mono hb) tendsto_const_nhds tb
  have ts := hd.tendsto_s_side hf ha (hp.mono hb) tendsto_const_nhds tb
  have ts' := (ts.sub (tid.mul_const (d.cross e f a I))).sub_const (d.side f a).s
  rw [zero_mul, sub_zero, sub_self] at ts'
  obtain ⟨t,ht,hopt,hs⟩ := (hp.and ((topt.eventually
    (Metric.ball_mem_nhds _ (show 0 < ε/4 by positivity))).and
      (ts'.eventually (ge_mem_nhds (show 0 < ε ^ 2 / 2 by positivity))))).exists
  refine ⟨b t, (Form.pd_one.smul ht).add' ha.1, hb t ht, ?_⟩
  intro M _ c d' tr hd' hi he x s hx hc hpair
  constructor
  · refine (sq_le_sq₀ dist_nonneg hε.le).mp ?_
    exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp
      ((dist_est hd' hi ha hf ht he).trans hs)
  · apply near_center hi.grade hc hpair
    calc
      _ ≤ _ := dist_triangle _ (d.side f (b t)).opt _
      _ ≤ ε/4 + ε/4 := add_le_add hx.le (Metric.mem_ball.mp hopt).le
      _ = _ := by ring

variable [GradedEI.{u}]

/-- Upgrade a window grading by first erasing the charges. -/
theorem good {c} (hc : d.ChainReg c) {b : Side v ι} (hX : b.1.PD) (hb : 0 ≤ b)
    {f'} (h : ((d.grade c).side f' b).Small) :
    (d.grade c).EIGood e := by
  apply hd.good_grade hc hX
  exact (((hd.eBase_grade hc).test hb.1).small_charges_iff f' hb.2).mp h

theorem zoomGrade (ha : 0 ≤ a) (hf : ∀ i, d.Adm (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, Usable d e c ∧ Near d f a (d.grade c) c.gradeF ε := by
  obtain ⟨b,hX,hb,pert⟩ := choosePerturb hd ha hf hε
  have k := hd.sidePD f hX hb.2
  obtain ⟨c,hs,hc,hm,he,-,hx⟩ := k.window_dist (show 0 < ε/4 by positivity)
  rw [Deg.side, Deg.chainReg_charges, Deg.chainReg_test] at hc
  rw [← Deg.grade_side] at he
  have hg : (d.grade c).EIGood e := by
    apply good hd hc hX hb (f' := fun i ↦ c.gradeF (f i))
    rw [Deg.Small, he]
    exact k.small
  refine ⟨c, ⟨hs,hc,hg⟩, ?_⟩
  exact pert hg (hd.improve_grade hc) he hx (c.gradeF_flag hm) (c.pair_flag_gradeF hm)

theorem zoomRefine {c} (hc : Usable d e c)
    (ha : 0 ≤ a) {f} (hf : ∀ i, (d.grade c).Adm (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c' : FChain L) (r : c.Refine c'),
      Usable d e c' ∧ Near (d.grade c) f a (d.grade c') r.trF ε := by
  obtain ⟨b,hX,hb,pert⟩ := choosePerturb hc.good ha hf hε
  have hk : ((d.test b.1).grade c).EGood := by
    rw [← Deg.grade_test]
    exact hc.good.testPD hX
  have ht := hd.toEBase.test hb.1
  obtain ⟨c',r,s,hs,hc',hm,he,-,hx⟩ := ht.window_refine_charges
    ((Deg.chainReg_test ..).mpr hc.reg) hk f hb.2 (show 0 < ε/4 by positivity)
  rw [Deg.chainReg_test] at hc'
  rw [← Deg.grade_test] at hx
  rw [← Deg.grade_test, ← Deg.grade_test] at he
  change ((d.grade c').side (fun i ↦ r.trF (f i)) b).energy = ((d.grade c).side f b).energy at he
  have hg : (d.grade c').EIGood e := by
    apply good hd hc' hX hb (f' := fun i ↦ r.trF (f i))
    rw [Deg.Small, he]
    exact (hc.good.side f hb).small
  refine ⟨c', r, ⟨hs,hc',hg⟩, ?_⟩
  exact pert hg (hd.improve_tr hc' r) he hx hm.trF_scoreFlag hm.pair_scoreFlag

omit hd in
public theorem zoom : Zoom.{u} :=
  ⟨fun h ↦ ⟨fun ha _ hf ↦ zoomGrade h ha hf, fun hc _ _ _ ha ↦ zoomRefine h hc ha⟩⟩

end OAI.NumberTheory.BSD.RADCOM.FrameBridge
