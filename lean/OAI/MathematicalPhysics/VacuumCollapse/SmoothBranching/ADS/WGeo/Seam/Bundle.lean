module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam.Returns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCurveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoShiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MacroStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.AstroSets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Beat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl

/-!
# From alignment to yard

Euler residual: on the collar the metric equals the laboratory one in
our gauge; in the interior we include the negligible correction. We
construct a shadow from background AdS in order to have exact equality
at the wall. We assemble the yard geometry. Finally we read off
two-step drift and the frequency weight, infer one-step drift by
π-repeatability and a Lipschitz estimate, and obtain `YardOptics`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter _root_.Matrix Ultra DiskChart
open scoped Real Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Yard (Solves Nice bulk)
open Wave

/-! ## Naturality -/

section

structure Converter (φ : Tran) (a : V 4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  scale : ContDiff ℝ ∞ a
  det (x) : (jacmat φ x).det ≠ 0
  pos (x) : 0 < a x
  ratio (x) : defZ x = a x * defZ (φ x)

def receive (φ : Tran) (a : V 4 → ℝ) (r : Rep) : Rep :=
  diskPull φ (fun x => (a x ^ 2)⁻¹) r

variable {φ ψ : Tran} {a : V 4 → ℝ} {g h : Rep} {x : V 4}

lemma metric_nice (hg : Nice g) (x : V 4) : Coord.IsMetricAt ∞ g x :=
  ⟨hg.smooth.contDiffAt, .of_forall (fun y => (hg.sliced y).isSymm), det_sliced (hg.sliced x)⟩

lemma metric_bulk (hg : Coord.IsMetricAt ∞ g x) (hz : 0 < defZ x) :
    Coord.IsMetricAt ∞ (bulk g) x :=
  ⟨((z_CD.contDiffAt.pow 2).inv (pow_ne_zero 2 hz.ne')).smul hg.contDiffAt,
   hg.eventually_isSymm.mono (fun _ hy => hy.smul _),
   by rw [bulk,det_smul]; exact mul_ne_zero (pow_ne_zero _ (by positivity)) hg.det_ne⟩

lemma bulk_congr (e : g =ᶠ[𝓝 x] h) : bulk g =ᶠ[𝓝 x] bulk h :=
  e.mono fun _ he => congrArg (_ • ·) he

namespace Converter

variable (H : Converter φ a)
include H

lemma side : SideMap φ :=
  SideMap.of_ratio H.smooth (fun x _ => H.pos x) fun x _ => H.ratio x

lemma smooth_receive {r : Rep} (hr : ContDiffAt ℝ ∞ r (φ x)) :
    ContDiffAt ℝ ∞ (receive φ a r) x :=
  have hj : ContDiffAt ℝ ∞ (jacmat φ) x := H.smooth.contDiffAt.jacmat (by simp)
  ((H.scale.contDiffAt.pow 2).inv (pow_ne_zero 2 (H.pos x).ne')).smul
    ((hj.matrix_transpose.matrix_mul (hr.comp x H.smooth.contDiffAt)).matrix_mul hj)

lemma physical (h : Rep) :
    bulk (diskPull φ (fun x => a x ^ 2) h) = Coord.pullback φ (bulk h) := by
  funext y
  rw [bulk,diskPull,smul_smul,H.ratio,mul_pow,_root_.mul_inv_rev,
    inv_mul_cancel_right₀ (pow_ne_zero _ (H.pos y).ne'),Coord.pullback,bulk,pull_scale]

variable (e : g =ᶠ[𝓝 x] diskPull φ (fun y => a y ^ 2) h)
    (hh : Coord.IsMetricAt ∞ h (φ x))
include e hh

variable [CurvatureAPI]

lemma solves (hz : 0 < defZ x) {r : Rep} (hs : Solves h r (φ x)) :
    Solves g (receive φ a r) x := by
  have eb := bulk_congr e
  rw [H.physical] at eb
  replace hh := (metric_bulk hh (H.side.interior x hz)).of_le (show 2 ≤ _ from by decide)
  unfold Solves at *
  rw [Coord.ricci_congr eb,eb.eq_of_nhds,hh.ricci_pullback
    (H.smooth.contDiffAt.of_le (by decide)) (H.det x),
    Coord.pullback,Coord.pullback,← pull_scale,← add_pull,hs,pull_scale,
    receive,diskPull,smul_smul,H.ratio x,mul_pow, mul_comm (a x ^ 2),
    mul_inv_cancel_right₀ (pow_ne_zero 2 (H.pos x).ne')]

lemma solves_zero (hz : 0 < defZ x) (hs : Solves h 0 (φ x)) :
    Solves g 0 x := by
  simpa only [Solves,receive,diskPull,Pi.zero_apply,zero_pull,smul_zero]
    using H.solves e hh hz hs

lemma weyl [ConformalAPI] (hg : Coord.IsMetricAt ∞ g x)
    (hs : Coord.weyl h (φ x) = 0) : Coord.weyl g x = 0 := by
  have hp : ContDiffAt ℝ 3 φ x := H.smooth.contDiffAt.of_le (by decide)
  have hh' := hh.of_le (show 2 ≤ _ from by decide)
  have hpz := sub_pull4 (0 : T4 4) 0 (jacmat φ x)
  simp only [sub_self] at hpz
  rw [(hg.of_le (by decide)).conformal_weyl (hh'.pullback hp (H.det x))
    (H.scale.contDiffAt.of_le (by decide)) (H.pos x).ne' e,
    hh'.weyl_pullback hp (H.det x),hs,hpz,smul_zero]

end Converter

def intoLab (φ : Tran) := Canvas.timeFlip ∘ φ

def importMetric (φ : Tran) := diskPull (intoLab φ) (fun y => tint φ y ^ 2)

lemma Dress.converter (hd : Dress φ ψ) : Converter (intoLab φ) (tint φ) :=
  have h := turn_turnable.comp hd.toTurnable
  ⟨h.cd,hd.smooth,h.det,hd.pos,fun x => by rw [intoLab,Function.comp_apply,rev_z]; exact hd.ratio x⟩

lemma Dress.import_eq (hd : Dress φ ψ) (g : Rep) :
    importMetric φ g = get φ (Canvas.rev g) := by
  funext x
  rw [importMetric,diskPull,get,diskPull,Canvas.rev,pull_pull,intoLab,
    jacmat_comp (turn_turnable.cd.differentiable (by decide) _)
      (hd.cd.differentiable (by decide) _),jacmat_timeFlip,Function.comp_apply]

end

/-! ## Tracking the lab -/

section
variable [Request] [Design] [Scene] [Puffer]

def region [UIdx] (x : V 4) := |x 0| ≤ Yard.reach ∧ 0 ≤ defZ x

section
variable [UIdx]

structure Page (g g' : Rep) (φ ψ : Tran) : Prop extends Dress φ ψ where
  nice : Nice g
  raw : Nice g'
  base : Nice preface
  hem : Hem g g'
  origin : g' = importMetric φ preface
  time (x : V 4) : region x → |intoLab φ x 0| ≤ 14 / m

namespace Page
variable {g g' : Rep} {φ ψ : Tran} (h : Page g g' φ ψ) {x : V 4}
include h

lemma north (hx : region x) : 0 ≤ defZ (intoLab φ x) :=
  tube_iff.mp (h.converter.side.mem (tube_iff.mpr hx.2))

lemma active (hx : region x) : Puffer.active (intoLab φ x) :=
  ⟨(h.time x hx).trans (div_le_div_of_nonneg_right (by norm_num) m_pos.le),
    (neg_nonpos.mpr (pow_nonneg d_pos.le _)).trans (h.north hx)⟩

lemma agree (hx : region x) : preface =ᶠ[𝓝 (intoLab φ x)] Puffer.g :=
  Preface.agrees_disk (h.time x hx) (h.north hx)

lemma lab (hx : region x) : g' =ᶠ[𝓝 x] get φ Yard.past := by
  rw [h.origin,Yard.past,← h.import_eq]
  filter_upwards [h.converter.smooth.continuous.continuousAt.eventually (h.agree hx)]
  intro y e
  simp only [importMetric,diskPull,e]

end Page
end

omit [Puffer] in
lemma region_room {x : Hy (V 4)} (hx : Ev (region x)) : Room 5.2 (co x) :=
  hx.mono fun h => h.1.trans (div_le_div_of_nonneg_right (by norm_num) m_pos.le)

namespace Bright
open scoped Ultra.Auction
variable {g g' : Hy Rep} {φ ψ : Hy Tran} (h : Bright g g' φ ψ)
    [Sparse] [DoubleTheory] [PufferOK]
include h

lemma page : Ev (Page g g' φ ψ) := by
  have hr : Ev (∀ x : V 4, region x → |φ x 0| ≤ 14 / m) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hn := near_bound ((h.change.light.near x).map_nhds co_cd.continuous.continuousAt)
    refine (region_room hx).more (show (5.2 : ℝ) < 14 by norm_num) ?_
    simp only [co,Pi.sub_apply,id_eq,Real.norm_eq_abs] at hn ⊢
    aprice [hn]
  filter_upwards [h.change.dressed.1, h.nice, h.other.nice, ready_preface.nice, h.hem,
    h.origin,hr] with i hd hg hg' hp he ho ht
  exact ⟨hd,hg,hg',hp,he,ho.trans (hd.import_eq _).symm,
    fun x hx => by rw [intoLab,Function.comp_apply,Canvas.timeFlip_coord,abs_neg]; exact ht x hx⟩

lemma tracks (j k : ℕ) :
    Ev (∀ x, region x → jnorm j (g - get φ Yard.past) x ≤ m ^ k) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => tinyBound ?_
  refine ((h.jet _ x (region_room hx) (hx.mono fun h => h.2) j).congr ?_).bound
  filter_upwards [hx,h.page] with i hx hp
  exact EventuallyEq.rfl.sub (hp.lab hx).symm

end Bright
end

/-! ## Correcting the vacuum residual -/

def euler (g : Rep) (x : V 4) : Mat 4 4 :=
  (defZ x ^ 2)⁻¹ • (Coord.ricci (bulk g) x + (3 : ℝ) • bulk g x)

def repair (g g' : Rep) : Rep :=
  fun x => if defZ x < 0.1 then 0 else euler g x - euler g' x

def residual (g g' : Rep) (φ : Tran) (r : Rep) : Rep :=
  receive (intoLab φ) (tint φ) r + repair g g'

section
variable {g g' r : Rep} {x : V 4}

lemma euler_congr (h : g =ᶠ[𝓝 x] g') : euler g x = euler g' x := by
  rw [euler,euler,Coord.ricci_congr (bulk_congr h), (bulk_congr h).eq_of_nhds]

lemma solves_iff (hz : 0 < defZ x) : Solves g r x ↔ euler g x = r x :=
  (inv_smul_eq_iff₀ (pow_ne_zero _ hz.ne')).symm

lemma euler_cd (hg : Nice g) (hz : 0 < defZ x) : ContDiffAt ℝ ∞ (euler g) x :=
  have hm := metric_bulk (metric_nice hg x) hz
  ((z_CD.contDiffAt.pow 2).inv (pow_ne_zero 2 hz.ne')).smul
    ((hm.ricci_contDiffAt le_rfl).add ((contDiffAt_const (c := (3 : ℝ))).smul hm.contDiffAt))

lemma repair_small (hz : defZ x < 0.1) : repair g g' =ᶠ[𝓝 x] fun _ => 0 :=
  (z_CD.continuous.continuousAt.eventually (gt_mem_nhds hz)).mono fun _ h => ite_eq_left h

lemma repair_inner (he : Hem g g') (hz : 0 < defZ x) :
    repair g g' =ᶠ[𝓝 x] euler g - euler g' := by
  filter_upwards [z_CD.continuous.continuousAt.eventually (lt_mem_nhds hz)]
    with y (hy : 0 < _)
  rw [repair,Pi.sub_apply]
  split_ifs with hw
  · refine (sub_eq_zero.mpr (euler_congr ?_)).symm
    exact (z_CD.continuous.continuousAt.eventually (Icc_mem_nhds hy
      (hw.trans (by norm_num : (0.1:ℝ)<0.12)))).mono he
  · rfl

lemma repair_cd (he : Hem g g') (hg : Nice g) (hg' : Nice g') :
    ContDiff ℝ ∞ (repair g g') := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases lt_or_ge 0 (defZ x) with hz|hz
  · exact ((euler_cd hg hz).sub (euler_cd hg' hz)).congr_of_eventuallyEq (repair_inner he hz)
  · exact contDiffAt_const.congr_of_eventuallyEq (repair_small (hz.trans_lt (by norm_num)))

variable [Request] [Design] [Scene] [Puffer] [UIdx]
variable {φ ψ : Tran} (h : Page g g' φ ψ) (he : Puffer.WithError Puffer.g r) (hx : region x)
include h he hx

lemma Page.residual_cd : ContDiffAt ℝ ∞ (residual g g' φ r) x :=
  (h.converter.smooth_receive (he.smooth _ (h.active hx) (h.north hx))).add
    (repair_cd h.hem h.nice h.raw).contDiffAt

lemma Page.solves [CurvatureAPI] (hz : 0 < defZ x) :
    Solves g (residual g g' φ r) x := by
  have hx' := h.converter.side.interior x hz
  have hp : Solves preface r (intoLab φ x) := by
    rw [solves_iff hx',euler_congr (h.agree hx),← solves_iff hx']
    exact he.solves _ (h.active hx) hx'
  have hg := (solves_iff hz).mp (h.converter.solves
    (EventuallyEq.of_eq h.origin) (metric_nice h.base _) hz hp)
  rw [solves_iff hz,residual,Pi.add_apply,(repair_inner h.hem hz).eq_of_nhds,Pi.sub_apply,
    ← hg,add_comm,sub_add_cancel]

end

/-! ## Estimates on the residual

The correction is zero on a collar and supported in the interior.
Estimate there just by jet calculus; for the uncorrected part all the
inverses are already taken care of on the pump side except for the
reciprocal of the smooth positive scale.
-/

section
variable {b : Budget} {k : ℕ} {A : Hy ℝ} {x : Hy (V 4)} {g g' : Hy Rep}

lemma pair_const (c : ℝ) : PairAt b k A (fun _ => c) (fun _ => c) x x :=
  .refl (.const (.const _))

lemma pair_entry (h : PairAt b k A g g' x x) (i j : Fin 4) :
    PairAt b k A (fun z => g z i j) (fun z => g' z i j) x x :=
  h.map (entryL i j)

lemma pair_sum {f f' : Hy (V 4 → Fin 4 → ℝ)}
    (h : ∀ i, PairAt b k A (fun z => f z i) (fun z => f' z i) x x) :
    PairAt b k A (fun z => ∑ i, f z i) (fun z => ∑ i, f' z i) x x :=
  by
    generalize (Finset.univ : Finset (Fin 4)) = s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .zero
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma pair_matrix (h : ∀ i j, PairAt b k A (fun z => g z i j) (fun z => g' z i j) x x) :
    PairAt b k A g g' x x :=
  (PairAt.pi fun i => PairAt.pi (h i))

lemma pair_christ (h : PairAt b (k+1) A g g' x x)
    (hi : PairAt b k A (fun z => (g z)⁻¹) (fun z => (g' z)⁻¹) x x) :
    PairAt b k A (Coord.christ g) (Coord.christ g') x x :=
  .pi fun i => .pi fun j => .pi fun r => (pair_const _).mul (pair_sum fun l =>
    (pair_entry hi i l).mul (((pair_entry (h.pd j) r l).add (pair_entry (h.pd r) j l)).sub
      (pair_entry (h.pd l) j r)))

lemma pair_ricci (h : PairAt b (k+2) A g g' x x) {p : Mat 4 4} (hd : p.det ≠ 0)
    (h₀ : Near (𝓝 p) (g x)) (h₀' : Near (𝓝 p) (g' x)) :
    PairAt b k A (Coord.ricci g) (Coord.ricci g') x x := by
  have c := pair_christ h ((PairAt.of_near (contDiffAt_id.matrix_inv hd) h₀ h₀' h.val).comp
    (h.of_le (Nat.le_succ _)))
  have p i j r := (((c.of_le (Nat.le_succ _)).apply i).apply j).apply r
  have d l i j r := (((c.pd l).apply i).apply j).apply r
  exact pair_matrix fun j l => pair_sum fun i => ((d i i l j).sub (d l i i j)).add
    (pair_sum fun a => ((p i i a).mul (p a l j)).sub ((p i l a).mul (p a i j)))

end

section
variable [Request] [Design] [Scene] [Sparse] {g g' : Hy Rep} {φ ψ : Hy Tran}
    {x : Hy (V 4)}

omit [Sparse] in
lemma row_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (V 4 → F)}
    {p : V 4} {f₀ : V 4 → F} (h : Says p f₀ (row f)) (j : Hy ℤ) (hx : Near (𝓝 p) x) :
    AllJetAt coin 1 f (tick j + x) :=
  jet_row.mp fun n => (h.pair j hx n).left

lemma Link.repair [DoubleTheory] (h : Link g g') (hx : Ev (region x)) (k : ℕ) :
    AllJetAt coin (m ^ k) (Seam.repair g g') x := by
  have hz := hx.mono fun h => h.2
  obtain ⟨j,p,y,hp,hy,e⟩ := north_row hz
  subst x
  have hn : Near (𝓝 (defZ p)) (defZ (tick j + y)) := by
    simp only [z_row]
    exact hy.map_nhds z_CD.continuous.continuousAt
  rcases hp.eq_or_lt with hp|hp
  · exact AllJetAt.zero.congr ((hn.mem (gt_mem_nhds (show defZ p < 0.1 by
      rw [← hp]; norm_num))).mono fun h => repair_small h)
  suffices AllJetAt coin (m ^ k) (euler g - euler g') (tick j + y) from this.congr
    ((h.hem.and (hn.mem (lt_mem_nhds hp))).mono fun hh => repair_inner hh.1 hh.2)
  let a (z : V 4) := (defZ z ^ 2)⁻¹
  have ha : Near (𝓝 (a p)) (a (tick j + y)) :=
    hn.map_nhds ((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ hp.ne'))
  have hd : (a p • bg p).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hp.ne'))) (det_bg p)
  have haj : AllJetAt coin 1 a (tick j + y) :=
    jet_row.mp ((AllJetAt.of_near (f := a)
      ((z_CD.contDiffAt.pow _).inv (pow_ne_zero _ hp.ne')) hy).congr
        (.of_forall (.of_forall (by simp [row,a,z_row]))))
  intro l
  have c (i : ℕ) : PairAt coin i (m ^ k) (bulk g) (bulk g') (tick j + y) (tick j + y) :=
    (PairAt.refl (haj i)).smul (.mk_same (row_jet (h.read p) j hy i)
      (row_jet (h.other.read p) j hy i) (h.jet k _ (region_room hx) hz i))
  have r := pair_ricci (c (l+2)) hd (ha.smul ((h.read p).near j hy))
    (ha.smul ((h.other.read p).near j hy))
  exact ((PairAt.refl (haj l)).smul (r.add ((pair_const _).smul (c l)))).sub_jet

lemma Gentle.receive {r : Hy Rep} {A : Hy ℝ} (h : Gentle φ ψ) (hz : Ev (0 ≤ defZ x))
    (hr : AllJetAt coin A r (intoLab φ x)) :
    AllJetAt coin A (Seam.receive (intoLab φ) (tint φ) r) x := by
  obtain ⟨j,p,y,_,hy,e⟩ := north_row hz
  subst x
  have hs : Says p Canvas.timeFlip (fun l z => intoLab φ (tick l + z) - tick (-l)) := by
    refine ((h.light.lane p).map _ turn_turnable.cd).as fun _ _ _ =>
      .of_forall fun {_} => sub_eq_iff_eq_add.mpr ?_
    rw [add_comm (Canvas.timeFlip _),← turn_tick,lane,add_sub_cancel]
    rfl
  have hj : AllJetAt coin 1 (jacmat (intoLab φ)) (tick j + y) := by
    refine jet_row.mp ((show AllJetAt _ _ _ _ from fun n =>
      (hs.jac.pair j hy n).left).congr ?_)
    exact .of_forall fun {_} => .of_forall fun z => by
      simp only [row, jacmat, pd, fderiv_sub_const, fderiv_comp_add_left]
  have hc : AllJetAt coin A (r ∘ intoLab φ) (tick j + y) := by
    refine jet_row.mp ?_
    let f : Hy Tran := fun z => intoLab φ (tick j + z) - tick (-j)
    have h₁ : AllJetAt coin 1 f y := fun n => (hs.pair j hy n).left
    have h₂ : AllJetAt coin A (row r (-j)) (f y) :=
      jet_row.mpr (by simpa only [f,add_sub_cancel] using hr)
    exact (h₁.comp_left h₂).congr
      (.of_forall fun {_} => .of_forall fun z => by simp [row,f])
  have ha : AllJetAt coin 1 (fun z => (tint φ z ^ 2)⁻¹) (tick j + y) :=
    row_jet ((h.tint_read p).post (fun z => (z^2)⁻¹)
      ((eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)).mono fun _ h =>
        (contDiffAt_id.pow 2).inv (pow_ne_zero 2 h))) j hy
  exact (ha.smul (((hj.map transposeL).bilinear matrixMulB hc).bilinear matrixMulB hj)).mono
    (by simp only [one_mul,mul_one]; exact .refl _)

variable [Puffer] [PufferOK] [DoubleTheory] [CurvatureAPI]

lemma Bright.euler (h : Bright g g' φ ψ) :
    ∃ s : Hy Rep,
      Ev (∀ x, region x → ContDiffAt ℝ ∞ s x ∧ (0 < defZ x → Solves g s x)) ∧
      ∀ j k : ℕ, Ev (∀ x, region x → jnorm j s x ≤ m ^ k) := by
  obtain ⟨r,he,hb⟩ := PufferOK.euler
  refine ⟨residual g g' φ r,?_,fun j k => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_⟩
  · filter_upwards [he,h.page] with i he hp
    exact fun _ hx => ⟨hp.residual_cd he hx,hp.solves he hx⟩
  · have hr : AllJetAt coin (m ^ (k+1)) r (intoLab φ x) := by
      refine fun l => ⟨?_,.of_le (.of_forall (jnorm_nonneg ..)) ?_⟩
      · filter_upwards [he,hx,h.page] with i he hx hp
        exact (he.smooth _ (hp.active hx) (hp.north hx)).of_le
          (WithTop.coe_le_coe.mpr le_top)
      · filter_upwards [hb l (k+1),hx,h.page] with i hb hx hp
        exact hb _ (hp.active hx) (hp.north hx)
    exact tinyBound (((h.change.receive (hx.mono fun h => h.2) hr).add (h.repair hx _) j).bound)

end

/-! ## Shadow metric

Compare with exact AdS, in a gauge incorporating the screw as well
as our own gauge. Use a cutoff only on the other side to get a tame
extension.
-/

section
open Collar (screw shift tilt)
variable [Collar.ShiftAPI] (D : ℝ) (w : V 3)

lemma screw_cd : ContDiff ℝ ∞ (screw D w) :=
  contDiff_iff_contDiffAt.mpr fun x => (Cal.niceV_real.mp (Collar.nice_screw D w x)).self_of_nhds

lemma screw_jac (x : V 4) : jacmat (screw D w) x = Cal.Jac (screw D w) x := by
  ext i j
  rw [jacmat,of_apply,Cal.Jac,of_apply,Cal.D_real]
  exact (pd_apply ((screw_cd D w).differentiable (by decide) x) i).symm

lemma screw_pull :
    shift D w = diskPull (screw D w) (fun _ => (1:ℝ) ^ 2) bg := by
  funext x
  rw [diskPull,one_pow,one_smul,screw_jac]
  exact (Collar.pull_screw D w x).symm

lemma screw_parity : Parity (shift D w) := by
  rw [screw_pull]
  refine Parity.act flip_bg (screw_cd D w) (fun x => ?_) fun _ => rfl
  change screw D w (Collar.put (x 0) (-sp x)) =
    Collar.put (screw D w x 0) (-Collar.tail (screw D w x))
  simp only [Collar.screw,Collar.put_zero,Collar.tail_put,mulVec_neg]
  rfl

lemma screw_converter (hd : 1 + D ≠ 0) : Converter (screw D w) (fun _ => 1) :=
  ⟨screw_cd D w,contDiff_const,fun x => by rwa [screw_jac,Collar.det_screw],
    fun _ => zero_lt_one,fun x => by rw [one_mul]; exact (Collar.z_screw D w x).symm⟩

abbrev ScrewParams := ℝ × V 3

omit [Collar.ShiftAPI] in
lemma shift_cd :
    ContDiff ℝ ∞ (fun z : ScrewParams × V 4 => shift z.1.1 z.1.2 z.2) := by
  have ht : ContDiff ℝ ∞ (fun z : ScrewParams × V 4 => tilt z.1.1 z.1.2 (sp z.2)) := by
    refine contDiff_matrix.mpr fun i j => ?_
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Collar.tilt,Collar.block_zero,Collar.block_succ,Collar.put_zero,Collar.put_succ]
    · exact contDiff_const.add contDiff_fst.fst
    · exact contDiff_const
    · simp only [Pi.neg_apply,Collar.spin]
      have u (i k : Fin 3) :
          ContDiff ℝ ∞ (fun z : ScrewParams × V 4 => z.1.2 i * sp z.2 k) :=
        (contDiff_pi.mp contDiff_fst.snd i).mul (contDiff_pi.mp (contDiff_sp.comp contDiff_snd) k)
      split_ifs <;> exact ((u _ _).sub (u _ _)).neg
    · exact contDiff_const
  exact (ht.matrix_transpose.matrix_mul (cd_bg.comp contDiff_snd)).matrix_mul ht

def fog (p : ScrewParams) (x : V 4) : Mat 4 4 :=
  let p' := shutter 0.1 0.2 (-defZ x) • p
  shift p'.1 p'.2 x

omit [Collar.ShiftAPI] in
lemma fog_cd : ContDiff ℝ ∞ (Function.uncurry fog) := by
  let f (z : ScrewParams × V 4) := (shutter 0.1 0.2 (-defZ z.2) • z.1,z.2)
  have hf : ContDiff ℝ ∞ f :=
    (((shutter_CD 0.1 0.2).comp (z_CD.comp contDiff_snd).neg).smul contDiff_fst).prodMk contDiff_snd
  have : Function.uncurry fog = (fun z => shift z.1.1 z.1.2 z.2) ∘ f := by
    funext z
    simp only [Function.uncurry,fog,Function.comp_apply,f]
  rw [this]
  exact shift_cd.comp hf

lemma fog_zero : fog 0 = bg := by
  funext x
  simp only [fog,smul_zero,Prod.fst_zero,Prod.snd_zero,Collar.shift_zero]
  rfl

omit [Collar.ShiftAPI] in
lemma fog_row (p : ScrewParams) (j : ℤ) (x : V 4) :
    fog p (tick j + x) = fog p x := by
  simp only [fog,z_row,Collar.shift,Collar.g,
    show Collar.tail (tick j + x) = Collar.tail x from sp_row ..]

omit [Collar.ShiftAPI] in
lemma fog_north (p : ScrewParams) {x : V 4} (hx : 0 ≤ defZ x) :
    fog p =ᶠ[𝓝 x] shift p.1 p.2 := by
  filter_upwards [z_CD.continuous.continuousAt.eventually (lt_mem_nhds
    (show -0.1 < defZ x from (by norm_num : (-0.1:ℝ)<0).trans_le hx))]
    with y (hy : -0.1 < defZ y)
  simp only [fog,shutter_one (by norm_num : (0.1:ℝ) < 0.2) (neg_le.mp hy.le),one_smul]

lemma fog_modes (p : ScrewParams) : Modes (fog p) where
  parity x := by simp only [fog,z_flip]; exact screw_parity _ _ x
  south x hx := by
    simp only [fog,shutter_zero (by norm_num : (0.1:ℝ)<0.2)
      (by linarith : 0.2 ≤ -defZ x), zero_smul,Prod.fst_zero,Prod.snd_zero,Collar.shift_zero]
    rfl
  symm x := pull_symm _ _ (isSymm_diagonal _)

end

section
variable [Request] [Design] [Scene] [Puffer]

def param [UIdx] : ScrewParams := (Puffer.d0,Puffer.ω)

variable [PufferOK] [Sparse]

lemma param_speed : ‖param‖ ≲[coin] √M := by
  have hs : Ev (‖param‖ ≤ M * d ^ (-(c 158 : ℝ))) :=
    PufferOK.speed.mono fun h => (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))).trans h
  exact .trans (.of_le (.of_forall (norm_nonneg _)) hs) (by price [])

variable [Collar.ShiftAPI]

lemma calm_fog : Calm (fog param) := by
  refine Calm.make (.of_forall (fog_modes _)) fun p => ?_
  have h := ((Says.amplitude param_speed).prodMk (Says.standard (x₀ := p) contDiff_id)).map _ fog_cd
  change Says p (fog 0) _ at h
  rw [fog_zero] at h
  exact h.as fun _ _ _ => .of_forall (fog_row ..)

omit [PufferOK] [Sparse] [Collar.ShiftAPI] in
def shadow [UIdx] (φ : Tran) := get φ (Canvas.rev (fog param))

variable {φ ψ : Hy Tran}

lemma Gentle.calm_shadow (h : Gentle φ ψ) : Calm (shadow φ) :=
  calm_fog.reverse.gauge h

variable [DoubleTheory] [CurvatureAPI] [ConformalAPI] [GeoCurveTheory]

lemma fog_vacuum : Ev (∀ x, 0 ≤ defZ x →
    Coord.weyl (fog param) x = 0 ∧ (0 < defZ x → Solves (fog param) 0 x)) := by
  have hs : Ev (‖param‖ < 1) := by price [param_speed]
  filter_upwards [calm_fog.nice,hs] with i hg hs x hx
  have hp := screw_converter param.1 param.2 (neg_lt_iff_pos_add'.mp
    (neg_lt_of_abs_lt ((norm_fst_le _).trans_lt hs))).ne'
  have e := (fog_north param hx).trans (EventuallyEq.of_eq (screw_pull _ _))
  exact ⟨hp.weyl e (GeoCurveTheory.bg_metric _) (metric_nice hg x) (GeoCurveTheory.bg_weyl _),
    fun hz => hp.solves_zero e (GeoCurveTheory.bg_metric _) hz (by
      have hx := hp.side.interior x hz
      rw [Solves,show bulk bg = bgAdS from rfl, GeoCurveTheory.bgAdS_ricci _ hx.ne',
        neg_smul,neg_add_cancel,Pi.zero_apply,smul_zero])⟩

lemma Bright.shadow {g g' : Hy Rep} (h : Bright g g' φ ψ) : Ev (∀ x, region x →
    Coord.weyl (Seam.shadow φ) x = 0 ∧
    (0 < defZ x → Solves (Seam.shadow φ) 0 x) ∧
    (defZ x = 0 → Seam.shadow φ x = g x)) := by
  filter_upwards [calm_fog.nice, h.change.calm_shadow.nice, fog_vacuum, h.page, PufferOK.wall]
    with i h₀ h₁ hv hp hw x hx
  have eqn : Seam.shadow φ = importMetric φ (fog param) := (hp.import_eq _).symm
  obtain ⟨hw',hs⟩ := hv _ (hp.north hx)
  have hm := metric_nice h₀ (intoLab φ x)
  refine ⟨hp.converter.weyl (EventuallyEq.of_eq eqn) hm (metric_nice h₁ _) hw',
    fun hz => hp.converter.solves_zero (EventuallyEq.of_eq eqn) hm hz
      (hs (hp.converter.side.interior _ hz)), fun hz => ?_⟩
  rw [hp.hem x (by rw [hz]; norm_num),hp.origin,eqn,importMetric,diskPull,diskPull,
    (hp.agree hx).eq_of_nhds,hw _ (hp.active hx) (hp.converter.side.wall _ hz),
    (fog_north param (hp.north hx)).eq_of_nhds]
  rfl

end

/-! ## Geometric assembly -/

section

variable [Request] [Design] [Scene]

class Bundle [Puffer] where
  yard : Yard
  ok : @YardOK _ _ _ yard
  gate : @YardGate _ _ _ _ yard
  prism : @YardPrism _ _ _ yard
  returns : @YardRepeat _ _ _ yard

variable [Puffer]

section
variable [Bundle]

@[instance_reducible] def bundleYard : Yard := Bundle.yard
lemma bundleOK : @YardOK _ _ _ bundleYard := Bundle.ok
lemma bundleGate : @YardGate _ _ _ _ bundleYard := Bundle.gate
lemma bundlePrism : @YardPrism _ _ _ bundleYard := Bundle.prism
lemma bundleReturns : @YardRepeat _ _ _ bundleYard := Bundle.returns

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.WGeo.Seam.bundleYard
  SmoothBranching.ADS.WGeo.Seam.bundleOK
  SmoothBranching.ADS.WGeo.Seam.bundleGate
  SmoothBranching.ADS.WGeo.Seam.bundlePrism
  SmoothBranching.ADS.WGeo.Seam.bundleReturns

end

open Ringing

variable [Sparse] [DoubleTheory] [GaugeBridge] [CutTheory] [Ray.FlowTheory] [Ray.GaugeTheory]
    [Ray.ShortTheory] [Ray.CrossTheory] [Align.Map.NormalAPI] [GeoCurveTheory]
    [Collar.ShiftAPI] [Seeley.Theory] [CurvatureAPI] [ConformalAPI] [PufferOK] [WallRay]

lemma exists_bundle : Nonempty Bundle := by
  obtain ⟨g,g',φ,ψ,h⟩ := alignment
  obtain ⟨s,h₀,h₁⟩ := h.euler
  let y : Yard := ⟨g,circle g,shadow φ,s,φ,ψ,tint φ⟩
  have hc := settled h.toSettled
  have hs := h.change.calm_shadow
  have hd := h.change.dressed
  have h_setup : Ev Yard.Setup := by
    filter_upwards [h.aligned,hc.aligned,agrees h.toSettled,h.radial,h₀,hs.nice,h.shadow]
      with i hg hc ha hr he hn hw
    refine ⟨hg, hc, periodic (hush lead g),
      fun x hx => ha x (hx.trans (le_add_of_nonneg_right zero_le_one)),
      ?_, fun x ht hz => (he x ⟨ht,hz⟩).1, fun x ht hz => (he x ⟨ht,hz.le⟩).2 hz, hn,
      fun x ht hz => (hw x ⟨ht,hz.le⟩).2.1 hz, fun x ht hz => (hw x ⟨ht,hz⟩).1,
      fun x ht hz => (hw x ⟨ht,hz.ge⟩).2.2 hz⟩
    intro k _ x hx hx'
    rw [add_comm]
    have b : (1:ℝ)/5 ≤ 0.24 := by norm_num
    exact hr k x ⟨hx'.trans b,hx.trans b⟩
  have h_gauge : Ev Yard.Gauge :=
    hd.1.mono fun d =>
      ⟨d.cd,d.cd_inv,d.left,d.right,d.flip,d.smooth,d.pos,d.tint_flip,d.ratio⟩
  have h_ok : YardOK :=
    ⟨h_setup,h_gauge,h.close _,hc.close _,hs.close _,h.change.light.small _,
      h.change.symm.light.small _,hd.2.small _,
      fun j k => (h₁ j k).mono fun e x ht hz => e x ⟨ht,hz⟩⟩
  have h_gate : YardGate :=
    ⟨⟨h.page.mono (fun e x ht hz hw => (e.hem x ⟨hz,hw.trans (by norm_num)⟩).trans
        (e.lab ⟨ht,hz⟩).eq_of_nhds),
      fun j k => (h.tracks j k).mono fun e x ht hz => e x ⟨ht,hz⟩⟩⟩
  have h_prism : YardPrism := ⟨h.change.even.mono fun e => e.cd⟩
  have h_repeat : YardRepeat :=
    ⟨h.ray,hc.ray,h.returns.mono (fun h => h _),h.circle_returns,h.step⟩
  exact ⟨y,h_ok,h_gate,h_prism,h_repeat⟩

@[instance_reducible] def makeBundle : Bundle := Classical.choice exists_bundle

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Seam.makeBundle

end

/-! ## Full-cycle yard displacement -/

open Yard (sky dome reach span time)
open Years Ray Wave.WStable

lemma nz_of_rad {p : V 3} (h : rad p = 1) : p ≠ 0 :=
  rad_pos_iff.mp (h.symm ▸ zero_lt_one)

lemma turn_norm (x y : Point) :
    ‖pack (turn x) - pack (turn y)‖ = ‖pack x - pack y‖ := by
  rw [pack_dist,pack_dist]
  simp [turn]

variable [Request] [Design] [Scene]

def Within [UIdx] (t : ℝ) : Prop := |t| ≤ reach

lemma Within.medal [UIdx] {t : ℝ} (h : Within t) : |-t| ≤ 10 / m := by
  rw [abs_neg]
  exact h.trans (div_le_div_of_nonneg_right (by norm_num) m_pos.le)

lemma big [Sparse] : Ev (20 * π ≤ reach ∧ Yard.span ≤ reach) :=
  (show Ev (20 * π ≤ reach) by unfold reach; price []).and
    (by unfold reach Yard.span; price [])

def Drift [Yard] [UIdx] : Prop :=
  ∀ t : ℝ, Within t → Within (t+2*π) → ∀ x : Point, rad x.2 = 1 →
    ‖pack (flow sky .pos t (t+2*π) x) - pack x‖ ≤ M ^ (0.85 : ℝ)

section
variable [Sparse] [Yard] [YardOK] [YardPrism]
variable [Puffer] [PufferOK] [YardGate] [Book] [GaugeUp] [Rudder]
variable [SecMetric] [OptNorm] [LoopTheory] [RayStep]

lemma drift_bound : Ev Drift := by
  have hb : Ev (M ^ (1.23:ℝ) + glow^2 * M ^ (-0.004:ℝ) ≤ M ^ (0.85:ℝ)) := by
    unfold glow
    price []
  filter_upwards [hb,LoopTheory.loop, LoopTheory.yard, RayStep.medal]
    with i hb hl hy hw t ht ht' x hx
  obtain ⟨w,hw⟩ := hw
  obtain ⟨p,hp,-⟩ := hw.step (-t) ht.medal
  have hx' : rad (turn x).2 = 1 := (rad_neg _).trans hx
  rw [← turn_norm]
  have e := hy t ht ht' p hp (turn x) hx'
  rw [turn_turn] at e
  refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add e ?_).trans hb)
  rw [norm_sub_rev, add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),hp.a]
  exact mul_le_mul_of_nonneg_left ((hl p hp.toReady).speed.norm _ (by rw [hx']; norm_num))
    (sq_nonneg _)

lemma makeCalibration : Calibration := by
  constructor
  filter_upwards [big,drift_bound] with i h hd t ht
  have h' : reach / 2 + 2 * π ≤ reach := by linarith only [h.1,Real.pi_pos]
  refine hd _ (ht.trans (by linarith only [h',Real.pi_pos])) ((abs_add_le ..).trans ?_)
  rw [abs_of_pos (show 0 < 2 * π by positivity)]
  exact (add_le_add_left ht _).trans h'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Seam.makeCalibration

end

def Inside [UIdx] (j : ℤ) : Prop := Within (time j)

structure Flight [Yard] [Pace] [Rudder] [UIdx] : Prop where
  weight : ∃ w, Weight sky reach (d ^ (-(c 149:ℝ))) w
  aim (j : ℤ) (he : j % 2 = 0) (hj : Inside j) (hk : Inside (j+2))
      (p : V 3) (hp : rad p = 1) :
    ‖mark sky j (j+2) p - (p - (2 * π * sigma) • Rudder.now.vec p)‖ ≤ M ^ (1.07 : ℝ)

section
omit [Request] [Design] [Scene]

lemma time_two (j : ℤ) : time (j+2) = time j + 2*π := by
  rw [time_add]
  norm_num [time]

lemma vel_time [SecMetric] [OptNorm] [LoopTheory] [Delay.API] [FlowTheory]
    [TaylorTheory] {p : Prism} (hs : Grav.State p.wave) {j : ℤ} (he : j % 2 = 0)
    {x : Point} (hx : rad x.2 = 1) :
    p.velocity (-time j) x = p.velocity 0 x := by
  obtain ⟨u,rfl⟩ := Int.dvd_of_emod_eq_zero he
  rw [show -time (2*u) = 0 + (-u) • (2 * π) by simp [time]; ring]
  exact ((p.velocity_period (p.models hs) (nz_of_rad hx)).zsmul (-u)) 0

lemma weight_hom [FlowTheory] {g : Ray.Metric} (hg : Good g) {w : Point → ℝ} {A s t : ℝ}
    (degree : ∀ x : Point, ∀ r : ℝ, 0 < r → w (x.1,r • x.2) = r * w x)
    (unit : ∀ x : Point, rad x.2 = 1 → w (flow g .pos s t x) ≤ A * w x)
    (y : Point) (hy : y.2 ≠ 0) :
    w (flow g .pos s t y) ≤ A * w y := by
  let x : Point := (y.1, dir y.2)
  have hx : rad x.2 = 1 := rad_dir hy
  have hr := rad_pos_iff.mpr hy
  rw [show y = (x.1,rad y.2 • x.2) from Prod.ext rfl (rad_smul_dir _).symm,
    hg.flow_smul _ _ _ (nz_of_rad hx) hr, degree _ _ hr, degree _ _ hr,
    mul_left_comm A]
  gcongr
  exact unit x hx

end

section
variable [Sparse] [Yard] [YardOK] [YardPrism]
variable [Puffer] [PufferOK] [YardGate] [Book] [GaugeUp] [Rudder]
variable [SecMetric] [OptNorm] [LoopTheory] [RayStep]
variable [Pace] [Beat] [YardRepeat] [Delay.API] [FlowTheory] [TaylorTheory]

lemma flight : Ev Flight := by
  have hb : Ev (M ^ (1.23:ℝ) ≤ M ^ (1.22:ℝ)) := by price []
  have hb' : Ev (M ^ (1.23:ℝ) + M ^ (1.08:ℝ) ≤ M ^ (1.07:ℝ)) := by price []
  filter_upwards [hb,hb',Beat.eq,YardRepeat.long.good,LoopTheory.yard,RayStep.medal]
    with i hb hb' hσ hg hy hw
  obtain ⟨w,hw⟩ := hw
  rw [← hσ] at hw
  have key {j : ℤ} (he : j % 2 = 0) (hj : Inside j) (hk : Inside (j+2)) {p : Prism}
      (hp : p.Fits Puffer.g (-time j)) (x : Point) (hx : rad x.2 = 1) :
      ‖pack (turn (flow sky .pos (time j) (time (j+2)) x)) - pack (turn x) +
        p.a^2 • p.velocity 0 (turn x)‖ ≤ M ^ (1.23:ℝ) := by
    have hx' : rad (turn x).2 = 1 := (rad_neg _).trans hx
    have h := hy (time j) hj (by rw [← time_two]; exact hk) p hp (turn x) hx'
    rwa [turn_turn, ← time_two, vel_time hp.state he hx'] at h
  have degree (x : Point) (r : ℝ) (hr : 0 < r) :
      w (turn (x.1,r • x.2)) = r * w (turn x) := by
    rw [← hw.degree _ r hr,turn,turn]
    dsimp
    rw [smul_neg]
  refine ⟨⟨fun _ x => w (turn x), ?_, ?_, fun _ => degree, ?_, ?_⟩, ?_⟩
  · intro _ x
    simpa only [turn,rad_neg] using hw.lower (turn x)
  · intro _ x
    simpa only [turn,rad_neg] using hw.upper (turn x)
  · intro _ x y hx hy
    rw [← turn_norm]
    apply hw.lip
    · simpa only [InBand,turn,rad_neg] using hx
    · simpa only [InBand,turn,rad_neg] using hy
  · intro j hj hk he
    obtain ⟨p,hp,hs,-⟩ := hw.step (-time j) (Within.medal hj)
    exact weight_hom hg (w := fun x => w (turn x)) degree fun x hx =>
      hs _ _ ((rad_neg _).trans hx) ((key he hj hk hp x hx).trans hb)
  · intro j he hj hk q hq
    obtain ⟨p,hp,-,hs⟩ := hw.step (-time j) (Within.medal hj)
    have hh := (norm_snd_le _).trans (key he hj hk hp (1,q) hq)
    change ‖- mark sky j (j+2) q - (-q) + p.a^2 • (p.velocity 0 (1,-q)).2‖ ≤ _ at hh
    refine le_trans ?_ ((add_le_add hh (hs q hq)).trans hb')
    rw [add_comm ‖_‖]
    refine le_trans ?_ (norm_sub_le ..)
    exact le_of_eq (congrArg _ (by abel))

end

lemma vec_neg [UIdx] {f : Current} (h : f.Base) (q : V 3) :
    f.vec (-q) = - f.vec q := by
  simp only [Current.vec, Pi.neg_apply, h.even_r _, h.odd_u _, h.even_spin _,
    cross3_neg, smul_neg, neg_smul, neg_neg]
  abel

omit [Request] [Design] [Scene] in
lemma mark_rescale [FlowTheory] {g : Ray.Metric} (hg : Good g) (j k : ℤ)
    (p : V 3) (hp : rad p = 1) (q : V 3) (e e' : ℝ) (he : 0 < e)
    (hq : mark g j k (e • p) = e' • q) :
    (e'/e) • q = mark g j k p := by
  rw [div_eq_inv_mul,mul_smul, ←hq, mark_scale hg _ _ (nz_of_rad hp) he,
    inv_smul_smul₀ he.ne']

section
variable [Sparse] [Yard] [YardOK] [YardPrism]
variable [Puffer] [PufferOK] [YardGate] [Book] [GaugeUp] [Rudder]
variable [SecMetric] [OptNorm] [LoopTheory] [RayStep]
variable [Pace] [Beat] [YardRepeat] [Delay.API] [FlowTheory] [TaylorTheory]

lemma makeYardStep [RudderOK] : YardStep := by
  constructor
  have hb : Ev (M ^ (1.07:ℝ) ≤ M ^ (1.04:ℝ)) := by price []
  filter_upwards [flight,RudderOK.base,YardRepeat.long.good,hb]
    with i h hr hg hb j hj ht ht' n n' e e' he hp
  unfold Current.Step
  have hn : rad n.1 = 1 := rad_eq_one.mpr n.2
  rcases hp with hp|hp
  · rw [mark_rescale hg _ _ _ hn _ _ _ he hp]
    exact (h.aim j hj ht ht' _ hn).trans hb
  · have hn' : rad (-n.1) = 1 := (rad_neg _).trans hn
    rw [← smul_neg, ← smul_neg] at hp
    rw [← norm_neg, neg_sub', neg_sub', ←smul_neg,
      mark_rescale hg _ _ _ hn' _ _ _ he hp, ← smul_neg, ←vec_neg hr]
    exact (h.aim j hj ht ht' _ hn').trans hb

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Seam.makeYardStep

end

/-! ## From two steps to one -/

omit [Request] [Design] [Scene] in
/-- Linearize the composition of successive displacements. -/
lemma split_error [FlowTheory] {g : Ray.Metric} {L : ℝ} (hl : L ≤ 1/4)
    (hb : Bounds (joint g .pos - joint empty .pos) 1 π (1/2) 2 L)
    (j : ℤ) {p : V 3} (hp : rad p = 1) :
    let q := mark g j (j+1) p
    ‖mark g (j+1) (j+2) q - q - (mark g (j+1) (j+2) p - p)‖ ≤ L * ‖q-p‖ := by
  intro q
  have h1 : (1:ℝ) ∈ Icc (1/2) 2 := by norm_num
  have bp : band (1/2) 2 (pack (1,p)) :=
    ⟨(rad_eq_one.mpr (1:S3).2).symm ▸ h1,hp.symm ▸ h1⟩
  have pne : ((1:S3),p).2 ≠ 0 := nz_of_rad hp
  have hd : ‖q-p‖ ≤ 1/4 := by
    have h := hb.norm (x := (time j, time (j+1), pack (1,p)))
      ⟨(stride_dist j .pos).le,bp⟩
    simp only [Pi.sub_apply,joint,liftFlow_pack,flow_empty .pos _ _ pne] at h
    exact (norm_snd_le _).trans (h.trans hl)
  have dq : |rad q - 1| ≤ 1/2 := by
    rw [← hp]
    refine (abs_rad_sub_rad_le ..).trans ((rad_le _).trans ?_)
    rw [hp]
    apply le_trans (b := 2*(1/4))
    · gcongr
      rw [Real.sqrt_le_iff]; norm_num
    · norm_num
  have bq : band (1/2) 2 (pack (1,q)) :=
    ⟨bp.q,show rad q ∈ _ from
      ⟨by linarith only [(abs_le.mp dq).1], by linarith only [(abs_le.mp dq).2]⟩⟩
  have qne : ((1:S3),q).2 ≠ 0 := (bq.valid (by norm_num)).2
  have ht : |time (j+2) - time (j+1)| ≤ π := by
    rw [show j+2 = j+1+1 by omega]
    exact (stride_dist (j+1) .pos).le
  have h := hb.leg_lip ht bq bp
  rw [pack_dist (1,q) (1,p), dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h
  simp only [Pi.sub_apply,joint,liftFlow_pack,flow_empty .pos _ _ pne,
    flow_empty .pos _ _ qne] at h
  exact (norm_snd_le _).trans h

variable [Yard]

lemma error_lip [Sparse] [YardOK] [YardRepeat] [ShortTheory] [DoubleTheory] :
    Ev (Bounds (joint sky .pos - joint empty .pos) 1 π (1/2) 2 (M ^ (0.4:ℝ))) := by
  obtain ⟨C,δ,_,hd,H⟩ := ShortTheory.quantitative 1 le_rfl π (1/2) 2 (by norm_num)
  obtain ⟨b,hb⟩ := YardOK.long.small.bound 2
  obtain ⟨K,hK⟩ := DoubleTheory.bounds 2
  have h₀ : Ev (K * (√M*d^(-b)) < δ) := by price [hd]
  have h₁ : Ev (C * (K * (√M*d^(-b))) ≤ M ^ (0.4:ℝ)) := by price []
  filter_upwards [hb,YardOK.setup,YardRepeat.long.good,h₀,h₁] with i hb hs hg h₀ h₁
  refine ((H _ hg hg.regular _ ?_ h₀
    (hK.small le_rfl hs.long.evenDisk (fun x _ => hb x))).flow_err .pos).mono h₁
  exact mul_pos hK.pos (mul_pos (Real.sqrt_pos.mpr M_pos) (Real.rpow_pos_of_pos d_pos _))

omit [Request] [Design] [Scene] [Yard] in
lemma absorb {p q r s v : V 3} {l d b a : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hs : ‖s-q-(r-p)‖ ≤ l*‖q-p‖)
    (hd : ‖s-p‖ ≤ d) (hb : ‖q-r‖ ≤ b) (ha : ‖s-(p-(2:ℝ) • v)‖ ≤ a) :
    ‖q-(p-v)‖ ≤ l*(d+b)+b+a := by
  have two (x : V 3) : 2 * ‖x‖ = ‖x + x‖ := by
    rw [← two_smul ℝ, norm_smul]
    norm_num
  have h : ‖q-p‖ ≤ d+b := by
    have i := norm_sub_le_of_le (norm_add_le_of_le hd hb) hs
    rw [show s-p+(q-r)-(s-q-(r-p)) = (q-p)+(q-p) by abel, ← two] at i
    rarith [i,hl' * norm_nonneg (q-p)]
  refine le_trans (b := 2*‖q-(p-v)‖) (by rarith [norm_nonneg (q-(p-v))]) ?_
  rw [two, show q-(p-v)+(q-(p-v)) = -(s-q-(r-p))+(q-r)+(s-(p-(2:ℝ) • v))
    by rw [two_smul]; abel]
  refine norm_add_le_of_le (norm_add_le_of_le ?_ hb) ha
  rw [norm_neg]
  exact hs.trans (mul_le_mul_of_nonneg_left h hl)

omit [Yard] in
lemma triple [UIdx] (z : ℤ → V 3) (u : V 3) (a b : ℝ) (hb : 0 ≤ b)
    (hr : 20 * π ≤ reach)
    (step : ∀ j : ℤ, Inside j → Inside (j+2) → ‖z j - z (j+1)‖ ≤ b)
    (hop : ∀ j : ℤ, j % 2 = 0 → Inside j → Inside (j+1) → Inside (j+2) →
      ‖z j - u‖ ≤ a)
    (j : ℤ) (hj : Inside j) (hk : Inside (j+1)) :
    ‖z j - u‖ ≤ b + (b + a) := by
  have block (i : ℤ) (h : Inside i) (h₃ : Inside (i+3)) :
      ‖z i - u‖ ≤ b + (b + a) ∧ ‖z (i+2) - u‖ ≤ b + (b + a) := by
    have mid (k : ℤ) (h₀ : 0 ≤ k) (h₁ : k ≤ 3) : Inside (i+k) := by
      have hm : Monotone time := fun _ _ q =>
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr q) Real.pi_pos.le
      exact abs_le.mpr ⟨(abs_le.mp h).1.trans (hm (by omega)),
        (hm (by omega)).trans (abs_le.mp h₃).2⟩
    have h₁ := mid 1 (by decide) (by decide)
    have h₂ := mid 2 (by decide) (by decide)
    have s₀ := step i h h₂
    have s₁ : ‖z (i+1) - z (i+2)‖ ≤ b := by
      rw [show i+2 = i+1+1 by omega]
      exact step (i+1) h₁ (by rw [add_assoc]; exact h₃)
    have hm : ‖z (i+1) - u‖ ≤ b + a := by
      by_cases e : i % 2 = 0
      · rw [norm_sub_rev] at s₀
        exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add s₀ (hop i e h h₁ h₂))
      exact (hop (i+1) (by omega) h₁ (by rw [add_assoc]; exact h₂)
        (by rw [add_assoc]; exact h₃)).trans (le_add_of_nonneg_left hb)
    rw [norm_sub_rev] at s₁
    exact ⟨(norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add s₀ hm),
      (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add s₁ hm)⟩
  rcases le_total (time j) 0 with h|h
  · refine (block j hj (abs_le.mpr ?_)).1
    rw [time_add, show time 3 = 3*π by norm_num [time]]
    constructor <;> rarith [(abs_le.mp hj).1,h,hr,Real.pi_pos]
  rw [← sub_add_cancel j 2]
  refine (block (j-2) (abs_le.mpr ?_) (by rw [show j-2+3 = j+1 by omega]; exact hk)).2
  rw [sub_eq_add_neg,time_add, show time (-2) = -2*π by norm_num [time]]
  constructor <;> rarith [(abs_le.mp hj).2,h,hr,Real.pi_pos]

variable [Sparse] [YardOK] [YardPrism]
variable [Puffer] [PufferOK] [YardGate] [Book] [GaugeUp] [Rudder]
variable [SecMetric] [OptNorm] [LoopTheory] [RayStep]
variable [Pace] [Beat] [YardRepeat] [Delay.API] [FlowTheory] [TaylorTheory]
variable [ShortTheory] [DoubleTheory]

lemma one_step : Ev (∀ j : ℤ, Inside j → Inside (j+1) →
    ∀ p, rad p = 1 →
      ‖mark sky j (j+1) p - (p - (π * sigma) • Rudder.now.vec p)‖ ≤ M ^ (1.05 : ℝ)) := by
  have ha : Ev (M ^ (0.4:ℝ) ≤ 1/4) := by price []
  have hb : Ev (m ^ (0.7:ℝ) + (m ^ (0.7:ℝ) +
      (M ^ (0.4:ℝ)*(M^(0.85:ℝ)+m^(0.7:ℝ))+m^(0.7:ℝ)+M^(1.07:ℝ))) ≤ M ^ (1.05:ℝ)) :=
    by price []
  filter_upwards [YardRepeat.step,YardRepeat.returns,drift_bound,flight,error_lip,big,ha,hb]
    with i hs hret hd hf hl hr ha hb j hj hk p hp
  refine (triple (fun i => mark sky i (i+1) p) _ _ _
    (Real.rpow_nonneg m_pos.le _) hr.1 ?_ ?_ j hj hk).trans hb
  · intro i h h'
    rw [add_assoc]
    exact hs i h h' p hp
  intro i e h h' h''
  have err := split_error ha hl i hp
  dsimp only at err
  rw [hret.cocycle h h' h'' p (nz_of_rad hp)] at err
  refine absorb (Real.rpow_nonneg M_pos.le _) (ha.trans (by norm_num)) err ?_
    (hs i h h'' p hp) ?_
  · rw [mark,time_two]
    exact (norm_snd_le _).trans (hd _ h (by rwa [← time_two]) _ hp)
  · rw [← mul_smul,← mul_assoc]
    exact hf.aim i e h h'' p hp

lemma makeOptics [MarkTheory] : YardOptics := by
  have same : Ev (Same dome sky Yard.span) := by
    filter_upwards [YardRepeat.circ.good,YardRepeat.long.good,YardOK.setup]
      with i hg hh hs
    exact same_doubled hg hh hs.agrees
  refine ⟨MarkTheory.optics YardRepeat.long YardRepeat.returns (big.mono fun h => h.2)
      ⟨_,flight.mono fun h => h.weight⟩ one_step,
    MarkTheory.optics YardRepeat.circ YardRepeat.returns_circ (.of_forall le_rfl)
      ⟨c 149,?_⟩ ?_⟩
  · filter_upwards [flight,same,big] with i hf hs hr
    obtain ⟨w,hw⟩ := hf.weight
    refine ⟨w,hw.lower,hw.upper,hw.degree,hw.lip,?_⟩
    intro j hj hk he x hx
    rw [hs.flow_eq .pos hj hk hx]
    exact hw.step j (hj.trans hr.2) (hk.trans hr.2) he x hx
  · filter_upwards [one_step,same,big] with i h hs hr j hj hk p hp
    rw [hs.mark_eq hj hk (nz_of_rad hp)]
    exact h j (hj.trans hr.2) (hk.trans hr.2) p hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Seam.makeOptics

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam
