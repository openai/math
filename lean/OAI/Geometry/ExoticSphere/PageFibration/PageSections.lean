import OAI.Geometry.ExoticSphere.PageFibration.OrbitCharts

/-!
A marked section of the angular flow gives coordinates on the open page and its suspension.
-/

/-! ## Reading on the actual open page -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open PuncturedDisk
variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {k : Bool}

structure PageSection (Z : SeamCoordinates W) where
  f : ℝ × ℂ → W.X
  pos : ∀ {p}, p ∈ Pages.PlanarCurves.puncturedPlane 3 → Manifold.Orientation.PreservesOrientationAt flowRev W.orientation f (0, p)
  germ : ∀ {p}, p ∈ Pages.PlanarCurves.puncturedPlane 3 → ∀ᶠ q in 𝓝 ((0 : ℝ), p), Z.angle (f q) = spin q.1
  mem : ∀ {p}, p ∈ Pages.PlanarCurves.puncturedPlane 3 → f (0, p) ∈ Z.domain
  inj : InjOn (fun p => f (0, p)) (Pages.PlanarCurves.puncturedPlane 3)
  reach : ∀ w ∈ Z.domain, Z.angle w = 1 → ∃ p ∈ Pages.PlanarCurves.puncturedPlane 3, f (0, p) = w

structure SectionCharts (Z : SeamCoordinates W) (k : Bool) where
  mark : PageSection Z
  M : PageCharts
  pageFlow : (b : Bool) → PageFlow Z (part k b)
  matchAt : ∀ b {z}, z ∈ twicePuncturedDisk → (pageFlow b).flow (z, 0) = mark.f (0, M.map b z)

lemma spin_inj_near {s t : ℝ} (h : |s-t| < 1) (e : spin s = spin t) : s = t := by
  obtain ⟨m, hst⟩ := spin_eq.mp e
  rw [hst, add_sub_cancel_left] at h
  have : |m| < 1 := by exact_mod_cast h
  have : m = 0 := by rw [abs_lt] at this; omega
  simpa [this] using hst

lemma pageSection_swap : Manifold.Orientation.PreservesOrientation flowRev flow Prod.swap :=
  Manifold.Orientation.positive_swap Manifold.Orientation.realOrientation
    Manifold.Orientation.complexOrientation

namespace PageSection
variable (D : PageSection Z)

lemma x {p} (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) : Z.angle (D.f (0, p)) = 1 :=
  (D.germ hp).self_of_nhds.trans PageFibration.spin_zero

open Classical in
def read (w : W.X) : ℂ :=
  if hw : w ∈ Z.domain ∧ Z.angle w = 1 then (D.reach w hw.1 hw.2).choose else 0

lemma spec {w} (hw : w ∈ Z.domain) (e : Z.angle w = 1) :
    D.read w ∈ Pages.PlanarCurves.puncturedPlane 3 ∧ D.f (0, D.read w) = w := by
  rw [read, dite_eq_left ⟨hw, e⟩]
  exact (D.reach w hw e).choose_spec

lemma read_f {p} (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) : D.read (D.f (0, p)) = p :=
  let a := D.spec (D.mem hp) (D.x hp)
  D.inj a.1 hp a.2

section
variable {r : PuncturedDisk} (L : PageFlow Z r) {z : ℂ}

def chart (z : ℂ) := D.read (L.flow (z, 0))

lemma at_chart (hz : z ∈ twicePuncturedDisk) :
    D.chart L z ∈ Pages.PlanarCurves.puncturedPlane 3 ∧ D.f (0, D.chart L z) = L.flow (z, 0) :=
  D.spec (L.mem hz _) ((L.angle_eq hz _).trans PageFibration.spin_zero)

lemma chart_inj : InjOn (D.chart L) twicePuncturedDisk :=
  fun _ hz _ hw e => L.inj 0 hz hw (by
    dsimp only
    rw [← (D.at_chart L hz).2, ← (D.at_chart L hw).2, e])

lemma chart_pos (hz : z ∈ twicePuncturedDisk) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      Manifold.Orientation.complexOrientation (D.chart L) z := by
  set p := D.chart L z
  obtain ⟨hp, e⟩ : p ∈ Pages.PlanarCurves.puncturedPlane 3 ∧ D.f (0, p) = L.flow (z, 0) :=
    D.at_chart L hz
  let h : Skein.FramedFamily.LocalDiffeoAt (R.prod ComplexPlane) W.toOpenManifold D.f (0, p) :=
    (D.pos hp).regular
  let F : ℝ × ℂ → ℝ × ℂ := h.inv ∘ L.flow ∘ Prod.swap
  have i :
      Manifold.Orientation.PreservesOrientationAt W.orientation flowRev h.inv (L.flow (z, 0)) := by
    rw [← e]
    exact (D.pos hp).of_comp_right (((Manifold.Orientation.PreservesOrientation.identity
            flowRev).pointwise _).germ h.left.symm)
  have g := (pageSection_swap.pointwise (0, z)).comp (L.pos hz 0)
  have pos : Manifold.Orientation.PreservesOrientationAt flowRev flowRev F (0, z) := g.comp i
  have atZ : F (0, z) = (0, p) := (congrArg h.inv e).symm.trans h.left.eq_of_nhds
  have near : ∀ᶠ q in 𝓝 ((0 : ℝ), z), D.f (F q) = L.flow q.swap :=
    (smoothAt_of_preservesOrientation g).continuous.eventually (show D.f ∘ h.inv =ᶠ[𝓝 (L.flow (z, 0))] id by rw [← e]; exact h.right)
  have ct : Tendsto F (𝓝 ((0 : ℝ), z)) (𝓝 (0, p)) :=
    atZ ▸ (smoothAt_of_preservesOrientation pos).continuous
  have small : ∀ᶠ q in 𝓝 ((0:ℝ),z), |(F q).1 - q.1| < 1 :=
    (ct.fst_nhds.sub continuous_fst.continuousAt).abs.eventually (eventually_lt_nhds (by norm_num))

  have time : ∀ᶠ q in 𝓝 ((0 : ℝ), z), (F q).1 = q.1 := by
    filter_upwards [near, ct.eventually (D.germ hp), small,
      continuous_snd.continuousAt.eventually (twicePuncturedDisk_open.mem_nhds hz)]
      with q f u s hq
    exact spin_inj_near s (u.symm.trans ((congrArg _ f).trans (L.angle_eq hq q.1)))
  have v :=
    (Manifold.Orientation.positiveAt_over_iff (u := Manifold.Orientation.realOrientation)
        (v := Manifold.Orientation.complexOrientation) (v' :=
          Manifold.Orientation.complexOrientation)
    (smoothAt_of_preservesOrientation pos).snd).mp (pos.germ (time.mono fun _ t => Prod.ext t rfl))
  apply v.germ
  have m : ∀ᶠ q in 𝓝 ((0 : ℝ), z), (F q).2 ∈ Pages.PlanarCurves.puncturedPlane 3 :=
    ct.snd_nhds.eventually ((open_puncturedPlane 3).mem_nhds hp)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (near.and (m.and time))] with w ⟨f, m', t⟩
  have g : D.f (0, (F (0, w)).2) = L.flow (w, 0) :=
    (congrArg D.f (show F (0, w) = (0, (F (0, w)).2) from Prod.ext t rfl)).symm.trans f
  exact (D.read_f m').symm.trans (congrArg D.read g)

end

variable (L : (b : Bool) → PageFlow Z (part k b)) {s : ℝ}

lemma chart_tip (b : Bool) (y : Circle) (hs : s ∈ seamInterval) :
    D.chart (L b) (annulusCoords b (y, s)) = D.read (Z.seamChart ((1, y), s)) := by
  unfold chart
  have e := (L b).seamChart y hs 0
  rw [part_side, PageFibration.spin_zero, mul_zero, PageFibration.spin_zero, one_mul] at e
  rw [e]

lemma height (b : Bool) {z} (hz : z ∈ twicePuncturedDisk) :
    Z.height (D.f (0, D.chart (L b) z)) = heightOfRadius b ‖z‖ := by
  rw [(D.at_chart (L b) hz).2, (L b).height_eq hz, part_side]

def pageCharts : PageCharts where
  map b := D.chart (L b)
  oriented b _ hz := D.chart_pos (L b) hz
  sub b _ hz := (D.at_chart (L b) hz).1
  inj b := D.chart_inj (L b)
  overlap {z w} hz hw := by
    constructor
    · intro e
      have h : heightOfRadius false ‖z‖ = heightOfRadius true ‖w‖ := by
        rw [← D.height L false hz, ← D.height L true hw, e]
      have hs : heightOfRadius false ‖z‖ ∈ seamInterval :=
        ⟨h.trans_gt (neg_lt_neg_iff.mp (rightProduct.h_edge hw)), leftProduct.h_edge hz⟩
      obtain ⟨y, f⟩ := tip_reach false hs rfl
      have g := D.chart_tip L false y hs
      rw [f, e, ← D.chart_tip L true y hs] at g
      rw [D.chart_inj _ hw (tip_mem _ _ hs) g]
      exact (congrArg (· * _) f.symm).trans (tips_mul y hs)
    · intro e
      obtain ⟨s, hs, y, rfl, rfl⟩ := tips_of_mul hz hw e
      rw [chart_tip _ _ _ _ hs, chart_tip _ _ _ _ hs]

  cover {p} hp := by
    obtain ⟨b, h⟩ : ∃ b, (part k b).orientHeight (Z.height (D.f (0, p))) ≤ 0 := by
      rcases le_total (Z.height (D.f (0,p))) 0 with l|l
      · exact ⟨false, l⟩
      · exact ⟨true, by rw [orientHeight, part_side]; exact neg_nonpos.mpr l⟩
    obtain ⟨z, hz, e⟩ := (L b).reach _ (D.mem hp) h (D.x hp)
    exact ⟨b, z, hz, (congrArg _ e).trans (D.read_f hp)⟩

def sectionCharts : SectionCharts Z k where
  mark := D
  pageFlow := L
  M := D.pageCharts L
  matchAt b _ hz := (D.at_chart (L b) hz).2.symm

end PageSection

def PairedCharts.sectionCharts (A : PairedCharts k Z) (D : PageSection Z) : SectionCharts Z k :=
  D.sectionCharts A.pageFlow

structure Cutoff where
  c : ℝ
  bounds : c ∈ Icc (1 : ℝ) 2
  q : ℝ → ℝ
  smooth : ContDiff ℝ ∞ q
  mem : ∀ s, q s ∈ Icc (0 : ℝ) 1
  left : ∀ s, s ≤ -1 → q s = 0
  right : ∀ s, 1 ≤ s → q s = 1

namespace Cutoff
variable (a : Cutoff)

def rate (s : ℝ) := 1 + (a.c - 1) * a.q s

def rotationRate (k : Bool) (s : ℝ) := twist k * a.c * a.q s

lemma rate_bounds (s) : a.rate s ∈ Icc (1 : ℝ) 2 := by
  have ⟨c, d⟩ := a.bounds
  have ⟨e, f⟩ := a.mem s
  unfold rate; constructor <;> nlinarith

lemma rate_pos (s) : 0 < a.rate s := zero_lt_one.trans_le (a.rate_bounds s).1

lemma rate_smooth : ContDiff ℝ ∞ a.rate :=
  contDiff_const.add (contDiff_const.mul a.smooth)

lemma rotationRate_smooth : ContDiff ℝ ∞ (a.rotationRate k) :=
  contDiff_const.mul a.smooth

def angularFlow (k : Bool) (p : (ℝ × Circle) × ℝ) : Circle × Circle :=
  (spin (a.rate p.2 * p.1.1), spin (a.rotationRate k p.2 * p.1.1) * p.1.2)

private lemma smoothAt_angularFlow (p) :
    SmoothAt ((R.prod smoothCircle).prod R) (smoothCircle.prod smoothCircle) (a.angularFlow k) p :=
  let u : SmoothAt R R a.rate p.2 := smoothAt_of_global a.rate_smooth.contMDiff _
  let v : SmoothAt R R (a.rotationRate k) p.2 :=
    smoothAt_of_global a.rotationRate_smooth.contMDiff _
  have t : SmoothAt ((R.prod smoothCircle).prod R) R Prod.snd p := smoothAt_snd
  ((t.postSmoothAt u).mul smoothAt_fst.fst).wrap.pair
    (((t.postSmoothAt v).mul smoothAt_fst.fst).wrap.mulCirc smoothAt_fst.snd)

abbrev fromSlab :=
  Manifold.Orientation.rightFirst (Manifold.Orientation.leftFirst
      Manifold.Orientation.realOrientation Manifold.Orientation.circleOrientation)
    Manifold.Orientation.realOrientation

lemma positive_angularFlow :
    Manifold.Orientation.PreservesOrientation fromSlab cylinderOrientation
      (fun p : (ℝ × Circle) × ℝ => (a.angularFlow k p, p.2)) := by
  apply Manifold.Orientation.positive_of
  rintro ⟨⟨t, y⟩, s⟩
  refine Manifold.Orientation.positiveAt_skew_left (a.smoothAt_angularFlow _) ?_
    ((Manifold.Orientation.PreservesOrientation.identity _).pointwise s)
  have g := ((smoothAt_id.pair (smoothAt_const (B := R) s)).postSmoothAt
    (a.smoothAt_angularFlow (k := k) ((t, y), s))).snd
  have r :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.circleOrientation (fun t : ℝ => spin (a.rate s * t)) :=
    (Manifold.Orientation.positive_real (f := fun t => a.rate s * t) (by fun_prop)
      (by simpa using a.rate_pos s)).comp spin_positive
  exact (Manifold.Orientation.positiveAt_skew_right g (r.pointwise t)
      ((Manifold.Orientation.positive_rotation (spin (a.rotationRate k s * t))).pointwise y)).neg

end Cutoff

namespace SectionCharts
variable (S : SectionCharts Z k) (a : Cutoff) {p z : ℂ} {s t : ℝ}

open Classical in

def gluedFlow (q : ℂ × ℝ) : W.X :=
  let s := S.M.height q.1
  if s ∈ Icc (-4 : ℝ) 4 then
    let y := invFun (fun y => S.M.centralAnnulus (y, s)) q.1
    Z.seamChart (a.angularFlow k ((q.2, y), s), s)
  else if s < -4 then
    (S.pageFlow false).flow (invFunOn (S.M.map false) twicePuncturedDisk q.1, q.2)
  else (S.pageFlow true).flow (invFunOn (S.M.map true) twicePuncturedDisk q.1, a.c*q.2)

lemma gluedFlow_seamChart (y) (hs : s ∈ Icc (-4 : ℝ) 4) (t) :
    S.gluedFlow a (S.M.centralAnnulus (y, s), t) = Z.seamChart (a.angularFlow k ((t, y), s),
        s) := by
  unfold gluedFlow
  have left :=
    Function.leftInverse_invFun (f := fun y => S.M.centralAnnulus (y, s))
      (fun _ _ => S.M.centralAnnulus_one hs)
  rw [S.M.centralAnnulus_height _ hs]
  dsimp only
  rw [ite_eq_left hs, left]

lemma gluedFlow_P (hz : z ∈ twicePuncturedDisk) (l : a.q (heightOfRadius false ‖z‖) = 0) (t) :
    S.gluedFlow a (S.M.map false z, t) = (S.pageFlow false).flow (z, t) := by
  by_cases m : heightOfRadius false ‖z‖ ∈ Icc (-4 : ℝ) 4
  · obtain ⟨y, e⟩ := tip_reach false (seamInterval_of m) rfl
    have f := (S.pageFlow false).seamChart y (seamInterval_of m) t
    rw [part_side, e] at f

    have g := S.M.map_annulusCoords false y m
    rw [e] at g
    rw [g, S.gluedFlow_seamChart a y m, f]
    simp [Cutoff.angularFlow, Cutoff.rate, Cutoff.rotationRate, l, part, PuncturedDisk.speed]
  have p : heightOfRadius false ‖z‖ < -4 := by
    by_contra! h
    have u := a.right _ (show 1 ≤ heightOfRadius false ‖z‖ by
      by_contra! n; exact m ⟨h,by linarith⟩)
    exact zero_ne_one (l.symm.trans u)
  unfold gluedFlow
  rw [S.M.height_map _ hz]
  dsimp only
  rw [ite_eq_right m, ite_eq_left p, (S.M.inj false).leftInvOn_invFunOn hz]

lemma gluedFlow_Q (hz : z ∈ twicePuncturedDisk) (l : a.q (heightOfRadius true ‖z‖) = 1) (t) :
    S.gluedFlow a (S.M.map true z, t) = (S.pageFlow true).flow (z, a.c*t) := by
  by_cases m : heightOfRadius true ‖z‖ ∈ Icc (-4 : ℝ) 4
  · obtain ⟨y, e⟩ := tip_reach true (seamInterval_of m) rfl
    have f := (S.pageFlow true).seamChart y (seamInterval_of m) (a.c*t)
    rw [part_side, e] at f
    have g := S.M.map_annulusCoords true y m
    rw [e] at g
    rw [g, S.gluedFlow_seamChart a y m, f]
    simp [Cutoff.angularFlow, Cutoff.rate, Cutoff.rotationRate, l, part, speed_Q, mul_assoc]
  have p : ¬ heightOfRadius true ‖z‖ < -4 := by
    intro h
    exact zero_ne_one ((a.left _ (show heightOfRadius true ‖z‖ ≤ -1 by linarith)).symm.trans l)
  unfold gluedFlow
  rw [S.M.height_map _ hz]
  dsimp only
  rw [ite_eq_right m, ite_eq_right p, (S.M.inj true).leftInvOn_invFunOn hz]

private lemma info (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) (t) :
    S.gluedFlow a (p, t) ∈ Z.domain ∧
    Z.height (S.gluedFlow a (p, t)) = S.M.height p ∧
    Z.angle (S.gluedFlow a (p, t)) = spin (a.rate (S.M.height p) * t) ∧
    S.gluedFlow a (p, 0) = S.mark.f (0, p) := by
  by_cases l : S.M.height p < -1
  · obtain ⟨z, hz, rfl⟩ := S.M.reach_p hp (by linarith)
    rw [S.M.height_map _ hz] at l ⊢
    have e := a.left _ l.le
    rw [S.gluedFlow_P a hz e, S.gluedFlow_P a hz e, (S.pageFlow false).height_eq hz,
      part_side, (S.pageFlow false).angle_eq hz, Cutoff.rate, e, mul_zero, add_zero, one_mul]
    exact ⟨(S.pageFlow false).mem hz _, rfl, rfl, S.matchAt false hz⟩
  by_cases l' : 1 < S.M.height p
  · obtain ⟨z, hz, rfl⟩ := S.M.reach_q hp (by linarith)
    rw [S.M.height_map _ hz] at l' ⊢
    have e := a.right _ l'.le
    rw [S.gluedFlow_Q a hz e, S.gluedFlow_Q a hz e, mul_zero, (S.pageFlow true).height_eq hz,
      part_side, (S.pageFlow true).angle_eq hz, Cutoff.rate, e, mul_one, add_sub_cancel]
    exact ⟨(S.pageFlow true).mem hz _, rfl, rfl, S.matchAt true hz⟩
  obtain ⟨s, hs, y, rfl⟩ : ∃ s ∈ Icc (-4 : ℝ) 4, ∃ y, S.M.centralAnnulus (y, s) = p :=
    let m : S.M.height p ∈ Icc (-4 : ℝ) 4 := ⟨by linarith, by linarith⟩
    ⟨_, m, S.M.centralAnnulus_reach hp m⟩

  have m := seamInterval_of hs
  rw [S.M.centralAnnulus_height _ hs, S.gluedFlow_seamChart a _ hs, S.gluedFlow_seamChart a _ hs]
  refine ⟨Z.seamChart_mem _ m, Z.seamChart_h _ m, Z.seamChart_x _ m, ?_⟩
  refine Eq.trans ?_ (S.matchAt false (annulusCoords_twicePuncturedDisk false y hs))
  have g := (S.pageFlow false).seamChart y m 0
  rw [part_side] at g
  rw [g]
  simp [Cutoff.angularFlow]

lemma gluedFlow_h (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) (t) :
    Z.height (S.gluedFlow a (p, t)) = S.M.height p :=
  (S.info a hp t).2.1

lemma gluedFlow_x (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) (t) :
    Z.angle (S.gluedFlow a (p, t)) = spin (a.rate (S.M.height p) * t) :=
  (S.info a hp t).2.2.1

lemma gluedFlow_zero (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) :
    S.gluedFlow a (p, 0) = S.mark.f (0, p) :=
  (S.info a hp 0).2.2.2

lemma gluedFlow_inj {q : ℂ} (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3)
    (hq : q ∈ Pages.PlanarCurves.puncturedPlane 3)
    (l : a.rate (S.M.height p) * |s-t| < 1)
    (e : S.gluedFlow a (p, s) = S.gluedFlow a (q, t)) : p = q ∧ s = t := by
  have h : S.M.height q = S.M.height p := by
    rw [← S.gluedFlow_h a hp s, e, S.gluedFlow_h a hq]
  have f := congrArg Z.angle e
  rw [S.gluedFlow_x a hp, S.gluedFlow_x a hq, h] at f

  have := mul_left_cancel₀ (a.rate_pos _).ne' (spin_inj_near
    (by rw [← mul_sub, abs_mul, abs_of_pos (a.rate_pos _)]; exact l) f)
  subst t
  refine ⟨?_, rfl⟩
  by_cases m : S.M.height p < -1
  · obtain ⟨z, hz, rfl⟩ := S.M.reach_p hp (by linarith)
    obtain ⟨w, hw, rfl⟩ := S.M.reach_p hq (by linarith)
    rw [S.M.height_map _ hz] at h m
    rw [S.M.height_map _ hw] at h
    rw [S.gluedFlow_P a hz (a.left _ m.le), S.gluedFlow_P a hw (h ▸ a.left _ m.le)] at e
    rw [(S.pageFlow false).inj _ hz hw e]
  by_cases m' : 1 < S.M.height p
  · obtain ⟨z, hz, rfl⟩ := S.M.reach_q hp (by linarith)
    obtain ⟨w, hw, rfl⟩ := S.M.reach_q hq (by linarith)
    rw [S.M.height_map _ hz] at h m'
    rw [S.M.height_map _ hw] at h
    rw [S.gluedFlow_Q a hz (a.right _ m'.le), S.gluedFlow_Q a hw (h ▸ a.right _ m'.le)] at e
    rw [(S.pageFlow true).inj _ hz hw e]
  have n : S.M.height p ∈ Icc (-4 : ℝ) 4 := ⟨by linarith, by linarith⟩
  obtain ⟨y, u⟩ := S.M.centralAnnulus_reach hp n
  obtain ⟨w, v⟩ := S.M.centralAnnulus_reach hq (h ▸ n)
  rw [h] at v
  rw [← u, ← v, S.gluedFlow_seamChart a _ n, S.gluedFlow_seamChart a _ n] at e

  have yw := congrArg Prod.snd (Z.seamChart_inj (seamInterval_of n) e)
  have : y = w := mul_left_cancel yw
  subst w
  exact u.symm.trans v

private def onTorusCylinder (q : (ℝ × Circle) × ℝ) : ℂ × ℝ :=
  (S.M.centralAnnulus (q.1.2, q.2), q.1.1)

private lemma onTorusCylinder_pos (t y) (hs : s ∈ Icc (-4 : ℝ) 4) :
    Manifold.Orientation.PreservesOrientationAt Cutoff.fromSlab flow S.onTorusCylinder
      ((t, y), s) := by
  have g :=
    ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.realOrientation).pointwise t).prod (S.M.centralAnnulus_oriented y hs)
  have f :=
    ((Manifold.Orientation.positive_assoc Manifold.Orientation.realOrientation
          Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation).pointwise
        ((t, y), s)).neg
  change Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst
      (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
        Manifold.Orientation.circleOrientation).neg Manifold.Orientation.realOrientation) _ _ _
  change Manifold.Orientation.PreservesOrientationAt _
    (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
      (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
        Manifold.Orientation.realOrientation)).neg _ _ at f
  rw [Manifold.Orientation.rightFirst_neg_left]
  change Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst
      Manifold.Orientation.realOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation).neg) _ _ _ at g
  rw [Manifold.Orientation.rightFirst_neg_right] at g
  exact (f.comp g).comp (pageSection_swap.pointwise _)

lemma gluedFlow_pos (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) (t : ℝ) :
    Manifold.Orientation.PreservesOrientationAt flow W.orientation (S.gluedFlow a) (p, t) := by
  by_cases l : S.M.height p < -1
  · obtain ⟨z, hz, rfl⟩ := S.M.reach_p hp (by linarith)
    refine ((S.M.oriented false hz).prod ((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.realOrientation).pointwise t)).of_comp_right
      (((S.pageFlow false).pos hz t).germ ?_)
    rw [S.M.height_map _ hz] at l
    have h : ∀ᶠ q : ℂ × ℝ in 𝓝 (z, t), q.1 ∈ twicePuncturedDisk ∧ heightOfRadius false ‖q.1‖ < -1 :=
      (continuous_fst.continuousAt (x := (z, t))).eventually
        ((eventually_mem_set.mpr (twicePuncturedDisk_open.mem_nhds hz)).and
          (((heightOfRadius_continuous false).comp continuous_norm).continuousAt.eventually
            (eventually_lt_nhds l)))
    exact h.mono fun _ ⟨u, v⟩ => (S.gluedFlow_P a u (a.left _ v.le) _).symm

  by_cases u : 1 < S.M.height p
  · obtain ⟨z, hz, rfl⟩ := S.M.reach_q hp (by linarith)
    have c :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation (fun t : ℝ => a.c*t) :=
      Manifold.Orientation.positive_real (by fun_prop) (by simpa using zero_lt_one.trans_le a.bounds.1)
    refine ((S.M.oriented true hz).prod ((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.realOrientation).pointwise t)).of_comp_right
      (((((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.complexOrientation).prod c).pointwise (z, t)).comp
        ((S.pageFlow true).pos hz (a.c*t))).germ ?_)
    rw [S.M.height_map _ hz] at u
    have h : ∀ᶠ q : ℂ × ℝ in 𝓝 (z, t), q.1 ∈ twicePuncturedDisk ∧ 1 < heightOfRadius true ‖q.1‖ :=
      (continuous_fst.continuousAt (x := (z, t))).eventually
        ((eventually_mem_set.mpr (twicePuncturedDisk_open.mem_nhds hz)).and
          (((heightOfRadius_continuous true).comp continuous_norm).continuousAt.eventually
            (eventually_gt_nhds u)))
    exact h.mono fun _ ⟨u, v⟩ => (S.gluedFlow_Q a u (a.right _ v.le) _).symm
  have m : S.M.height p ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith, by linarith⟩
  have n := Ioo_subset_Icc_self m
  obtain ⟨y, f⟩ := S.M.centralAnnulus_reach hp n
  rw [← f]

  refine (S.onTorusCylinder_pos t y n).of_comp_right
    ((((a.positive_angularFlow (k := k)).pointwise ((t, y), S.M.height p)).comp
      (Z.seamChart_pos _ (seamInterval_of n))).germ ?_)
  have h : ∀ᶠ q : (ℝ × Circle) × ℝ in 𝓝 ((t, y), S.M.height p),
      q.2 ∈ Ioo (-4 : ℝ) 4 :=
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds m)
  exact h.mono fun _ u => (S.gluedFlow_seamChart a _ (Ioo_subset_Icc_self u) _).symm

def standard : Cutoff where
  c := 1
  bounds := by norm_num
  q := ramp
  smooth := ramp_smooth
  mem := ramp_mem
  left _ h := ramp_zero (by linarith)
  right _ h := ramp_one (by linarith)

lemma rate_standard (s) : standard.rate s = 1 := by simp [Cutoff.rate, standard]

def pageSuspension : PageSuspension k W where
  M := S.M
  f := S.gluedFlow standard
  pos hp := S.gluedFlow_pos standard hp
  inj hp hq _ _ l := S.gluedFlow_inj standard hp hq (by rwa [rate_standard, one_mul])
  shift_seamChart y s h t := by
    have m := Icc_subset_Icc (show (-4 : ℝ) ≤ -3 by norm_num)
      (show (3 : ℝ) ≤ 4 by norm_num) h
    rw [S.gluedFlow_seamChart standard _ m, S.gluedFlow_seamChart standard _ m]
    unfold Cutoff.angularFlow
    rw [rate_standard, one_mul, PageFibration.spin_add, spin_one, mul_one]
    simp [Cutoff.rotationRate, standard, mul_add, PageFibration.spin_add, mul_assoc]

  shift_P {z} hz h t := by
    have l := (S.M.radiusAtHeight_test_p hz _).mp h
    rw [S.M.height_map _ hz] at l
    rw [S.gluedFlow_P standard hz (standard.left _ l), S.gluedFlow_P standard hz
        (standard.left _ l)]
    exact (S.pageFlow false).shift hz t
  shift_Q {z} hz h t := by
    have l := (S.M.radiusAtHeight_test_q hz (by norm_num)).mp h
    rw [S.M.height_map _ hz] at l
    have hw : (if k then z else -z) ∈ twicePuncturedDisk := by
      split
      · exact hz
      · exact ⟨by simpa using hz.1,
          fun e => hz.2.2 (neg_injective e),
          fun e => hz.2.1 (neg_eq_iff_eq_neg.mp e)⟩
    rw [S.gluedFlow_Q standard hz (standard.right _ l), S.gluedFlow_Q standard hw
      (standard.right _ (by split; exact l; simpa using l)),
      show standard.c = 1 from rfl, one_mul, one_mul, (S.pageFlow true).shift hz]
    cases k <;> rfl

lemma pageSuspension_center (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) :
    S.pageSuspension.f (p, 0) = S.mark.f (0, p) :=
  S.gluedFlow_zero _ hp

end SectionCharts
end PageFibration

end

end OAI.Geometry.ExoticSphere
