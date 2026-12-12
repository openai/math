import OAI.Geometry.Manifold.CylinderOrientations
import OAI.Geometry.Skein.WeightedTangle.Plots
import OAI.Geometry.Skein.WeightedTangle.PortGerms

/-!
Orientation and regularity of transitions between arc charts persist under translation along the
axis.
-/

/-! Through charts and extending prescribed germs in a straight strip. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace PlotAt

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n} {P : Topology.Prism}
  {f : P → A.X → B.X} {p : P} {x : A.X}

lemma inj_near (h : PlotAt A B f p x) (r : LocalDiffeoAt A B (f p) x) :
    ∃ s ∈ 𝓝 x, ∀ᶠ q in 𝓝 p, InjOn (f q) s := by
  have t : ∀ᶠ z : P × A.X × A.X in 𝓝 (p, x, x),
      f z.1 z.2.1 = f z.1 z.2.2 → z.2.1 = z.2.2 :=
    h.eventually_inj r continuous_fst.continuousAt
      continuous_snd.fst.continuousAt continuous_snd.snd.continuousAt
  rw [nhds_prod_eq] at t
  obtain ⟨u, hu, v, hv, e⟩ := mem_prod_iff.mp t
  rw [nhds_prod_eq] at hv
  obtain ⟨s, hs, t, ht, k⟩ := mem_prod_iff.mp hv
  refine ⟨_, inter_mem hs ht, ?_⟩
  filter_upwards [hu] with q hq a ha b hb
  exact e (show (q, a, b) ∈ u ×ˢ v from ⟨hq, k ⟨ha.1, hb.2⟩⟩)

lemma inverse (h : PlotAt A B f p x) (r : LocalDiffeoAt A B (f p) x) :
    ∃ g : P → B.X → A.X, PlotAt B A g p (f p x) ∧
      (∀ᶠ z in 𝓝 (p, x), g z.1 (f z.1 z.2) = z.2) ∧
      (∀ᶠ z in 𝓝 (p, f p x), f z.1 (g z.1 z.2) = z.2) := by

  let : Nonempty A.X := ⟨x⟩
  obtain ⟨s, u, j⟩ := h.inj_near r
  let g (q : P) := invFunOn (f q) s
  have L : ∀ᶠ z in 𝓝 (p, x), g z.1 (f z.1 z.2) = z.2 := by
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod j u] with z k
    exact k.1.leftInvOn_invFunOn k.2
  refine ⟨g, ?_, L, h.lift r (L.mono fun _ e => congrArg _ e)⟩
  filter_upwards [h] with s hs hp
  obtain ⟨k, sk, e⟩ := hs hp
  have t : Tendsto (Prod.mk p) (𝓝 x) (𝓝 (p, x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have H := sk.localDiffeoAt_over (r.congr ((t.eventually e).mono fun _ y => (y hp).symm))
  have K := H.localDiffeoAt_inv.smoothAt.snd
  refine ⟨fun z => (H.inv z).2, ?_, h.lift r ?_⟩
  · rw [← e.self_of_nhds hp]
    exact K
  · filter_upwards [e, L, (pv (A := A)).eventually H.left] with z ez lz hz uz
    rw [lz, ← ez uz]
    exact congrArg Prod.snd hz

open Manifold.Cutting

lemma positive_near {C : OpenManifold m} {f : P → A.X → C.X}
    {u : Orientation.Field A} {v : Orientation.Field C} (h : PlotAt A C f p x)
    (r : Manifold.Orientation.PreservesOrientationAt u v (f p) x) :
    ∀ᶠ z in 𝓝 (p, x), Manifold.Orientation.PreservesOrientationAt u v (f z.1) z.2 := by
  apply eventually_prod_of_pieces
  filter_upwards [h] with s hs hp
  obtain ⟨g, hg, e⟩ := hs hp
  have eq : ∀ᶠ z in 𝓝 (p, x), z.1.val ∈ s.v →
      f z.1 =ᶠ[𝓝 z.2] (fun x => g (z.1.val, x)) := by
    filter_upwards [eventually_eventually_nhds.mpr e] with z ez uz
    have t : Tendsto (Prod.mk z.1) (𝓝 z.2) (𝓝 z) :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact (t.eventually ez).mono fun _ k => (k uz).symm
  have j := r.germ (eq.self_of_nhds hp)
  have t :=
    Manifold.Orientation.stable_positiveAt (P := (vec P.E).prod A) u v (fun z x => g (z.1, x))
    Prod.snd (p := (p.val, x))
    (SmoothAt.comp (g := g) (f := fun z : (P.E × A.X) × A.X => (z.1.1, z.2))
      (B := (vec P.E).prod A) (A := ((vec P.E).prod A).prod A)
      (x := ((p.val, x), x)) hg (smoothAt_fst.fst.pair smoothAt_snd)).atPoint smoothAt_snd.atPoint j.regular
  filter_upwards [eq, (pv (A := A)).eventually (t.and (localDiffeoAt_slice_near hg j.regular))]
    with z ez a uz
  exact ((a.1 a.2).mpr j).germ (ez uz).symm

end PlotAt

namespace ArcSubdivision
open Manifold.Cutting Manifold.TangentOrientation

lemma positive_jet {n} {A B : OpenManifold n} {u : Orientation.Field A} {v : Orientation.Field B}
    {f g : A.X → B.X} {x} (h : Manifold.Orientation.PreservesOrientationAt u v f x)
      (k : SmoothAt A B g x)
    (e : f x = g x) (t : derivAt A B f x = derivAt A B g x) :
    Manifold.Orientation.PreservesOrientationAt u v g x := by
  have r := k.localDiffeoAt (by rw [← t]; exact (AtlasOrientation.derivativeEquiv h.regular).bijective)
  refine ⟨r, ?_⟩
  have a : AtlasOrientation.derivativeEquiv h.regular = AtlasOrientation.derivativeEquiv r :=
    DFunLike.ext _ _ fun y => DFunLike.congr_fun t y
  rw [AtlasOrientation.PreservesAt, ← a, h.preserves, e]

abbrev disk := (Manifold.Collars.euclidean 2).toOpenManifold

abbrev transverseOrientation := (Manifold.Collars.euclidean 2).orientation

abbrev ambientOrientation :=
  Manifold.Orientation.rightFirst transverseOrientation Manifold.Orientation.realOrientation

abbrev axisPoint (t : ℝ) : PortCoordinates := (0, t)

section
variable {f : PortCoordinates → PortCoordinates} {t : ℝ}

/-- Through-frame rule on the axis. -/
structure PreservesTransverseFrame (f : PortCoordinates → PortCoordinates) (t : ℝ) : Prop where
  center : (f (axisPoint t)).1 = 0
  transverse : derivAt PortSpace ArcSubdivision.disk (Prod.fst ∘ f) (axisPoint t) =
    derivAt PortSpace ArcSubdivision.disk Prod.fst (axisPoint t)

lemma PreservesTransverseFrame.orientation (h : PreservesTransverseFrame f t)
    (k : SmoothAt PortSpace PortSpace f (axisPoint t)) :
    Manifold.Orientation.PreservesOrientationAt ambientOrientation ambientOrientation f
      (axisPoint t) ↔ 0 < deriv (fun u => (f (axisPoint u)).2) t := by
  have j :=
    Manifold.Orientation.positiveAt_over_iff (u := transverseOrientation)
      (v := Manifold.Orientation.realOrientation) (v' := Manifold.Orientation.realOrientation) k.snd

  let g : PortCoordinates → PortCoordinates := fun z => (z.1, (f z).2)
  have sg : SmoothAt PortSpace PortSpace g (axisPoint t) := smoothAt_fst.pair k.snd
  have eq : f (axisPoint t) = g (axisPoint t) := Prod.ext h.center rfl
  have de :
      derivAt PortSpace PortSpace f (axisPoint t) = derivAt PortSpace PortSpace g (axisPoint t) :=
    (k.fst.d_pair k.snd).trans ((congrArg (fun d => ContinuousLinearMap.prod d _) h.transverse).trans (smoothAt_fst.d_pair k.snd).symm)
  refine (⟨fun s => positive_jet s sg eq de, fun s => positive_jet s k eq.symm de.symm⟩ :
    _ ↔ Manifold.Orientation.PreservesOrientationAt ambientOrientation ambientOrientation g (axisPoint t)).trans (j.trans ?_)
  exact ⟨fun r => (Manifold.Orientation.emitsReal_iff _).mp r.preserves,
      Manifold.Orientation.positiveAt_real
    ((smoothAt_self_iff (m:=1) (n:=1) (by simp) (by simp) _ _).mp k.snd.slice)⟩

lemma span_axis {z : PortCoordinates} (h : z.1 = 0) :
    axis z = ContinuousLinearMap.fst ℝ Plane ℝ :=
  indicator_of_mem (show z ∈ {x : PortCoordinates | x.1 = 0} from h) _

lemma axis_support {z : PortCoordinates} : axis z ≠ 0 ↔ z.1 = 0 := by
  refine ⟨fun k => by_contra fun h => k (indicator_of_notMem (show z ∉ {x : PortCoordinates | x.1 = 0} from h) _), fun h k => ?_⟩
  rw [span_axis h] at k
  obtain ⟨x, hx⟩ := exists_ne (0 : Plane)
  exact hx (DFunLike.congr_fun k (x, 0))

lemma preservesTransverseFrame_back (k : SmoothAt PortSpace PortSpace f (axisPoint t)) :
    PreservesTransverseFrame f t ↔ pullFrame PortSpace (B := PortSpace) f axis (axisPoint t) =
      axis (axisPoint t) := by
  by_cases e : (f (axisPoint t)).1 = 0
  · have law := smoothAt_fst.d_comp k
    rw [d_fst] at law
    rw [pullFrame, span_axis e, span_axis (z := axisPoint t) rfl]
    exact ⟨fun h => law.symm.trans (h.transverse.trans d_fst),
      fun h => ⟨e, law.trans (h.trans (d_fst (A := ArcSubdivision.disk) (B := LineM) (z := axisPoint t)).symm)⟩⟩
  have z : pullFrame PortSpace (B := PortSpace) f axis (axisPoint t) = 0 := by
    rw [pullFrame, not_not.mp (mt axis_support.mp e)]
    rfl
  exact ⟨fun h => (e h.center).elim,
    fun h => ((axis_support (z := axisPoint t)).mpr rfl (h.symm.trans z)).elim⟩

variable {g : PortCoordinates → PortCoordinates} {a : PortCoordinates → ℝ}

def mix (s : ℝ) (x y : PortCoordinates) : PortCoordinates := x + s • (y-x)

lemma mix_zero (x y : PortCoordinates) : mix 0 x y = x := by simp [mix]

lemma mix_one (x y : PortCoordinates) : mix 1 x y = y := by simp [mix]

lemma mix_sameGerm (s : ℝ) (x : PortCoordinates) : mix s x x = x := by simp [mix]

lemma PreservesTransverseFrame.mix (h : PreservesTransverseFrame f t)
    (j : PreservesTransverseFrame g t)
    (hf : SmoothAt PortSpace PortSpace f (axisPoint t)) (hg : SmoothAt PortSpace PortSpace g
        (axisPoint t))
    (ha : SmoothAt PortSpace R a (axisPoint t)) :
    PreservesTransverseFrame (fun z => mix (a z) (f z) (g z)) t := by
  let ψ : (Plane × Plane) × ℝ → Plane :=
    fun u => u.1.1 + u.2 • (u.1.2-u.1.1)
  let κ (f g : PortCoordinates → PortCoordinates) (z : PortCoordinates) := (((f z).1, (g z).1), a z)
  have i : ψ ∘ κ id id = Prod.fst := by funext z; simp [ψ,κ]
  have e : κ f g (axisPoint t) = κ id id (axisPoint t) := by unfold κ; rw [h.center,j.center]; rfl
  let E := (ArcSubdivision.disk.prod ArcSubdivision.disk).prod R
  have de :
      derivAt PortSpace E (κ f g) (axisPoint t) = derivAt PortSpace E (κ id id) (axisPoint t) := by
    erw [(hf.fst.pair hg.fst).d_pair ha,
      (smoothAt_fst.pair smoothAt_fst).d_pair ha]
    erw [hf.fst.d_pair hg.fst, h.transverse, j.transverse, smoothAt_fst.d_pair smoothAt_fst]
  have sψ (u) : SmoothAt E ArcSubdivision.disk ψ u :=
    ((smoothAt_fst.fst.prodVec smoothAt_fst.snd).prodVec smoothAt_snd).post ψ
      (contDiff_fst.fst.add (contDiff_snd.smul (contDiff_fst.snd.sub contDiff_fst.fst))) _
  refine ⟨(congrArg ψ e).trans (congrFun i _), ?_⟩
  change derivAt PortSpace ArcSubdivision.disk (ψ ∘ κ f g) (axisPoint t) = _
  have s (f g) (sf : SmoothAt PortSpace E (κ f g) (axisPoint t)) := (sψ _).d_comp sf
  rw [s f g ((hf.fst.pair hg.fst).pair ha), de, e,
      ← s id id ((smoothAt_fst.pair smoothAt_fst).pair ha), i]
  rfl

end

variable {P : Topology.Prism} {p : P}

def core (t : P × ℝ) := (t.1, axisPoint t.2)

lemma core_near (p : P) (t : ℝ) : Tendsto core (𝓝 (p, t)) (𝓝 (p, axisPoint t)) :=
  (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousAt

lemma flat_near (p : P) (t : ℝ) :
    Tendsto (fun z => (z.1, z.2.2)) (𝓝 (p, axisPoint t)) (𝓝 (p, t)) :=
  (continuous_fst.prodMk continuous_snd.snd).continuousAt

abbrev ChartChange (P : Topology.Prism) := P → PortCoordinates → PortCoordinates

def along (f : ChartChange P) (p : P) (t : ℝ) := (f p (axisPoint t)).2

structure RegularTransition (f : ChartChange P) (p : P) (t : ℝ) : Prop where
  plot : PlotAt PortSpace PortSpace f p (axisPoint t)
  near_preservesTransverseFrame : ∀ᶠ z in 𝓝 (p, t), PreservesTransverseFrame (f z.1) z.2
  pos : Manifold.Orientation.PreservesOrientationAt ambientOrientation ambientOrientation (f p) (axisPoint t)

namespace RegularTransition

variable {f g : ChartChange P} {t : ℝ}

lemma preservesTransverseFrame (h : RegularTransition f p t) : PreservesTransverseFrame (f p) t :=
  h.near_preservesTransverseFrame.self_of_nhds

lemma center (h : RegularTransition f p t) : f p (axisPoint t) = axisPoint (along f p t) :=
  Prod.ext h.preservesTransverseFrame.center rfl

lemma smoothGerm (h : RegularTransition f p t) : SmoothAt PortSpace PortSpace (f p) (axisPoint t) :=
  (LocalDiffeoAt.smoothAt h.pos.regular)

lemma speed (h : RegularTransition f p t) : 0 < deriv (along f p) t :=
  (h.preservesTransverseFrame.orientation h.smoothGerm).mp h.pos

lemma diffAlong (h : RegularTransition f p t) : DifferentiableAt ℝ (along f p) t :=
  (((smoothAt_self_iff (m := 1) (n := 1) (by simp) (by simp) _ _).mp
    h.smoothGerm.snd.slice).self_of_nhds).differentiableAt (by simp)

lemma around (h : RegularTransition f p t) :
    ∀ᶠ z in 𝓝 (p, t), RegularTransition f z.1 z.2 := by
  filter_upwards [(core_near p t).eventually h.plot.around,
    (core_near p t).eventually (h.plot.positive_near h.pos),
    eventually_eventually_nhds.mpr h.near_preservesTransverseFrame]
    with z a b c
  exact ⟨a, c, b⟩

lemma congr (h : RegularTransition f p t)
    (e : uncurry f =ᶠ[𝓝 (p, axisPoint t)] uncurry g) : RegularTransition g p t := by
  have k : ∀ᶠ z in 𝓝 (p, t), f z.1 =ᶠ[𝓝 (axisPoint z.2)] g z.1 := by
    filter_upwards [(core_near p t).eventually (eventually_eventually_nhds.mpr e)]
      with z i
    exact ((continuousAt_const (y := z.1)).tendsto.prodMk_nhds tendsto_id).eventually i
  refine ⟨h.plot.congr e, ?_, h.pos.germ k.self_of_nhds⟩
  filter_upwards [k, h.near_preservesTransverseFrame] with z i j
  exact ⟨by rw [← i.eq_of_nhds,j.center],
    (d_congr (i.symm.fun_comp _)).trans j.transverse⟩

lemma on_axis (h : RegularTransition f p t) :
    ∀ᶠ z in 𝓝 (p, axisPoint t), (f z.1 z.2).1 = 0 ↔ z.2.1 = 0 := by
  let F : ChartChange P := fun p z => ((f p z).1, z.2)
  have pp : PlotAt PortSpace PortSpace F p (axisPoint t) := h.plot.fst.pair (.const smoothAt_snd)
  have dF :
      derivAt PortSpace PortSpace (F p) (axisPoint t) = derivAt PortSpace PortSpace id
        (axisPoint t) := by
    erw [h.smoothGerm.fst.d_pair smoothAt_snd, h.preservesTransverseFrame.transverse]
    exact (smoothAt_fst.d_pair smoothAt_snd).symm
  have r : LocalDiffeoAt PortSpace PortSpace (F p) (axisPoint t) :=
    (h.smoothGerm.fst.pair smoothAt_snd).localDiffeoAt (by change Bijective (derivAt PortSpace PortSpace (F p) _); rw [dF, d_id]; exact bijective_id)
  filter_upwards [(flat_near p t).eventually h.near_preservesTransverseFrame, pp.eventually_inj r
    (continuous_fst.continuousAt (x := (p, axisPoint t))) continuous_snd.continuousAt
    (continuousAt_const.tendsto.prodMk_nhds continuous_snd.snd.continuousAt)]
    with z a b
  exact ⟨fun e => congrArg Prod.fst (b (Prod.ext (e.trans a.center.symm) rfl)),
    fun e => (congrArg (fun x => (f z.1 x).1) (show z.2 = axisPoint z.2.2 from Prod.ext e rfl)).trans a.center⟩

lemma through (h : RegularTransition f p t) :
    ∀ᶠ z in 𝓝 (p, axisPoint t),
      ∀ c d, pullFrame PortSpace (B := PortSpace) (f z.1) (weightedAxis c d) z.2 =
        weightedAxis c d z.2 := by
  filter_upwards [h.on_axis, (flat_near p t).eventually h.around] with z e j c d
  unfold weightedAxis
  split
  · by_cases k : z.2.1 = 0
    · have eq : axisPoint z.2.2 = z.2 := Prod.ext k.symm rfl
      rw [← eq, ← preservesTransverseFrame_back j.smoothGerm]; exact j.preservesTransverseFrame
    rw [pullFrame,not_not.mp <| mt axis_support.mp (mt e.mp k),
      not_not.mp <| mt axis_support.mp k]
    rfl
  rw [pullFrame_zero]

lemma interpolate (h : RegularTransition f p t) (j : RegularTransition g p t)
    {a : P → ℝ → ℝ} (pa : PlotAt R R a p t) (a0 : 0 ≤ a p t) (a1 : a p t ≤ 1)
    (trail : 0 ≤ deriv (a p) t * (along g p t - along f p t)) :
    RegularTransition (fun q z => mix (a q z.2) (f q z) (g q z)) p t := by
  let F : ChartChange P := fun q z => mix (a q z.2) (f q z) (g q z)
  have ap := pa.comp (A := PortSpace) (x := axisPoint t) (.const smoothAt_snd)
  have pp : PlotAt PortSpace PortSpace F p (axisPoint t) :=
    (h.plot.fst.add (ap.smul (j.plot.fst.sub h.plot.fst))).pair
      (h.plot.snd.add (ap.smul (j.plot.snd.sub h.plot.snd)))
  have through : ∀ᶠ z in 𝓝 (p, t), PreservesTransverseFrame (F z.1) z.2 := by
    filter_upwards [h.around, j.around, (core_near p t).eventually ap.smoothGerm]
      with z a b k
    exact a.preservesTransverseFrame.mix b.preservesTransverseFrame a.smoothGerm b.smoothGerm k
  refine ⟨pp, through, (through.self_of_nhds.orientation pp.smoothGerm.self_of_nhds).mpr ?_⟩
  change 0 < deriv (along f p + a p * (along g p - along f p)) t
  have ad := (((smoothAt_self_iff (m := 1) (n := 1) (by simp) (by simp) _ _).mp
    pa.smoothGerm.self_of_nhds).self_of_nhds).differentiableAt (by simp)
  have ds := j.diffAlong.sub h.diffAlong
  rw [deriv_add h.diffAlong (ad.mul ds), deriv_mul ad ds, deriv_sub j.diffAlong h.diffAlong,
      Pi.sub_apply]
  rcases eq_or_lt_of_le a0 with eq | lt
  · rw [← eq]; linarith [h.speed]
  linarith [mul_pos lt j.speed, mul_nonneg (sub_nonneg.mpr a1) h.speed.le]

lemma axial {b : ℝ → ℝ} (k : SmoothAt R R b t) (bk : 0 < deriv b t) :
    RegularTransition (fun (_ : P) z => (z.1, b z.2)) p t := by
  have a : ∀ s, PreservesTransverseFrame (fun z => (z.1, b z.2)) s := fun _ => ⟨rfl, rfl⟩
  have j : SmoothAt PortSpace PortSpace (fun z => (z.1, b z.2)) (axisPoint t) :=
    smoothAt_fst.pair (SmoothAt.comp (A := PortSpace) (B := LineM) (C := LineM) (g := b) (f := Prod.snd) (x := axisPoint t) k smoothAt_snd)
  exact ⟨.const j, .of_forall fun _ => a _, ((a t).orientation j).mpr bk⟩

end RegularTransition

open scoped ContDiff

lemma regularTransition_extend {a b t : ℝ} (ab : a < b) (ht : t ∈ Icc a b)
    {f g : ChartChange P}
    (hf : ∀ s ∈ Icc a t, RegularTransition f p s)
    (hg : ∀ s ∈ Icc t b, RegularTransition g p s)
    (gap : along f p t < along g p t) :
    ∃ k : ChartChange P, (∀ s ∈ Icc a b, RegularTransition k p s) ∧
      (uncurry k =ᶠ[𝓝 (p, axisPoint a)] uncurry f) ∧
      (uncurry k =ᶠ[𝓝 (p, axisPoint b)] uncurry g) := by
  have u := hf t ⟨ht.1, le_rfl⟩
  have v := hg t ⟨le_rfl, ht.2⟩
  have d : Tendsto (Prod.mk p) (𝓝 t) (𝓝 (p, t)) :=
    continuousAt_const.tendsto.prodMk_nhds tendsto_id
  have ev := (d.eventually (u.around.and v.around)).and
    (u.diffAlong.continuousAt.eventually_lt v.diffAlong.continuousAt gap)
  obtain ⟨l, r, ⟨lt, tr⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  have : max l a < min r b :=
    max_lt (lt_min (lt.trans tr) (lt.trans_le ht.2)) (lt_min (ht.1.trans_lt tr) ab)
  obtain ⟨i, ii, k⟩ := exists_between this
  obtain ⟨j, ij, jj⟩ := exists_between k
  obtain ⟨li, ai⟩ := max_lt_iff.mp ii
  obtain ⟨jr, jb⟩ := lt_min_iff.mp jj

  let w (s) := Real.smoothTransition ((s-i)/(j-i))
  have sm : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have ji : 0 < j-i := sub_pos.mpr ij
  have mo : Monotone w := fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h i) ji.le)
  let u : ChartChange P := fun q z => mix (w z.2) (f q z) (g q z)
  have left (s) (h : s < i) : uncurry u =ᶠ[𝓝 (p, axisPoint s)] uncurry f := by
    filter_upwards [(continuous_snd.snd.continuousAt (x := (p, axisPoint s))).eventually
      (gt_mem_nhds h)] with z hz
    dsimp only [u, uncurry, w]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hz)) ji.le), mix_zero]
  have right (s) (h : j < s) : uncurry u =ᶠ[𝓝 (p, axisPoint s)] uncurry g := by
    filter_upwards [(continuous_snd.snd.continuousAt (x := (p, axisPoint s))).eventually
      (lt_mem_nhds h)] with z hz
    dsimp only [u, uncurry, w]
    rw [Real.smoothTransition.one_of_one_le
      ((one_le_div ji).mpr (sub_le_sub_right (le_of_lt hz) i)), mix_one]

  refine ⟨u, ?_, left a ai, right b jb⟩
  intro s hs
  rcases le_or_gt s l with sl|ls
  · exact (hf s ⟨hs.1, sl.trans lt.le⟩).congr (left s (sl.trans_lt li)).symm
  rcases le_or_gt r s with rs|sr
  · exact (hg s ⟨tr.le.trans rs, hs.2⟩).congr (right s (jr.trans_le rs)).symm
  obtain ⟨⟨hs, ks⟩, g⟩ := e ⟨ls, sr⟩
  exact hs.interpolate ks (a := fun _ => w)
    (.const ((smoothAt_self_iff (m := 1) (n := 1) (by simp) (by simp) _ _).mpr
      (.of_forall fun _ => sm.contDiffAt)))
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    (mul_nonneg mo.deriv_nonneg (sub_nonneg.mpr g.le))

lemma regularTransition_between {a b : ℝ} (ab : a < b)
    {f g : ChartChange P} (hf : RegularTransition f p a) (hg : RegularTransition g p b)
    (gap : along f p a < along g p b) :
    ∃ k : ChartChange P, (∀ s ∈ Icc a b, RegularTransition k p s) ∧
      (uncurry k =ᶠ[𝓝 (p, axisPoint a)] uncurry f) ∧
      (uncurry k =ᶠ[𝓝 (p, axisPoint b)] uncurry g) := by
  obtain ⟨x, l, xr⟩ := exists_between gap
  obtain ⟨y, d, r⟩ := exists_between xr
  let m := (y-x)/(b-a)
  let u t := x + (t-a)*m
  have mid (t) : RegularTransition (fun _ z => (z.1, u z.2)) p t := by
    have sm : ContDiff ℝ ∞ u := contDiff_const.add
      ((contDiff_id.sub contDiff_const).mul contDiff_const)
    apply RegularTransition.axial
    · exact (smoothAt_self_iff (m := 1) (n := 1) (by simp) (by simp) _ _).mpr
        (.of_forall fun _ => sm.contDiffAt)
    · simpa [u] using show 0 < m from div_pos (sub_pos.mpr d) (sub_pos.mpr ab)
  have ue : u b = y := by
    have nz := (sub_pos.mpr ab).ne'
    unfold u m
    field_simp; ring
  obtain ⟨w, hw, wl, wr⟩ := regularTransition_extend ab (left_mem_Icc.mpr ab.le)
    (f := f) (by simpa) (fun t _ => mid t) (by change _ < u a; simpa [u])

  have q : along w p b = y := (congrArg Prod.snd wr.eq_of_nhds).trans ue
  obtain ⟨k, h, kl, kr⟩ := regularTransition_extend ab (right_mem_Icc.mpr ab.le) hw
    (g := g) (by simpa) (by rwa [q])
  exact ⟨k, h, kl.trans wl, kr⟩

lemma regularTransition_mono {a b : ℝ} {f : ChartChange P}
    (h : ∀ s ∈ Icc a b, RegularTransition f p s) : StrictMonoOn (along f p) (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s hs => (h s hs).diffAlong.continuousAt.continuousWithinAt)
    (fun s hs => (h s (interior_subset hs)).speed)

abbrev ChartFamily (P : Topology.Prism) (X : Manifold.Collars.OrientedManifold 3) :=
  P → PortCoordinates → X.X

variable {X : Manifold.Collars.OrientedManifold 3}

/-- Positive chart event. -/
structure OrientedChart (X : Manifold.Collars.OrientedManifold 3) (f : ChartFamily P X) (p : P)
    (z : PortCoordinates) :
    Prop where
  plot : PlotAt PortSpace X.toOpenManifold f p z
  pos : Manifold.Orientation.PreservesOrientationAt ambientOrientation X.orientation (f p) z

variable {f g : ChartFamily P X} {z : PortCoordinates} {c d t u : ℝ}

lemma slice_eq {A B : Type*} [TopologicalSpace A]
    {f g : P → A → B} {x : A}
    (e : uncurry f =ᶠ[𝓝 (p, x)] uncurry g) :
    f p =ᶠ[𝓝 x] g p :=
  (continuousAt_const.tendsto.prodMk_nhds tendsto_id).eventually e

lemma OrientedChart.localDiffeoAt (h : OrientedChart X f p z) :
    LocalDiffeoAt PortSpace X.toOpenManifold (f p) z :=
  h.pos.regular

lemma OrientedChart.near (h : OrientedChart X f p z) :
    ∀ᶠ y in 𝓝 (p, z), OrientedChart X f y.1 y.2 :=
  (h.plot.around.and (h.plot.positive_near h.pos)).mono fun _ k => ⟨k.1, k.2⟩

lemma OrientedChart.congr (h : OrientedChart X f p z) (e : uncurry f =ᶠ[𝓝 (p, z)] uncurry g) :
    OrientedChart X g p z :=
  ⟨h.plot.congr e, h.pos.germ (slice_eq e)⟩

variable {W : P → ℝ → Frame X.toOpenManifold}

/-- Ribbon predicate, pointwise exact. -/
def MatchesAxis (W : P → ℝ → Frame X.toOpenManifold) (c : ℝ)
    (f : ChartFamily P X) (y : P × PortCoordinates) :=
  ∀ d, pullFrame PortSpace (B := X.toOpenManifold) (f y.1) (W y.1 d) y.2 = weightedAxis c d y.2

lemma MatchesAxis.frame (r : MatchesAxis W c f (p, z)) (h : OrientedChart X f p z) (d) :
    W p d (f p z) ≠ 0 ↔ d = c ∧ z.1 = 0 := by
  refine (h.localDiffeoAt.same (r d)).symm.trans ?_
  change weightedAxis c d z ≠ 0 ↔ _
  unfold weightedAxis
  split
  · exact axis_support.trans (and_iff_right (by exact Eq.symm (by assumption))).symm
  · rename_i e
    simp [Ne.symm e]

lemma sameGerm_matchesAxis (h : OrientedChart X f p (axisPoint t))
    (j : OrientedChart X g p (axisPoint u))
    (r : MatchesAxis W c f (p, axisPoint t)) (s : MatchesAxis W d g (p, axisPoint u))
    (e : f p (axisPoint t) = g p (axisPoint u)) : c = d := by
  have l := (r.frame h c).mpr ⟨rfl, rfl⟩
  rw [e] at l
  exact ((s.frame j c).mp l).1

lemma OrientedChart.into (h : OrientedChart X f p (axisPoint t))
    (j : OrientedChart X g p (axisPoint u))
    (r : ∀ᶠ y in 𝓝 (p, axisPoint t), MatchesAxis W c f y)
    (s : ∀ᶠ y in 𝓝 (p, axisPoint u), MatchesAxis W c g y)
    (e : g p (axisPoint u) = f p (axisPoint t)) :
    ∃ k : ChartChange P, RegularTransition k p t ∧ k p (axisPoint t) = axisPoint u ∧
      (∀ᶠ y in 𝓝 (p, axisPoint t), g y.1 (k y.1 y.2) = f y.1 y.2) := by
  obtain ⟨v, b, l, v'⟩ := j.plot.inverse j.localDiffeoAt
  have iv :=
    j.pos.of_comp_right ((Manifold.Orientation.PreservesOrientation.identity
          ambientOrientation).pointwise (axisPoint u) |>.germ
    (slice_eq (f := fun q => v q ∘ g q) (g := fun _ => id) l).symm)

  rw [e] at b iv v'
  let k : ChartChange P := fun q => v q ∘ f q
  have eq : k p (axisPoint t) = axisPoint u := by
    rw [show k p (axisPoint t) = v p (f p (axisPoint t)) from rfl, ← e]
    exact l.self_of_nhds
  have eqn : uncurry (fun q => g q ∘ k q) =ᶠ[𝓝 (p, axisPoint t)] uncurry f :=
    h.plot.tendsto_graph.eventually v'
  have kp : PlotAt PortSpace PortSpace k p (axisPoint t) :=
    b.comp (A := PortSpace) (B := X.toOpenManifold) (C := PortSpace) (f := f) (g := v) h.plot
  refine ⟨k, ⟨kp, ?_, h.pos.comp iv⟩, eq, eqn⟩
  have near := kp.tendsto_graph
  rw [eq] at near
  have ev := ((kp.smoothGerm.and r).and (near.eventually (j.near.and s))).and
    (eventually_eventually_nhds.mpr eqn)
  filter_upwards [(core_near p t).eventually ev] with ⟨q, y⟩
    ⟨⟨⟨m, a⟩, ⟨n, b⟩⟩, e⟩
  apply (preservesTransverseFrame_back m).mpr
  have law := m.pullFrame_comp n.localDiffeoAt.smoothAt (W q c)
  erw [pullFrame_mono (A := PortSpace) (B := PortSpace) (f := k q) (x := axisPoint y) (b c),
    pullFrame_germ (W q c) (slice_eq (g := f) e), a c] at law
  simpa only [weightedAxis, ite_true] using! law

lemma OrientedChart.pre {k : ChartChange P} (h : OrientedChart X f p (k p (axisPoint t)))
    (j : RegularTransition k p t) :
    OrientedChart X (fun q => f q ∘ k q) p (axisPoint t) :=
  ⟨h.plot.comp (A := PortSpace) (B := PortSpace) (C := X.toOpenManifold) (g := f) (f := k) j.plot,
      j.pos.comp h.pos⟩

lemma RegularTransition.matchesAxis {k : ChartChange P} (j : RegularTransition k p t) :
    ∀ᶠ y in 𝓝 (p, axisPoint t), OrientedChart X f y.1 (k y.1 y.2) →
      MatchesAxis W c f (y.1, k y.1 y.2) →
      MatchesAxis W c (fun q => f q ∘ k q) y := by
  filter_upwards [j.plot.smoothGerm, j.through] with y s r a b d
  rw [← s.pullFrame_comp a.localDiffeoAt.smoothAt, pullFrame_mono (b d), r]

lemma matchesAxis_congr (e : uncurry f =ᶠ[𝓝 (p, z)] uncurry g) (r : MatchesAxis W c f (p, z)) :
    MatchesAxis W c g (p, z) :=
  fun d => (pullFrame_germ _ (slice_eq e.symm)).trans (r d)

def translateHeight (r : ℝ) (z : PortCoordinates) := (z.1, z.2+r)

lemma translateHeight_back (r : ℝ) (z) : translateHeight (-r) (translateHeight r z) = z :=
  Prod.ext rfl (by simp [translateHeight])

lemma translateHeight_axisPoint (r t : ℝ) : translateHeight r (axisPoint t) = axisPoint (t+r) := rfl

lemma regularTransition_translateHeight (r : ℝ) :
    RegularTransition (fun _ : P => translateHeight r) p t :=
  RegularTransition.axial (b := fun x => x+r) (by
    apply (smoothAt_self_iff ..).mpr
    exact .of_forall fun _ => (contDiff_id.add contDiff_const).contDiffAt)
    (by simp)

end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle
