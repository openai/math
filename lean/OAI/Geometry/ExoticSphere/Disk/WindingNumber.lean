import OAI.Geometry.ExoticSphere.Disk.WrithePotential
import OAI.Geometry.ExoticSphere.PageFibration.AngularCoordinates
import OAI.Geometry.Skein.FramedCurve.OrientedLoops

/-!
Lifts of the phase define winding and give its behavior under homotopies and local edits.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting

variable {M : OpenManifold 3} {o : Orientation.Field M}

lemma sideFilter_map {g : ℝ → ℝ} {t} (p : Manifold.Orientation.PreservesOrientationAt
      Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation g t) (b) :
    map g (sideFilter t b) = sideFilter (g t) b := by
  obtain ⟨q, e⟩ := Manifold.Collars.IncreasingDiffeo.extend_germ (LocalDiffeoAt.smoothAt p.regular)
    ((Manifold.Orientation.emitsReal_iff p.regular).mp p.preserves)
  rw [map_congr (e.filter_mono (sideFilter_le ..)), e.eq_of_nhds]
  cases b
  · exact Manifold.Collars.IncreasingDiffeo.map_ray (q.localDiffeoAt _)
      (Set.ext fun _ => q.strict.lt_iff_lt)
  · exact Manifold.Collars.IncreasingDiffeo.map_ray (q.localDiffeoAt _)
      (Set.ext fun _ => q.strict.lt_iff_lt)

structure PositiveParam (o : Orientation.Field M) (w : Frame M) (f : ℝ → M.X) (t : ℝ) : Prop where
  smoothAt : SmoothAt R M f t
  head : CompatibleOrientation Manifold.Orientation.realOrientation o w f t
  enters : ∀ᶠ y in 𝓝 t, f y ∈ TangleCategory.support w

def orientedCurve (o : Orientation.Field M) (w : Frame M) : OrientedCurve M.X where
  s := TangleCategory.support w
  side x b := ⨆ f : ℝ → M.X, ⨆ t, ⨆ (_ : PositiveParam o w f t), ⨆ (_ : f t = x),
    map f (sideFilter t b)

variable {w v : Frame M} {f g : ℝ → M.X} {t r : ℝ} {x : M.X}

lemma PositiveParam.trace (p : PositiveParam o w f t) (n : RegularFrameAt M w (f t)) :
    map f (𝓝 t) = 𝓝[TangleCategory.support w] (f t) :=
  p.head.axis n p.smoothAt p.enters

lemma PositiveParam.compare (p : PositiveParam o w f t) (q : PositiveParam o w g r) (e : f t = g r)
    (n : RegularFrameAt M w (g r)) (b) :
    map f (sideFilter t b) = map g (sideFilter r b) := by
  obtain ⟨h, rfl, pos, z⟩ := p.head.change q.head p.smoothAt q.smoothAt e
    (by rw [q.trace n, p.trace (e.symm ▸ n), e])
  rw [map_congr (z.filter_mono (sideFilter_le ..)), ← map_map, sideFilter_map pos]

lemma PositiveParam.side (p : PositiveParam o w f t) (n : RegularFrameAt M w (f t)) (b) :
    (orientedCurve o w).side (f t) b = map f (sideFilter t b) := by
  simp only [orientedCurve]
  refine le_antisymm ?_ (le_iSup_of_le f <| le_iSup_of_le t <|
    le_iSup_of_le p <| le_iSup_of_le rfl le_rfl)
  exact iSup_le fun g => iSup_le fun r => iSup_le fun q => iSup_le fun e =>
    (q.compare p e n b).le

lemma circuitPositiveParam {f} (h : OrientedLoop o w f) (t) : PositiveParam o w (f ∘ spin) t :=
  ⟨(h.smoothAt _).comp (spin_here _).smoothAt,
    (h.head _).pre (h.smoothAt _) (spin_positive.pointwise t),
    Eventually.of_forall (fun _ => h.mem _)⟩

lemma circuitPeriodicChart {f} (h : OrientedLoop o w f) (n : CompactFraming M w) :
    PeriodicChart (TangleCategory.support w) (orientedCurve o w).side (f ∘ spin) :=
  ⟨fun _ _ => h.inj.eq_iff,
    fun _ => h.mem _,
    fun t => (circuitPositiveParam h t).trace (n.frameRegularity _),
    fun t b => ((circuitPositiveParam h t).side (n.frameRegularity _) b).symm⟩

variable [T2Space M.X]

lemma belongs (o : Orientation.Field M) (n : CompactFraming M w) (m : x ∈ TangleCategory.support w) :
    ∃ f, OrientedLoop o w f ∧ x ∈ range (f ∘ spin) := by
  obtain ⟨f, h, z, rfl⟩ := n.orientedLoop o m
  obtain ⟨t, _, rfl⟩ := spin_bij.surjOn (mem_univ z)
  exact ⟨_, h, t, rfl⟩

lemma positiveParam (o : Orientation.Field M) (n : CompactFraming M w) (m : x ∈ TangleCategory.support w) :
    ∃ f t, PositiveParam o w f t ∧ x = f t := by
  obtain ⟨f, h, t, rfl⟩ := belongs o n m
  exact ⟨_, _, circuitPositiveParam h t, rfl⟩

lemma orientedCurve_isClosedCurve (o : Orientation.Field M) (n : CompactFraming M w) :
    IsClosedCurve (orientedCurve o w) :=
  ⟨n.compact, fun _ m =>
    let ⟨_, h, e⟩ := belongs o n m
    ⟨_, circuitPeriodicChart h n, e⟩⟩

omit [T2Space M.X] in
lemma PositiveParam.congr (p : PositiveParam o w f t) (e : w =ᶠ[𝓝 (f t)] v) :
    PositiveParam o v f t := by
  refine ⟨p.smoothAt, p.head.frame e.eq_of_nhds, ?_⟩
  filter_upwards [p.enters, p.smoothAt.continuous.eventually e] with y hy ey
  show v (f y) ≠ 0
  rwa [← ey]

lemma orientedCurve_side (o : Orientation.Field M) (n : CompactFraming M w) (m : x ∈ TangleCategory.support w)
    (e : w =ᶠ[𝓝 x] v) :
    (orientedCurve o w).side x = (orientedCurve o v).side x := by
  obtain ⟨f, t, p, rfl⟩ := positiveParam o n m
  funext b
  rw [p.side (n.frameRegularity _), (p.congr e).side ((n.frameRegularity _).congr e)]

lemma orientedCurve_like (o : Orientation.Field M) (n : CompactFraming M w)
    (nv : CompactFraming M v) (m : x ∈ TangleCategory.support w)
    (h : SameOrientation w v) : (orientedCurve o w).side x = (orientedCurve o v).side x := by
  obtain ⟨f, c, t, rfl⟩ := belongs o n m
  funext b
  rw [(circuitPositiveParam c _).side (n.frameRegularity _),
    (circuitPositiveParam (c.like nv h) _).side (nv.frameRegularity _)]

lemma orientedCurve_place {X Y : Manifold.Collars.OrientedManifold 3} {w : Frame X.toOpenManifold}
    (p : Manifold.Collars.OrientedEmbedding X Y) (n : CompactFraming X.toOpenManifold w)
    (x : X.X) (m : x ∈ TangleCategory.support w) (b) :
    map p.f ((orientedCurve X.orientation w).side x b) =
      (orientedCurve Y.orientation (pushFrame p w)).side (p.f x) b := by
  obtain ⟨f, c, t, rfl⟩ := belongs X.orientation n m

  rw [(circuitPositiveParam c _).side (n.frameRegularity _), map_map]
  exact ((circuitPositiveParam (c.place p) t).side ((n.pushesFrame p).frameRegularity _) b).symm

def winding (o : Orientation.Field M) (w : Frame M) (u : M.X → Circle) : ℤ :=
  Writhe.total (orientedCurve o w) u

variable {u u' : M.X → Circle}

lemma winding_lift (o : Orientation.Field M) (n : CompactFraming M w) {L}
    (ct : ContinuousOn L (TangleCategory.support w))
    (e : EqOn (spin ∘ L) u (TangleCategory.support w)) : winding o w u = 0 :=
  total_zero (orientedCurve_isClosedCurve o n) ct e

lemma winding_mul (o : Orientation.Field M) (n : CompactFraming M w)
    (ct : ContinuousOn u (TangleCategory.support w))
    (ct' : ContinuousOn u' (TangleCategory.support w)) :
    winding o w (u * u') = winding o w u + winding o w u' :=
  total_mul (orientedCurve_isClosedCurve o n) ct ct'

lemma winding_add (o : Orientation.Field M) (n : CompactFraming M w) (nv : CompactFraming M v)
    (d : Disjoint (TangleCategory.support w) (TangleCategory.support v)) (ct : ContinuousOn u (TangleCategory.support (w+v))) :
    winding o (w+v) u = winding o w u + winding o v u :=
  total_union (orientedCurve_isClosedCurve o (n.add nv d)) (orientedCurve_isClosedCurve o n)
    (orientedCurve_isClosedCurve o nv)
    ct (supp_join d) d
    (fun _ m => (orientedCurve_side o n m (nv.add_left w (Set.disjoint_left.mp d m))).symm)
    (fun _ m => (orientedCurve_side o nv m (n.add_right v (Set.disjoint_left.mp d.symm m))).symm)
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma winding_congr (o : Orientation.Field M) (n : CompactFraming M w)
    (ct : ContinuousOn u (TangleCategory.support w))
    (e : EqOn u u' (TangleCategory.support w)) : winding o w u = winding o w u' :=
  total_congr (orientedCurve_isClosedCurve o n) (orientedCurve_isClosedCurve o n) ct rfl
    (fun _ _ => rfl) e

lemma winding_zero (o : Orientation.Field M) (u) : winding o 0 u = 0 :=
  winding_lift o (.zero _) (L := 0) continuousOn_const (fun _ m => (m rfl).elim)

lemma winding_like (o : Orientation.Field M) (n : CompactFraming M w) (nv : CompactFraming M v)
    (h : SameOrientation w v) (ct : ContinuousOn u (TangleCategory.support w)) :
    winding o w u = winding o v u :=
  total_congr (orientedCurve_isClosedCurve o n) (orientedCurve_isClosedCurve o nv) ct h.supp
    (fun _ m => orientedCurve_like o n nv m h) (fun _ _ => rfl)

lemma winding_place {X Y : Manifold.Collars.OrientedManifold 3} {w : Frame X.toOpenManifold}
    {u : X.X → Circle} {u' : Y.X → Circle}
    (p : Manifold.Collars.OrientedEmbedding X Y) (n : CompactFraming X.toOpenManifold w)
      (ct : ContinuousOn u' (TangleCategory.support (pushFrame p w)))
    (e : EqOn (u' ∘ p.f) u (TangleCategory.support w)) :
    winding X.orientation w u = winding Y.orientation (pushFrame p w) u' :=
  total_map (orientedCurve_isClosedCurve X.orientation n) (orientedCurve_isClosedCurve Y.orientation
      (n.pushesFrame p))
    ct p.inj.injOn (PushesFrame.canonical p w).supp_eq.symm
    (fun _ m b => (orientedCurve_place p n _ m b).le) e

section

open PageFibration

def phaseChange (f : ℝ → Circle) : ℝ :=
  open Classical in if h : ∃ r, AngleChange f r then h.choose else 0

lemma sweep_phaseChange {f} (ct : ContinuousOn f seg) : AngleChange f (phaseChange f) := by
  rw [phaseChange, dite_eq_left (has_angleChange ct)]
  exact (has_angleChange ct).choose_spec

lemma phaseChange_eq {f r} (h : AngleChange f r) : phaseChange f = r :=
  (sweep_phaseChange h.continuous).unique h

lemma phaseChange_spin {f} (ct : ContinuousOn f seg) : spin (phaseChange f) = f 1 / f 0 :=
  (sweep_phaseChange ct).ends.symm

lemma phaseChange_congr {f g} (ct : ContinuousOn f seg) (e : EqOn f g seg) :
    phaseChange f = phaseChange g :=
  (phaseChange_eq ((sweep_phaseChange ct).congr e)).symm

variable {Y : Type} [TopologicalSpace Y] {s : Set Y} {F : Y × ℝ → Circle}

lemma phaseChange_continuousOn (c : ContinuousOn F (s ×ˢ seg)) :
    ContinuousOn (fun y => phaseChange (fun t => F (y, t))) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  let H : C(unitInterval × s, Circle) := ⟨fun z => F (z.2, z.1) / F (z.2, 0),
      (c.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)) (fun z => ⟨z.2.2, z.1.2⟩)).div'
      (c.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)
        (fun z => ⟨z.2.2, seg_zero⟩))⟩

  have start : ∀ y, H (0,y) = Circle.exp ((0 : C(s,ℝ)) y) := by simp [H]
  let b := Circle.isCoveringMap_exp.liftHomotopy H 0 start
  have e := Circle.isCoveringMap_exp.liftHomotopy_lifts H 0 start
  have sweep (y : s) : AngleChange (fun t => F (y, t))
      (b (1, y)/(2*Real.pi) - b (0, y)/(2*Real.pi)) := by
    let h (t : ℝ) := b (projIcc 0 1 zero_le_one t, y)/(2*Real.pi)
    have q : ContinuousOn h seg :=
      ((b.continuous.comp (continuous_projIcc.prodMk continuous_const)).div_const _).continuousOn
    have w := (AngleChange.mk q).mul_const (F (y, 0))
    have k : h 1 - h 0 = _ :=
      congrArg₂ (· - ·) (show h 1 = b (1, y)/(2*Real.pi) by simp [h])
        (show h 0 = b (0, y)/(2*Real.pi) by simp [h])
    rw [k] at w
    apply w.congr
    intro t m
    simp only [comp_apply, spin, h, mul_div_cancel₀ _ Real.two_pi_pos.ne',
      projIcc_of_mem _ m]
    have eq : Circle.exp (b (⟨t, m⟩, y)) = F (y, t)/F (y, 0) := congrFun e _
    rw [eq, div_mul_cancel]
  have ct t : Continuous (fun y => b (t,y)/(2*Real.pi)) := by fun_prop
  exact ((ct 1).sub (ct 0)).congr (fun y => (phaseChange_eq (sweep y)).symm)

lemma phaseChange_global (ct : ContinuousOn F (s ×ˢ seg)) {q : Circle}
    (bot : ∀ y ∈ s, F (y, 0) = q) :
    ∃ h, ContinuousOn h s ∧ EqOn (spin ∘ h) (fun y => F (y, 1)) s := by
  obtain ⟨r, rfl⟩ := spin_surj q
  refine ⟨_, (phaseChange_continuousOn ct).add (continuousOn_const (c := r)), fun y m => ?_⟩
  have c : ContinuousOn (fun t => F (y, t)) seg :=
    ct.comp (continuousOn_const.prodMk continuousOn_id) fun _ n => ⟨m, n⟩
  simp [spin_add, phaseChange_spin c, bot y m]

lemma lift_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → Circle}
    {S} (conv : Convex ℝ S) (ct : ContinuousOn u S) :
    ∃ h, ContinuousOn h S ∧ EqOn (spin ∘ h) u S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,m⟩
  · exact ⟨0, continuousOn_const, fun _ z => z.elim⟩
  let F (z : E × ℝ) := u ((1-z.2) • x + z.2 • z.1)
  have c : ContinuousOn F (S ×ˢ seg) :=
    ct.comp (by fun_prop) fun z h =>
      conv m h.1 (sub_nonneg.mpr h.2.2) h.2.1 (sub_add_cancel ..)
  simpa [F] using phaseChange_global c (q := u x) (by simp [F])

end

lemma winding_homotopy (o : Orientation.Field M) (n : CompactFraming M w) {F : M.X × ℝ → Circle}
    (ct : ContinuousOn F (TangleCategory.support w ×ˢ seg))
    (start : ∀ x ∈ TangleCategory.support w, F (x, 0) = u x)
    (finish : ∀ x ∈ TangleCategory.support w, F (x, 1) = u' x) :
    winding o w u = winding o w u' := by
  have cu : ContinuousOn u (TangleCategory.support w) :=
    (ct.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x m => ⟨m, seg_zero⟩)).congr (fun _ m => (start _ m).symm)
  let h x := phaseChange (fun t => F (x, t))
  have cq := PageFibration.spin_cont.comp_continuousOn (phaseChange_continuousOn ct)
  have eq : EqOn ((spin ∘ h) * u) u' (TangleCategory.support w) := by
    intro x m
    have c : ContinuousOn (fun t => F (x, t)) seg :=
      ct.comp (continuousOn_const.prodMk continuousOn_id) fun _ n => ⟨m, n⟩
    simp [h, phaseChange_spin c, start x m, finish x m]
  rw [← winding_congr o n (cq.mul cu) eq, winding_mul o n cq cu,
    winding_lift o n (phaseChange_continuousOn ct) (fun _ _ => rfl), zero_add]

/-- Gauge test is unchanged across a local edit. -/
lemma winding_edit (o : Orientation.Field M) (n : CompactFraming M w) (nv : CompactFraming M v)
    (cu : Continuous u)
    {D : Set M.X} (op : IsOpen D) (e : w =ᶠ[𝓝ˢ Dᶜ] v)
    {h} (ct : ContinuousOn h D) (spin_h : EqOn (spin ∘ h) u D) :
    winding o w u = winding o v u := by

  let S := {x | w =ᶠ[𝓝 x] v}
  have oS : IsOpen S := isOpen_iff_mem_nhds.mpr fun x m =>
    eventually_eventually_nhds.mpr m
  have sub : Sᶜ ⊆ D := compl_subset_comm.mp fun x m => nhds_le_nhdsSet m e
  have same : TangleCategory.support w \ Sᶜ = TangleCategory.support v \ Sᶜ := by
    ext x
    refine and_congr_left fun hx => ?_
    have eq : w =ᶠ[𝓝 x] v := not_not.mp hx
    simp [TangleCategory.support, eq.eq_of_nhds]
  have d :=
    excise (orientedCurve_isClosedCurve o n) (orientedCurve_isClosedCurve o nv) oS.isClosed_compl
    cu.continuousOn same
    (fun x m => ⟨rfl, orientedCurve_side o n m.1 (not_not.mp m.2)⟩)
    (L := h) (K := h)
    (mem_of_superset (op.mem_nhdsSet.mpr sub) fun x m mx =>
      (orientedCurve_isClosedCurve o n).hasSideLimits_continuousOn mx (op.continuousOn_iff.mp ct m |>.continuousWithinAt)
        (spin_h m))
    (fun x m => (orientedCurve_isClosedCurve o nv).hasSideLimits_continuousOn m.1
      (op.continuousOn_iff.mp ct (sub m.2) |>.continuousWithinAt)
      (spin_h (sub m.2)))
    (Eventually.of_forall fun _ _ => rfl)
  have zero {a : OrientedCurve M.X} (g : IsClosedCurve a) :
      ∑ᶠ x ∈ a.s ∩ Sᶜ, jump a h x = 0 :=
    (finsum_mem_congr rfl fun x m => g.jump_eq_zero_of_continuousAt m.1
      (op.continuousOn_iff.mp ct (sub m.2) |>.continuousWithinAt)).trans (by simp)
  rw [zero (orientedCurve_isClosedCurve o n), zero (orientedCurve_isClosedCurve o nv),
      sub_self] at d
  exact sub_eq_zero.mp d

end Disk.Writhe

end

end OAI.Geometry.ExoticSphere
