import OAI.Geometry.DifferentialTopology.Surgery.SurfaceLoops

/-!
Frame the entrance and paired exit curves of a surface. Adjust the normal framing along each torus
curve while controlling its sign.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}[TopologicalSpace X][SmoothRetract X]

namespace Surgery.PuncturedDisk
variable (C : PuncturedDisk)

def entrance : ComplexPlanePair→ C.Surface × ℂ := Prod.map C.planarChart id
/-- An exit chart along a torus curve. -/
def exitChart (p : DiskPatch) (r : TorusAxis) (a : UnitCircle→UnitCircle) :
    ComplexPlanePair→ C.Surface × ℂ :=
   Prod.map (C.torusChart p) id ∘ r.collarChart ∘ twistNormal a

variable {p : DiskPatch} (r : TorusAxis) {a : UnitCircle→UnitCircle}

lemma outlet_rootParam (p) (a) (v) :
    C.exitChart p r a (rootParam v) = (C.axisLoop p r v, 0) := by
 simp only [exitChart, comp_apply, show twistNormal a (rootParam v) =
     rootParam v from twistNormal_on_base .., r.collarChart_loop]
 rfl

def zeroSection : Set (C.Surface × ℂ) := C.surfaceRegion ×ˢ {0}

lemma isCompact_zeroSection : IsCompact C.zeroSection := C.isCompact_region.prod isCompact_singleton

lemma entrance_injectiveRegularOn :
    InjectiveRegularOn C.entrance (Surgery.zeroSection C.planarRegion) :=
 ((C.regular_planarChart.mono C.planarRegion_subset).prodMap (InjectiveRegularOn.id _))

lemma entrance_maps : MapsTo C.entrance (Surgery.zeroSection C.planarRegion) C.zeroSection :=
  fun _ i => ⟨C.maps_planarRegion i.1, i.2⟩

lemma entrance_on : MapsTo C.entrance rootCircle C.zeroSection := C.entrance_maps.mono_left
   (zeroSection_unitCircleSet ▸ zeroSection_mono C.planarRegion_side)

lemma entrance_rootCircle : InjectiveRegularOn C.entrance rootCircle :=
    C.entrance_injectiveRegularOn.mono (zeroSection_unitCircleSet ▸ zeroSection_mono
        C.planarRegion_side)

lemma injectiveRegularOn_exitChart (i : p ∈ C.patches) (s : ∀x, SmoothAt a x) :
   InjectiveRegularOn (C.exitChart p r a) rootCircle := by
 constructor
 · rintro _ ⟨v, rfl⟩
   exact ((regularAt_twistNormal s (z := rootParam v) (UnitSphere.coe_ne_zero _)).compWith
         ((twistNormal_on_base a v).symm ▸ r.regularAt_collarChart v)).compWith <|
     RegularAt.prodMap ((C.regular_torusChart i).regularAt _ (show (r.collarChart (twistNormal a (rootParam v))).1 ∈ OpenPuncturedTorus by
       rw[show twistNormal a (rootParam v) = rootParam v from twistNormal_on_base ..,
           r.collarChart_loop]
       exact puncturedTorus_sub (axes_sub (arc_axes ..)))) ((SmoothInverseAt.id _).regularAt)
 rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
 rw[C.outlet_rootParam, C.outlet_rootParam] at e
 exact congr_arg _ ((C.axisLoop_injectiveImmersionOn i r).inj trivial trivial
     (congr_arg Prod.fst e))

lemma outlet_mapsTo (i : p ∈ C.patches) : MapsTo (C.exitChart p r a) rootCircle C.zeroSection := by
 rintro _ ⟨x, rfl⟩
 rw[outlet_rootParam];exact ⟨(C.axes_in (C.axisLoop_axes i r x)).1, rfl⟩

lemma exitChart_on_base(p) (a) (x : ℂ) :
 C.exitChart p r a (x, 0) = (C.axisLoop p r (direction x), ↑(r.signed (1-‖x‖))) := by
 simp [exitChart, TorusAxis.collarChart, TorusAxis.loop, axisLoop]

end Surgery.PuncturedDisk

abbrev Surgery.PuncturedDisk.AxisIndex(C : PuncturedDisk) := (↥C.patches) × TorusAxis

/-- A disk with handles and a specified tubular germ. -/
structure Surgery.FramedSurface where
  base : PuncturedDisk
  chart : base.Surface × ℂ→ComplexPlanePair
  regular : InjectiveRegularOn chart base.zeroSection
  untwisted_root : Untwisted (chart ∘ base.entrance)
  twists : DiskPatch → TorusAxis → UnitCircle → UnitCircle
  smooth_twists : ∀p ∈ base.patches, ∀r x, SmoothAt (twists p r) x
  untwisted_exits : ∀p ∈ base.patches, ∀r, Untwisted (chart ∘ base.exitChart p r (twists p r))

namespace Surgery.FramedSurface
variable (t : FramedSurface)

abbrev AxisIndex := t.base.AxisIndex

def root : FramedLoop :=
  ⟨_, t.base.entrance_rootCircle.compWith t.regular t.base.entrance_on, t.untwisted_root⟩

def twist(i : t.AxisIndex) : UnitCircle→UnitCircle := t.twists i.1 i.2

def exit (i : t.AxisIndex) : FramedLoop :=
  ⟨_, (t.base.injectiveRegularOn_exitChart _ i.1.prop (t.smooth_twists _ i.1.prop i.2)).compWith
     t.regular (t.base.outlet_mapsTo _ i.1.prop), t.untwisted_exits _ i.1.prop i.2⟩

lemma root_eq : t.root.chart = t.chart ∘ t.base.entrance := rfl

lemma exit_eq(i : t.AxisIndex) :
    (t.exit i).chart = t.chart ∘ t.base.exitChart i.1 i.2 (t.twist i) := rfl

def embedding(x : t.base.Surface) : ComplexPlanePair := t.chart (x, 0)

def support : Set ComplexPlanePair := t.embedding '' t.base.surfaceRegion

def offRoot := t.support \ t.root.image

lemma support_eq : t.support = t.chart '' t.base.zeroSection := by
 ext
 refine ⟨?_, ?_⟩
 · rintro ⟨x, i, rfl⟩;exact ⟨(x, 0), ⟨i, rfl⟩, rfl⟩
 rintro ⟨⟨_, _⟩, ⟨i, rfl⟩, rfl⟩;exact ⟨_, i, rfl⟩

lemma injectiveImmersion : InjectiveImmersionOn t.embedding t.base.surfaceRegion := by
 have m : InjectiveImmersionOn (fun x => (x, (0 : ℂ))) t.base.surfaceRegion :=
   ⟨fun x _ => (show SmoothLeftInverseAt _ Prod.fst x from ⟨by fun_prop, by fun_prop, Eventually.of_forall fun _ => rfl⟩).immersionAt,
     fun _ _ _ _ e => congr_arg Prod.fst e⟩
 exact m.compWith t.regular.toInjectiveImmersionOn (fun _ i => ⟨i, rfl⟩)

lemma cont : ContinuousOn t.embedding t.base.surfaceRegion := t.injectiveImmersion.cont

lemma isCompact_support : IsCompact t.support :=
  t.base.isCompact_region.image_of_continuousOn t.cont

lemma maps : MapsTo t.embedding t.base.surfaceRegion t.support := fun _ w => mem_image_of_mem _ w

lemma circle_root : t.root.circle = t.embedding ∘ t.base.boundaryLoop := rfl

lemma circle_exit (i : t.AxisIndex) : (t.exit i).circle = t.embedding ∘ t.base.axisLoop i.1 i.2 :=
 funext fun _ => congrArg t.chart (t.base.outlet_rootParam ..)

lemma root_subset : t.root.image ⊆ t.support := by
 rw[support_eq, FramedLoop.image, root_eq, image_comp]
 exact image_mono (image_subset_iff.mpr t.base.entrance_on)

lemma boundary_image : t.embedding '' t.base.boundary = t.root.image := by
 rw[t.root.image_eq_range, circle_root, range_comp]
 simp only [PuncturedDisk.boundary, PuncturedDisk.boundaryLoop, circleRestriction, range_comp,
     Subtype.range_val]
 rfl

lemma offRoot_eq : t.offRoot = t.embedding '' t.base.interior := by
 change _ \ _ = _ '' (t.base.surfaceRegion \ t.base.boundary)
 rw[←boundary_image, t.injectiveImmersion.inj.image_sdiff_subset t.base.Boundary_F]
 rfl

lemma exit_subset (i : t.AxisIndex) : (t.exit i).image ⊆ t.offRoot := by
 rw[offRoot_eq, (t.exit i).image_eq_range, circle_exit, range_comp]
 exact image_mono (range_subset_iff.mpr fun _ => t.base.axes_in
     (t.base.axisLoop_axes i.1.prop i.2 _))

lemma support_eq_union : t.support = t.offRoot∪t.root.image :=
  sdiff_union_of_subset t.root_subset |>.symm

end Surgery.FramedSurface

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def Surgery.upperArc := circleParam '' Ioo (1/8 : ℝ) (3/8)

lemma Surgery.isOpen_upperArc : IsOpen upperArc := by
 unfold upperArc
 exact isOpen_iff_mem_nhds.mpr (by rintro _ ⟨x, m, rfl⟩;exact (regularAt_circleParam x).image_mem_nhds (isOpen_Ioo.mem_nhds m))

lemma Surgery.upperArc_nonempty : upperArc.Nonempty :=
  (nonempty_Ioo.mpr (by norm_num : (1 : ℝ)/8 < 3/8)).image _

lemma Surgery.one_notMem_upperArc : 1 ∉ upperArc := by
 rintro ⟨x, ⟨h, k⟩, e⟩
 exact circleParam_inner_ne ⟨by linarith, by linarith⟩ e

namespace Surgery.TorusAxis
variable(r:TorusAxis)
def projection : TwoTorus→UnitCircle := Prod.fst ∘ r.permute

@[simp] lemma projection_loop (x) : r.projection (r.loop x) = x := by simp[projection, loop]

lemma projection_alt {s : TorusAxis} (d : r ≠ s) (x) : r.projection (s.loop x) = 1 := by
  cases r<;>cases s<;>simp_all[projection]

lemma projection_off {x : ℂ} (h : ‖x‖ ≤ 2) : r.projection (torusPatch x) ∉ upperArc := by
 rintro ⟨x', i, h'⟩
 have aux {z}(u : z ∈ Icc ((7 : ℝ)/16) (9/16))(v : circleParam x' = circleParam z) : False := by
   have e: z=x':=(circleParam_eq_of_close (show |z-x'|<1 from abs_lt.mpr
      ⟨by linarith [i.2,u.1],by linarith[i.1,u.2]⟩)).mp v.symm
   linarith [u.1, i.2]
 cases r
 · exact aux (middle_cylinderInclusion h).1 h'
 exact aux (middle_cylinderInclusion h).2 h'

@[fun_prop] lemma smoothAt_projection(x) : SmoothAt r.projection x := by unfold projection;fun_prop

end Surgery.TorusAxis

variable {X Y Z : Type}[TopologicalSpace X][SmoothRetract X][TopologicalSpace Y][SmoothRetract Y]
 [TopologicalSpace Z][SmoothRetract Z]

lemma SmoothAt.of_comp_regular {f : X→Y} {g : Y→Z} {x}
    (a : SmoothAt (g∘f) x)(b : RegularAt f x) : SmoothAt g (f x) := by
   obtain ⟨p, h⟩ := b.smoothInverseAt
   exact ((show SmoothAt (g∘f) (p (f x)) by rwa [h.left_apply]) |> h.smooth_inverse.compWith).congr
     (h.right.mono fun y i => congrArg g i.symm)

namespace Surgery.PuncturedDisk
variable (C : PuncturedDisk) {p : DiskPatch}

open Classical in
lemma modify_near_axis (i : p ∈ C.patches) (r : TorusAxis)
  {f : UnitCircle→UnitCircle}(a : ∀u, SmoothAt f u)(s : f=ᶠ[𝓝ˢ upperArcᶜ] (fun _ => 1)) :
 ∃h : C.Surface→UnitCircle, (∀v, SmoothAt h v)
     ∧ h ∘ C.axisLoop p r = f
     ∧ (∀v, v ∈ C.openSpherePart→ h =ᶠ[𝓝 (C.sphereChart v)] (fun _ => 1))
     ∧ ∀q ∈ C.patches, ∀u, (p ≠ q ∨ r ≠ u) → ∀x, h =ᶠ[𝓝 (C.axisLoop q u x)] (fun _ => 1) := by
 let h :=
   (C.torusChart p '' OpenPuncturedTorus).piecewise (f ∘ r.projection ∘
       invFunOn (C.torusChart p) OpenPuncturedTorus) (fun _ => 1)
 have whisk {t}(u : t ∈ OpenPuncturedTorus) : h (C.torusChart p t) = f (r.projection t) := by
    simp only [h, Set.piecewise_eq_of_mem _ _ _
       (mem_image_of_mem _ u), comp_apply, (C.regular_torusChart i).inj.leftInvOn_invFunOn u]

 have start (v : SphereModel) (d : v ∈ C.openSpherePart) : h (C.sphereChart v) = 1 := by
    by_cases e : C.sphereChart v ∈ C.torusChart p '' OpenPuncturedTorus
    · obtain ⟨t, b, l⟩ := e
      obtain ⟨x, z, _, rfl⟩ := (C.attach i d b).mp l.symm
      rw[←l, whisk b]
      exact s.self_of_nhdsSet (r.projection_off (closedOverlapAnnulus_inversion z).2)
    exact ite_eq_right e
 have beside {q : DiskPatch}(j : q ∈ C.patches)(n : p ≠ q){t}(u : t ∈ OpenPuncturedTorus) :
     h (C.torusChart q t) = 1 :=
    ite_eq_right (by rintro ⟨_, v, e⟩;exact n (C.torusChart_eq i j v u e).1)
 have F(v) (d : v ∈ C.openSpherePart) : h =ᶠ[𝓝 (C.sphereChart v)] (fun _ => 1) :=
    mem_of_superset ((C.regular_sphereChart.image C.open_OpenSpherePart).mem_nhds (mem_image_of_mem _ d))
      (by rintro _ ⟨_, m, rfl⟩; exact start _ m)
 have B{q : DiskPatch}(j : q ∈ C.patches)(n : p ≠ q){t}(u : t ∈ OpenPuncturedTorus) :
     h =ᶠ[𝓝 (C.torusChart q t)] (fun _ => 1) :=
    mem_of_superset (((C.regular_torusChart j).image open_OpenPuncturedTorus).mem_nhds (mem_image_of_mem _ u))
      (by rintro _ ⟨_, m, rfl⟩;exact beside j n m)
 refine ⟨h, ?_, ?_, F, ?_⟩

 · intro x
   rcases C.cover x with ⟨_,d,rfl⟩|⟨q,j,u,b,rfl⟩
   · exact (SmoothAt.away _ (1 : UnitCircle)).congr (F _ d)
   rcases eq_or_ne p q with rfl|n
   · exact SmoothAt.of_comp_regular (g := h)
         (((r.smoothAt_projection _).compWith (a _)).congr ((open_OpenPuncturedTorus.eventually_mem b).mono fun _ d =>
           (whisk d))) ((C.regular_torusChart i).regularAt u b)
   exact (SmoothAt.away _ (1 : UnitCircle)).congr (B j n b)
 · exact funext (fun x => (whisk (puncturedTorus_sub (axes_sub (arc_axes r x)))).trans
      (congr_arg f (r.projection_loop x)))
 intro q j u e x
 let d := puncturedTorus_sub (axes_sub (arc_axes u x))
 rcases eq_or_ne p q with rfl|n
 · let z := (C.regular_torusChart i).regularAt _ d
   let T := r.projection_alt (e.resolve_left (not_not.mpr rfl)) x
   refine mem_of_superset (z.image_mem_nhds (open_OpenPuncturedTorus.eventually_mem d |>.and
           ((r.smoothAt_projection _).cont.eventually
             (s.filter_mono (nhds_le_nhdsSet (T.symm ▸ one_notMem_upperArc))))))
       ?_
   rintro _ ⟨v, h, rfl⟩
   exact (whisk h.1).trans h.2
 exact B j n d

end Surgery.PuncturedDisk

namespace Surgery.TorusAxis
variable (r : TorusAxis)

def annulusChart(z : ℂ) : TwoTorus := r.permute (direction z, circleParam (‖z‖-1))

lemma annulusChart_loop (x : UnitCircle) : r.annulusChart x.val = r.loop x := by
  simp [annulusChart, direction_at, loop]

lemma regularAt_annulusChart(v : UnitCircle) : RegularAt r.annulusChart v.val := by
 let g := fun t : ℝ => circleParam (t-1)
 have a := ((smoothInverseAt_ofPolar (q := (direction v.val,‖v.val‖)) (by simp)).flip.regularAt)
 have w : ofPolar (direction v.val,‖v.val‖) = v.val := scale_direction _
 have u y : RegularAt g y :=
   (RegularAt.of_invertible (f := fun t : ℝ => t-1) (x := y) (by fun_prop)
      (by have h:ambientDeriv (fun t:ℝ=>t-1) y=1:= by
              ext; simp [ambientDerivProc, tangentProj_euclidean]
          rw[h];exact invertible_one _)).compWith (regularAt_circleParam _)
 exact ((w ▸ a).compWith (RegularAt.prodMap (RegularAt.id _) (u _))).compWith
   (r.smoothInverseAt _).regularAt

end Surgery.TorusAxis

def Surgery.PuncturedDisk.axisChart(C : PuncturedDisk) (i : C.AxisIndex) : ℂ→C.Surface :=
  C.torusChart i.1 ∘ i.2.annulusChart

lemma Surgery.PuncturedDisk.regularAt_trim(C : PuncturedDisk) (i : C.AxisIndex) (v : UnitCircle) :
    RegularAt (C.axisChart i) v.val :=
 (Surgery.TorusAxis.regularAt_annulusChart i.2 v).compWith ((C.regular_torusChart i.1.prop).regularAt _ <| by
    rw[Surgery.TorusAxis.annulusChart_loop];exact puncturedTorus_sub (axes_sub (arc_axes ..)))

lemma Surgery.reframe_path {f : X × ℂ→ComplexPlanePair} {w : ℂ→X}
    {a : ComplexPlanePair→X × ℂ}
    {M : X→ ℂ→L[ℝ] ℂ}{x : UnitCircle}
    (v : RegularAt w x.val)
    (k : SmoothAt f (w x.val, 0))
    (m : SmoothAt a (rootParam x))
    (e : a (rootParam x) = (w x.val, 0))
    (d : SmoothAt M (w x.val)) :
  ambientDeriv (reframe f M ∘ a) (rootParam x) =
   ambientDeriv (f ∘ Prod.map w id) (rootParam x) ∘L
     (1 : ℂ→L[ℝ] ℂ).prodMap (M (w x.val)) ∘L
      inverseDeriv (Prod.map w (id : ℂ→ℂ)) (rootParam x) ∘L ambientDeriv a (rootParam x) := by
 let g := Prod.map w (id : ℂ→ℂ)
 have u : RegularAt g (rootParam x) := v.prodMap (RegularAt.id _)
 let S := fun z : ComplexPlanePair => (z.1, M (w z.1) z.2)
 have s:SmoothAt S (rootParam x):=by unfold S; unfold rootParam; have :=v.smoothAt;fun_prop
 have t : SmoothAt (reframe f M) (g (rootParam x)) := by
   change SmoothAt (reframe f M) (w x.val, 0)
   have y: SmoothAt f (w x.val,M (w x.val) 0):=by simpa
   unfold reframe; fun_prop
 have z : S (rootParam x) = rootParam x := Prod.ext rfl (map_zero _)

 have y : ambientDeriv S (rootParam x) = (1 : ℂ→L[ℝ] ℂ).prodMap (M (w x.val)) := by
    apply ContinuousLinearMap.ext
    intro o
    have n := v.smoothAt
    unfold S rootParam
    simp [ambientDerivProc, tangentProj_euclidean];rfl
 have l := ambientDeriv_comp s (show SmoothAt (f ∘ g) (S (rootParam x)) by rw[z];exact u.smoothAt.compWith k)
 rw[z, y, show (f∘g) ∘ S = reframe f M ∘ g from rfl, ambientDeriv_comp u.smoothAt t] at l
 change a (rootParam x) = g (rootParam x) at e
 rw[ambientDeriv_comp m (e.symm ▸ t), e]
 apply ContinuousLinearMap.ext
 intro b
 let p := ambientDeriv a (rootParam x) b
 have h : tangentProj (g (rootParam x)) p = p := e ▸ m.tangentProj_deriv b
 have i := DFunLike.congr_fun l (inverseDeriv g (rootParam x) p)
 rw[ContinuousLinearMap.comp_apply, u.inv_right, h] at i
 exact i

lemma Surgery.PuncturedDisk.adjust_one_axis (C : PuncturedDisk)
   {j : C.Surface × ℂ→ComplexPlanePair}(k : InjectiveRegularOn j C.zeroSection)
   (i : C.AxisIndex) :
   ∃h : C.Surface→UnitCircle, (∀v, SmoothAt h v)
     ∧ Untwisted (reframe j (rotation ∘ h) ∘ C.exitChart i.1.val i.2 1)
     ∧ (∀v, v ∈ C.openSpherePart→ h =ᶠ[𝓝 (C.sphereChart v)] (fun _ => 1))
     ∧ (∀q : C.AxisIndex, q ≠ i→∀x, h =ᶠ[𝓝 (C.axisLoop q.1 q.2 x)] (fun _ => 1)) := by
 let g := Prod.map (C.axisChart i) (id : ℂ→ℂ)
 let a := C.exitChart i.1.val i.2 1
 have b (x) : RegularAt g (rootParam x) := (C.regularAt_trim i x).prodMap (RegularAt.id _)
 have d (x) : a (rootParam x) = g (rootParam x) := by
   rw[show a _ = _ from C.outlet_rootParam ..]
   simp only [g, rootParam, Prod.map, Surgery.PuncturedDisk.axisChart, comp_apply,
       Surgery.TorusAxis.annulusChart_loop]
   rfl
 have u (x) : RegularAt a (rootParam x) := (C.injectiveRegularOn_exitChart _ i.1.prop
     (show ∀v : UnitCircle, SmoothAt (1 : UnitCircle→UnitCircle) v from fun _ => .away ..)).regularAt _ (rootParam_rootCircle x)

 have n (x) : RegularAt j (g (rootParam x)) := k.regularAt _ ((d x) ▸
    C.outlet_mapsTo i.2 i.1.prop (a := 1) (rootParam_rootCircle x))

 let B(x) := ambientDeriv (j∘g) (rootParam x)
 let D(x) := inverseDeriv g (rootParam x) ∘L ambientDeriv a (rootParam x)
 obtain ⟨f, o, w, m⟩ := homotopy_normalRotation (B := B) (C := D) isOpen_upperArc upperArc_nonempty
    (continuous_iff_continuousAt.mpr fun x =>
      ((b x).compWith (n x)).smoothAt.ambientDeriv.cont.comp cont_rootParam.continuousAt)
    (continuous_iff_continuousAt.mpr fun x =>
      (((b x).smoothAt_inverseDeriv).cont.comp cont_rootParam.continuousAt).clm_comp
       ((u x).smoothAt.ambientDeriv.cont.comp cont_rootParam.continuousAt))
    (fun x => ((b x).compWith (n x)).invertible)
    (fun x => (b x).emb.invertible_changeBasis ((d x) ▸ (u x).emb))
 obtain ⟨h, l, v, J, I⟩ := C.modify_near_axis i.1.prop i.2 o w
 refine ⟨h, l, ?_, J, fun q e => I _ q.1.prop q.2 (or_iff_not_imp_left.mpr
    fun k r=>e (Prod.ext (Subtype.ext <| not_not.mp k).symm r.symm))⟩
 unfold Untwisted
 convert m using 1

 funext x
 rw [comp_apply, reframe_path (M := rotation ∘ h) (C.regularAt_trim i x) (n x).smoothAt
     (u x).smoothAt (d x)
      ((l _).compWith (rotation_smoothAt _)), ←v]
 rw[comp_apply, axisChart, comp_apply, Surgery.TorusAxis.annulusChart_loop]
 rfl

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace PuncturedDisk
variable (C : PuncturedDisk)
 {j t : C.Surface × ℂ→ComplexPlanePair}

lemma relative_exits (i : C.AxisIndex) {a : UnitCircle→UnitCircle}
   (s : ∀x, SmoothAt a x)
   (e : ∀x, j=ᶠ[𝓝 (C.axisLoop i.1 i.2 x, 0)] t) :
   AgreesNearCircle (j ∘ C.exitChart i.1 i.2 a) (t ∘ C.exitChart i.1 i.2 a) := by
 apply mem_nhdsSet_iff_forall.mpr
 rintro _ ⟨x, rfl⟩
 let m : InjectiveRegularOn _ _ := C.injectiveRegularOn_exitChart i.2 i.1.prop s
 exact EventuallyEq.comp_tendsto ((C.outlet_rootParam i.2 i.1 a x).symm ▸ e x)
    (m.regularAt _ (rootParam_rootCircle x)).smoothAt.cont

structure AdjustedFraming
   (j t : C.Surface × ℂ→ComplexPlanePair)
   (A : Set C.AxisIndex) : Prop where
   regular : InjectiveRegularOn t C.zeroSection
   agrees : EqOn j t C.zeroSection
   untwisted : ∀i ∈ A, Untwisted (t ∘ C.exitChart i.1 i.2 1)
   entrance : AgreesNearCircle (j∘C.entrance) (t∘C.entrance)
   rel : ∀i : C.AxisIndex, i ∉ A → ∀x, j=ᶠ[𝓝 (C.axisLoop i.1 i.2 x, 0)] t

variable {t' : C.Surface × ℂ→ComplexPlanePair} {A B : Set C.AxisIndex}

lemma AdjustedFraming.add (p : C.AdjustedFraming j t A) (b : C.AdjustedFraming t t' B) :
 C.AdjustedFraming j t' (A∪B) := by

 refine ⟨b.regular, p.agrees.trans b.agrees, ?_, p.entrance.chain b.entrance,
  fun i w x => (p.rel _ (mt Or.inl w) x).trans (b.rel _ (mt Or.inr w) x)⟩
 intro i w
 by_cases h : i ∈ B
 · exact b.untwisted i h
 exact (p.untwisted i (w.resolve_right h)).congr
   (C.relative_exits i (a := 1) (fun _ => SmoothAt.away ..) (b.rel i h))

lemma adjust_single_framing (k : InjectiveRegularOn j C.zeroSection) (i : C.AxisIndex) :
    ∃t, C.AdjustedFraming j t {i} := by
 obtain ⟨h, a, v, w, m⟩ := C.adjust_one_axis k i
 let t := reframe j (rotation∘h)
 have e : EqOn j t C.zeroSection := by
    rintro ⟨x, z⟩ ⟨u, rfl⟩;simp[t]
 have r {v} : h =ᶠ[𝓝 v] (fun _ => 1)→ j=ᶠ[𝓝 (v, (0 : ℂ))]t := by
   intro g
   filter_upwards [g.comp_tendsto continuousAt_fst] with z h
   simp only[comp_apply] at h
   simp [t, reframe, h]

 refine ⟨t, ⟨?_, k.inj.congr e⟩,
     e, by simpa using v, mem_nhdsSet_iff_forall.mpr ?_, fun i n x => r (m i n x)⟩
 · rintro ⟨x, _⟩ ⟨u, rfl⟩
   exact (ThickeningAt.reframe ⟨k.regularAt _ (show (x, 0) ∈ C.zeroSection from ⟨u, rfl⟩),
           Eventually.of_forall fun _ => rfl⟩
        ((a x).compWith (rotation_smoothAt _)) (invertible_rotation _)).regularAt
 rintro _ ⟨x, rfl⟩
 exact EventuallyEq.comp_tendsto (r (w _
      (C.mem_openSpherePart_iff.mpr (C.planarRegion_subset (C.planarRegion_side x.prop)))))
      (C.entrance_rootCircle.regularAt _ (rootParam_rootCircle x)).smoothAt.cont

lemma adjust_framings (k : InjectiveRegularOn j C.zeroSection) (A : Set C.AxisIndex) :
 ∃ t, C.AdjustedFraming j t A := by
 induction A, Set.toFinite A using Set.Finite.induction_on with
 | empty =>
   exact ⟨j, k, eqOn_refl .., by simp, AgreesNearCircle.rfl, fun _ _ _ => EventuallyEq.rfl⟩
 | @insert i A _ _ q =>
   obtain ⟨t, p⟩ := q
   obtain ⟨u, b⟩ := C.adjust_single_framing p.regular i
   rw[←singleton_union, union_comm]
   exact ⟨_, AdjustedFraming.add _ p b⟩

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery
