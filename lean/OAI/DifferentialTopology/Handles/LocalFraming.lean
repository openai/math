module

public import OAI.DifferentialTopology.Handles.FramedSurface

/-! Local changes of the normal frame with prescribed support. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def quarterTurnArc := circleParam '' Ioo (1/8 : ℝ) (3/8)
lemma isOpen_quarterTurnArc : IsOpen quarterTurnArc := by
 unfold quarterTurnArc
 exact isOpen_iff_mem_nhds.mpr (by rintro _ ⟨x, m, rfl⟩; exact (localDiffeoAt_circleParam x).image_mem_nhds (isOpen_Ioo.mem_nhds m))
lemma quarterTurnArc_nonempty : quarterTurnArc.Nonempty :=
    (nonempty_Ioo.mpr (by norm_num : (1 : ℝ)/8<3/8)).image _
lemma one_not_mem_quarterTurnArc : 1 ∉ quarterTurnArc := by
 rintro ⟨x, ⟨h, k⟩, e⟩
 exact circleParam_ne_one_of_interior ⟨by linarith, by linarith⟩ e

namespace TorusFactor
variable (r : TorusFactor)
def project : twoTorus → unitCircle := Prod.fst ∘ r.permute
@[simp] lemma project_coordinateCircle (x) : r.project (r.coordinateCircle x) = x := by simp[project, coordinateCircle]
lemma project_alt {s : TorusFactor} (d : r ≠ s) (x) : r.project
    (s.coordinateCircle x) = 1 := by cases r<;>cases s<;>simp_all[project]

lemma disk_projection_avoids_arc {x : ℂ} (h :‖x‖ ≤ 2) : r.project
    (diskInTorus x) ∉ quarterTurnArc := by
 rintro ⟨x', i, h'⟩
 have aux {z} (u : z ∈ Icc ((7 : ℝ)/16) (9/16)) (v : circleParam x'= circleParam z) : False := by
   have e : z = x' := (circleParam_eq_of_close (show |z-x'|<1 from abs_lt.mpr
      ⟨by linarith [i.2, u.1], by linarith[i.1, u.2]⟩)).mp v.symm
   linarith [u.1, i.2]
 cases r
 · exact aux (punctureDisk_coordinate_bounds h).1 h'
 exact aux (punctureDisk_coordinate_bounds h).2 h'

@[fun_prop] lemma smoothAt_project (x) : SmoothAt r.project x := by unfold project; fun_prop
end TorusFactor

variable {X Y Z : Type}[TopologicalSpace X][SmoothRetract X][TopologicalSpace Y][SmoothRetract Y]
 [TopologicalSpace Z][SmoothRetract Z]
lemma _root_.OAI.DifferentialTopology.SmoothAt.smoothAt_of_comp_localDiffeoAt {f : X → Y}
    {g : Y → Z} {x}
    (a : SmoothAt (g ∘ f) x) (b : LocalDiffeoAt f x) : SmoothAt g (f x) := by
   obtain ⟨p, h⟩ := b.inverseGerms
   exact ((show SmoothAt (g ∘ f) (p (f x)) by rwa [h.leftInverse_apply]) |> h.inverseSmoothAt.thenComp).congrOfEqOnNhd
     (h.rightInverseNear.mono fun y i => congrArg g i.symm)

namespace HandleSites
variable (C : HandleSites) {p : ScaledDisk}

open Classical in
lemma extend_circle_map_from_generator (i : p ∈ C.sites) (r : TorusFactor)
  {f:unitCircle→unitCircle}(a:∀u,SmoothAt f u)(s:f=ᶠ[𝓝ˢ quarterTurnArcᶜ] (fun _=>1)):
 ∃ h : C.ambientSurface → unitCircle, (∀ v, SmoothAt h v)
      ∧ h ∘ C.generatingCircle p r = f
     ∧ (∀v,v∈C.sphereChartSource→ h =ᶠ[𝓝 (C.sphereInclusion v)] (fun _=>1))
     ∧ ∀q∈C.sites,∀u,(p≠q ∨ r≠u) → ∀x,h =ᶠ[𝓝 (C.generatingCircle q u x)] (fun _=>1):=by
 let h := (C.torusInclusion p '' torusChartSource).piecewise (f ∘ r.project ∘ invFunOn (C.torusInclusion p) torusChartSource) (fun _ => 1)
 have whisk {t} (u : t ∈ torusChartSource) : h (C.torusInclusion p t) = f (r.project t) := by
    simp only [h, Set.piecewise_eq_of_mem _ _ _
       (mem_image_of_mem _ u), comp_apply, (C.diffeoOn_torusInclusion i).injOn.leftInvOn_invFunOn u]

 have start (v : modelSphere) (d : v ∈ C.sphereChartSource) : h (C.sphereInclusion v) = 1 := by
    by_cases e : C.sphereInclusion v ∈ C.torusInclusion p '' torusChartSource
    · obtain ⟨t, b, l⟩ := e
      obtain ⟨x, z, _, rfl⟩ := (C.sphere_eq_torus_iff i d b).mp l.symm
      rw[←l, whisk b]
      exact s.self_of_nhdsSet (r.disk_projection_avoids_arc (inversion_mem_closedSeamAnnulus z).2)
    exact ite_eq_right e
 have beside {q : ScaledDisk} (j : q ∈ C.sites) (n : p ≠ q) {t} (u : t ∈ torusChartSource) : h (C.torusInclusion q t) = 1 :=
    ite_eq_right (by rintro ⟨_, v, e⟩; exact n (C.torusInclusion_eq i j v u e).1)
 have F(v) (d:v∈C.sphereChartSource): h =ᶠ[𝓝 (C.sphereInclusion v)] (fun _=>1):=
    mem_of_superset ((C.diffeoOn_sphereInclusion.image C.open_sphereChartSource).mem_nhds (mem_image_of_mem _ d))
      (by rintro _ ⟨_, m, rfl⟩; exact start _ m)
 have B {q : ScaledDisk} (j : q ∈ C.sites) (n : p ≠ q) {t} (u : t ∈ torusChartSource) :
     h =ᶠ[𝓝 (C.torusInclusion q t)] (fun _=>1):=
    mem_of_superset (((C.diffeoOn_torusInclusion j).image open_torusChartSource).mem_nhds (mem_image_of_mem _ u))
      (by rintro _ ⟨_, m, rfl⟩; exact beside j n m)
 refine ⟨h,?_,?_, F,?_⟩

 · intro x
   rcases C.charts_cover x with ⟨_, d, rfl⟩|⟨q, j, u, b, rfl⟩
   · exact (SmoothAt.const _ (1 : unitCircle)).congrOfEqOnNhd (F _ d)
   rcases eq_or_ne p q with rfl|n
   · exact SmoothAt.smoothAt_of_comp_localDiffeoAt (g := h)
         (((r.smoothAt_project _).thenComp (a _)).congrOfEqOnNhd ((open_torusChartSource.eventually_mem b).mono fun _ d =>
           (whisk d))) ((C.diffeoOn_torusInclusion i).localDiffeoAt u b)
   exact (SmoothAt.const _ (1 : unitCircle)).congrOfEqOnNhd (B j n b)
 · exact funext (fun x => (whisk (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes r x)))).trans
      (congr_arg f (r.project_coordinateCircle x)))
 intro q j u e x
 let d := puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes u x))
 rcases eq_or_ne p q with rfl|n
 · let z := (C.diffeoOn_torusInclusion i).localDiffeoAt _ d
   let T := r.project_alt (e.resolve_left (not_not.mpr rfl)) x
   refine mem_of_superset (z.image_mem_nhds (open_torusChartSource.eventually_mem d |>.and
           ((r.smoothAt_project _).continuousAt.eventually
             (s.filter_mono (nhds_le_nhdsSet (T.symm ▸ one_not_mem_quarterTurnArc))))))
       ?_
   rintro _ ⟨v, h, rfl⟩
   exact (whisk h.1).trans h.2
 exact B j n d
end HandleSites

namespace TorusFactor
variable (r : TorusFactor)
def annulusChart (z : ℂ) : twoTorus := r.permute (radialDirection z, circleParam (‖z‖-1))
lemma annulusChart_coordinateCircle (x : unitCircle) :
    r.annulusChart x.val = r.coordinateCircle x := by simp [annulusChart, radialDirection_at, coordinateCircle]
lemma localDiffeoAt_annulusChart (v : unitCircle) : LocalDiffeoAt r.annulusChart v.val := by
 let g := fun t : ℝ => circleParam (t-1)
 have a := ((inverseGerms_fromPolar (q := (radialDirection v.val,‖v.val‖)) (by simp)).flip.localDiffeoAt)
 have w : fromPolar (radialDirection v.val,‖v.val‖) = v.val := scale_radialDirection _
 have u y : LocalDiffeoAt g y :=
   (LocalDiffeoAt.of_iso (f := fun t : ℝ => t-1) (x := y) (by fun_prop)
      (by have h : differential (fun t : ℝ => t-1) y = 1 := by
              ext; simp [differentialProc, tangentProjection_eq_id]
          rw[h]; exact iso_one _)).join (localDiffeoAt_circleParam _)
 exact ((w ▸ a).join (LocalDiffeoAt.prodMap (LocalDiffeoAt.id _) (u _))).join (r.inverseGerms _).localDiffeoAt
end TorusFactor

def HandleSites.handleAnnulus (C : HandleSites) (i : C.Outlet) : ℂ → C.ambientSurface :=
    C.torusInclusion i.1 ∘ i.2.annulusChart

lemma HandleSites.localDiffeoAt_handleAnnulus (C : HandleSites) (i : C.Outlet)
    (v : unitCircle) : LocalDiffeoAt (C.handleAnnulus i) v.val :=
 (TorusFactor.localDiffeoAt_annulusChart i.2 v).join ((C.diffeoOn_torusInclusion i.1.prop).localDiffeoAt _ <| by
    rw[TorusFactor.annulusChart_coordinateCircle]; exact puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes ..)))

lemma differential_twisted_outlet {f : X × ℂ → complexTwoSpace} {w : ℂ → X}
    {a : complexTwoSpace → X × ℂ}
    {M:X→ ℂ→L[ℝ] ℂ}{x:unitCircle}
    (v : LocalDiffeoAt w x.val)
    (k : SmoothAt f (w x.val, 0))
    (m : SmoothAt a (circleInPlane x))
    (e : a (circleInPlane x) = (w x.val, 0))
    (d : SmoothAt M (w x.val)) :
  differential (changeNormalFrame f M ∘ a) (circleInPlane x) =
   differential (f ∘ Prod.map w id) (circleInPlane x) ∘L
     (1:ℂ→L[ℝ] ℂ).prodMap (M (w x.val)) ∘L
      inverseDifferential (Prod.map w (id : ℂ→ℂ)) (circleInPlane x) ∘L differential a (circleInPlane x):=by
 let g := Prod.map w (id : ℂ → ℂ)
 have u : LocalDiffeoAt g (circleInPlane x) := v.prodMap (LocalDiffeoAt.id _)
 let S := fun z : complexTwoSpace => (z.1, M (w z.1) z.2)
 have s : SmoothAt S (circleInPlane x) := by unfold S; unfold circleInPlane; have := v.smoothAt; fun_prop
 have t : SmoothAt (changeNormalFrame f M) (g (circleInPlane x)) := by
   change SmoothAt (changeNormalFrame f M) (w x.val, 0)
   have y : SmoothAt f (w x.val, M (w x.val) 0) := by simpa
   unfold changeNormalFrame; fun_prop
 have z : S (circleInPlane x) = circleInPlane x := Prod.ext rfl (map_zero _)

 have y:differential S (circleInPlane x)=(1:ℂ→L[ℝ] ℂ).prodMap (M (w x.val)):=by
    apply ContinuousLinearMap.ext
    intro o
    have n := v.smoothAt
    unfold S circleInPlane
    simp [differentialProc, tangentProjection_eq_id]; rfl
 have l := differential_comp s (show SmoothAt (f ∘ g) (S (circleInPlane x)) by rw[z]; exact u.smoothAt.thenComp k)
 rw[z, y, show (f ∘ g) ∘ S = changeNormalFrame f M ∘ g from rfl, differential_comp u.smoothAt t] at l
 change a (circleInPlane x) = g (circleInPlane x) at e
 rw[differential_comp m (e.symm ▸ t), e]
 apply ContinuousLinearMap.ext
 intro b
 let p := differential a (circleInPlane x) b
 have h : tangentProjection (g (circleInPlane x)) p = p := e ▸ m.project_differential b
 have i := DFunLike.congr_fun l (inverseDifferential g (circleInPlane x) p)
 rw[ContinuousLinearMap.comp_apply, u.inv_right, h] at i
 exact i

lemma HandleSites.adjust_framing_at_generator (C : HandleSites)
   {j : C.ambientSurface × ℂ → complexTwoSpace} (k : DiffeoOn j C.zeroSection)
   (i : C.Outlet) :
   ∃ h : C.ambientSurface → unitCircle, (∀ v, SmoothAt h v)
      ∧ HasNullFrameLoop (changeNormalFrame j (planeRotation ∘ h) ∘ C.outletChart i.1.val i.2 1)
     ∧ (∀v,v∈C.sphereChartSource→ h =ᶠ[𝓝 (C.sphereInclusion v)] (fun _=>1))
     ∧ (∀q:C.Outlet,q≠i→∀x,h =ᶠ[𝓝 (C.generatingCircle q.1 q.2 x)] (fun _=>1)):=by
 let g := Prod.map (C.handleAnnulus i) (id : ℂ → ℂ)
 let a := C.outletChart i.1.val i.2 1
 have b (x) : LocalDiffeoAt g (circleInPlane x) := (C.localDiffeoAt_handleAnnulus i x).prodMap (LocalDiffeoAt.id _)
 have d (x) : a (circleInPlane x) = g (circleInPlane x) := by
   rw[show a _ = _ from C.outletChart_on_circle ..]
   simp only [g, circleInPlane, Prod.map, HandleSites.handleAnnulus, comp_apply, TorusFactor.annulusChart_coordinateCircle]
   rfl
 have u (x) : LocalDiffeoAt a (circleInPlane x) := (C.outletChart_diffeoOn _ i.1.prop
     (show ∀ v : unitCircle, SmoothAt (1 : unitCircle → unitCircle) v from fun _ =>.const ..)).localDiffeoAt _ (circleInPlane_attachingCircle x)

 have n (x) : LocalDiffeoAt j (g (circleInPlane x)) := k.localDiffeoAt _ ((d x) ▸
    C.outletChart_maps i.2 i.1.prop (a := 1) (circleInPlane_attachingCircle x))

 let B (x) := differential (j ∘ g) (circleInPlane x)
 let D(x):=inverseDifferential g (circleInPlane x) ∘L differential a (circleInPlane x)
 obtain ⟨f, o, w, m⟩ := nullhomotopic_conjugated_rotation (B := B) (C := D) isOpen_quarterTurnArc quarterTurnArc_nonempty
    (continuous_iff_continuousAt.mpr fun x =>
      ((b x).join (n x)).smoothAt.differential_smooth.continuousAt.comp continuous_circleInPlane.continuousAt)
    (continuous_iff_continuousAt.mpr fun x =>
      (((b x).smoothAt_inverseDifferential).continuousAt.comp continuous_circleInPlane.continuousAt).clm_comp
       ((u x).smoothAt.differential_smooth.continuousAt.comp continuous_circleInPlane.continuousAt))
    (fun x => ((b x).join (n x)).iso)
    (fun x => (b x).emb.link ((d x) ▸ (u x).emb))
 obtain ⟨h, l, v, J, I⟩ := C.extend_circle_map_from_generator i.1.prop i.2 o w
 refine ⟨h, l,?_, J, fun q e => I _ q.1.prop q.2 (or_iff_not_imp_left.mpr
    fun k r => e (Prod.ext (Subtype.ext <| not_not.mp k).symm r.symm))⟩
 unfold HasNullFrameLoop
 convert m using 1

 funext x
 rw [comp_apply, differential_twisted_outlet (M := planeRotation ∘ h) (C.localDiffeoAt_handleAnnulus i x) (n x).smoothAt (u x).smoothAt (d x)
      ((l _).thenComp (planeRotation_smoothAt _)),←v]
 rw[comp_apply, handleAnnulus, comp_apply, TorusFactor.annulusChart_coordinateCircle]
 rfl

end DifferentialTopology.Handles

end

end

end OAI
