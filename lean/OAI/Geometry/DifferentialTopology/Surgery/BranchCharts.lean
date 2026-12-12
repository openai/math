import OAI.Geometry.DifferentialTopology.Surgery.ExtendingGropes

/-!
Describe the regular sheets and branching germs of a family of capped surfaces. Propagate local
conditions along attached branches.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma InjectiveImmersionOn.image_mem_iff_of_unique
    {X Y : Type}[TopologicalSpace X][SmoothRetract X][TopologicalSpace Y][SmoothRetract Y]
    {K : Set X}(k : IsCompact K){x : X}(_m : x ∈ K){f : X→Y}
    (c : ContinuousOn f K)(s : ImmersionAt f x)(i : ∀y ∈ K, f y = f x→y = x) :
    ∀ᶠy in 𝓝 x, f y ∈ f '' K ↔ y ∈ K := by
  obtain ⟨U, o, h, e'⟩ := _root_.mem_nhds_iff.mp s.inj.choose_spec.1
  let g := s.inj.choose_spec.2.mono o
  have d : ∀ᶠy in 𝓝 x, f y ∉ f '' (K\U) :=
     s.smoothAt.cont.eventually
      (((k.diff h).image_of_continuousOn (c.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds
        (by rintro ⟨y,w,e⟩; exact w.2 ((i y w.1 e).symm ▸ e')))
  filter_upwards[d, h.mem_nhds e'] with y t r
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨z, q, e⟩
  by_cases j : z ∈ U
  · rwa[←g j r e]
  exact (t ⟨z, ⟨q, j⟩, e⟩).elim

lemma Surgery.frequently_outside_lowDim {X : Type} [TopologicalSpace X][SmoothRetract X] {K : Set X}
    {t n : ℕ}
   (a : SmoothDimLE t K) (s : HasDimension X n) (d : t < n)
   (x : X) :
    ∃ᶠ y in 𝓝 x, y ∉ K := by

 obtain ⟨v, b, c⟩ := a
 intro u
 obtain ⟨g, m, h, r⟩ := _root_.mem_nhds_iff.mp u
 obtain ⟨p, j, k⟩ := ((frequently_generalPosition (isCompact_singleton (x := (0 : Fin 0→ℝ))) b
    (continuousOn_const (c := x))).and_eventually (compactOpenNhds_open isCompact_singleton Subset.rfl h (fun _ _ => r))).exists
 apply m (k <|mem_singleton 0)
 apply j.avoids c (mem_singleton _) (notMem_empty _)
 rw[s];simpa[localDim_low] using d

variable {W V K : Set Surgery.ComplexPlanePair} {x : Surgery.ComplexPlanePair}

def Surgery.regularSheetLocus(W:Set ComplexPlanePair): Set ComplexPlanePair:= {x|RegularSheetAt W x}

lemma Surgery.regularLocus_subset : regularSheetLocus W ⊆ W :=
  fun _ h => Surgery.RegularSheetAt.mem h

lemma Surgery.RegularSheetAt.congr (a : RegularSheetAt W x)
    (t : ∀ᶠy in 𝓝 x, y ∈ K ↔ y ∈ W) : RegularSheetAt K x := by
  obtain ⟨f, z, rfl, m, d, e⟩ := a
  exact ⟨_, _, rfl, m, d, (m.smoothAt.cont.eventually t).mp (e.mono fun _ i j => j.trans i)⟩

lemma Surgery.RegularSheetAt.near(a : RegularSheetAt W x) :
    ∀ᶠw in 𝓝 x, w ∈ W → RegularSheetAt W w := by
  obtain ⟨f, z, rfl, m, d, e⟩ := a
  filter_upwards [m.image_mem_nhds (m.eventually.and (eventually_eventually_nhds.mpr e))]; rintro _ ⟨w, ⟨h, u⟩, rfl⟩ b
  exact ⟨_, _, rfl, h, u.self_of_nhds.mp b, u⟩

lemma Surgery.RegularSheetAt.frequently_off_curve(a : RegularSheetAt W x) (h : SmoothDimLE 1 K) :
   ∃ᶠw in 𝓝 x, w ∈ regularSheetLocus W ∧ w ∉ K := by
  refine (Frequently.and_eventually ?_ a.near).mono fun y (v : (y ∈ W ∧ y ∉ K) ∧ _) => ⟨v.2 v.1.1,
      v.1.2⟩
  obtain ⟨f, ⟨z, _⟩, rfl, m, rfl, e⟩ := a
  obtain ⟨g, d⟩ := m.smoothInverseAt
  let U:={x|SmoothAt g x}
  have j : SmoothDimLE 1 ((Prod.fst ∘ g) '' (K∩U)) := (h.subset inter_subset_left).image _
     fun _ i => (show SmoothAt _ _ from i.2).compWith (SmoothAt.fst _)
  let p := (immersionAt_firstAxis z).smoothAt.cont.tendsto
  have q := m.smoothAt.cont.tendsto
  refine (q.comp p).frequently ?_
  exact ((frequently_outside_lowDim j plane_localDim (by decide) z).and_eventually
     (((q.comp p).eventually d.smooth_inverse.eventually).and <| p.eventually (e.and d.left))).mono fun t h=>
     ⟨h.2.2.1.mpr rfl, fun u => h.1 ⟨_, ⟨u, h.2.1⟩, congrArg Prod.fst h.2.2.2⟩⟩

lemma Surgery.FramedSurface.offRoot_regular (t : FramedSurface) :
    t.offRoot ⊆ regularSheetLocus t.support := by
 rw[t.offRoot_eq]
 apply image_subset_iff.mpr
 intro x m
 -- Chart near x.
 obtain ⟨p, q, v⟩ := has_chart x ℂ (by rw[t.base.hasDimension _, Complex.finrank_real_complex])
 let f := Prod.map q (id : ℂ→ℂ)
 have m0 : (x, (0 : ℂ)) ∈ t.base.zeroSection := ⟨m.1, rfl⟩
 have e : f (p x, (0 : ℂ)) = (x, 0) := Prod.ext v.left_apply rfl
 have j : RegularAt f (p x, 0) := v.flip.regularAt.prodMap (.id _)
 let s := t.regular.regularAt _ m0
 refine ⟨_, _, congr_arg t.chart e, j.compWith (by rwa[e]), rfl, ?_⟩
 have h := t.regular.toInjectiveImmersionOn.image_mem_iff t.base.isCompact_zeroSection m0
 rw[t.support_eq]
 exact j.smoothAt.cont.eventually (p := fun z => (t.chart z ∈ t.chart '' t.base.zeroSection ↔ z.2 =
       0))
   (e.symm ▸ (h.and (continuousAt_fst.eventually (t.base.isOpen_interior.mem_nhds m))).mono fun _ h =>
      h.1.trans <| and_iff_right h.2.1)

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def openPlane:Set ComplexPlanePair:={z|z.2=0 ∧ z.1.im≠0}

def thirdPage:Set ComplexPlanePair:={z|z.1.im=0 ∧ z.2.im=0 ∧ 0< z.2.re}

def sheets:Set ComplexPlanePair:={z|z.2=0} ∪ thirdPage

structure BranchChart (W : Set ComplexPlanePair) (χ : ChartMap) : Prop where
  regularAt : RegularAt χ 0
  local_eq : ∀ᶠz in 𝓝 0, χ z ∈ W ↔ z ∈ sheets

/-- The selected point on the attaching circles is not the node. -/
def circleMidpoint : UnitCircle := circleParam (1/2)

lemma circleMidpoint_ne_one : circleMidpoint ≠ 1 := fun x => by
  have := (circleParam_eq_of_close (show |1/2-0|<1 by norm_num)).mp (x.trans circleParam_zero.symm)
  norm_num at this

def branchCoords (z : ComplexPlanePair) : ComplexPlanePair :=
    ((1-z.2.re) • (circleParam (1/2+z.1.re)).val, complexMk z.1.im z.2.im)

@[simp] lemma boundaryPath_zero : branchCoords 0 = rootParam circleMidpoint := by
  simp [branchCoords, rootParam, circleMidpoint]

lemma branchCoords_norm {z : ComplexPlanePair} (h : 0 < 1-z.2.re) :
 ‖(branchCoords z).1‖= 1-z.2.re:=by unfold branchCoords; rw[ norm_smul,UnitSphere.unit,mul_one,Real.norm_of_nonneg h.le]

lemma branchCoords_dir {z : ComplexPlanePair} (h : 0 < 1-z.2.re) :
 direction (branchCoords z).1 = circleParam (1/2+z.1.re) := by
  have e := scale_direction (branchCoords z).1
  rw[branchCoords_norm h] at e
  exact Subtype.ext (smul_right_injective ℂ h.ne' e)

lemma branchCoords_regularAt : RegularAt branchCoords 0 := by
 let f (u : ComplexPlanePair) : ComplexPlanePair :=
   (complexMk (angle 0 (direction u.1) - 1/2) u.2.re, complexMk (1-‖u.1‖) u.2.im)
 refine SmoothLeftInverseAt.immersionAt (f := branchCoords) (g := f) (x := 0) ⟨?_, ?_,
     ?_⟩ |>.regular_of_dim (by simp)
 · unfold branchCoords
   apply SmoothAt.mk
   · apply SmoothAt.smul
     · fun_prop
     apply SmoothAt.compWith (g := fun t : UnitCircle => t.val) (f := fun z :
         ComplexPlanePair => circleParam (1/2+z.1.re))
     · fun_prop
     exact .embed _
   fun_prop
 · have h : (branchCoords 0).1 ≠ 0 := boundaryPath_zero.symm ▸ UnitSphere.coe_ne_zero _
   have v : SmoothAt (angle 0) (direction (branchCoords 0).1) := smoothAt_angle (by
      rw[branchCoords_dir (by simp)]
      simpa[circleMidpoint] using circleMidpoint_ne_one)
   unfold f
   fun_prop (disch := assumption)
 have e:ContinuousAt (fun z:ComplexPlanePair=>1/2+z.1.re) 0:=by fun_prop

 have j:ContinuousAt (fun z:ComplexPlanePair=>1-z.2.re) 0:=by fun_prop
 filter_upwards[e.tendsto (Ico_mem_nhds (b := 0) (a := 0+1) (by norm_num) (by norm_num)),
     j.tendsto (Ioi_mem_nhds (a := 0) (by norm_num))]
     with z v h
 simp only [comp_apply, id, complexMk_re, complexMk_im, f, branchCoords_norm h, branchCoords_dir h,
     angle_circleParam v,
     show (branchCoords z).2 = complexMk z.1.im z.2.im from rfl]
 rw[show (1 : ℝ)/2+ z.1.re -1/2 = z.1.re by ring, sub_sub_cancel, complexMk_pair, complexMk_pair]

namespace FramedSurface

def branchPoint(t : FramedSurface) (i : t.AxisIndex) : ComplexPlanePair :=
  (t.exit i).circle circleMidpoint

def branchCoords(t : FramedSurface) (i : t.AxisIndex) :=
  t.base.exitChart i.1 i.2 1 ∘ Surgery.branchCoords

def branchChart(t : FramedSurface) (i : t.AxisIndex) : ChartMap := t.chart ∘ t.branchCoords i

variable (t : FramedSurface) (i : t.AxisIndex)

lemma branchPoint_edge : t.branchPoint i ∈ (t.exit i).image := FramedLoop.circle_mem _ _

lemma branchPoint_notMem_other_exit {j : t.AxisIndex} (n : i ≠ j) :
    t.branchPoint i ∉ (t.exit j).image := by
 rw [FramedLoop.image_eq_range]
 rintro ⟨x, h⟩
 obtain ⟨e, a⟩ := t.exit_eq_iff h.symm
 exact circleMidpoint_ne_one (TorusAxis.meets_at_endpoint (fun u => n (Prod.ext e u)) a).1

lemma start : t.branchCoords i 0 = (t.base.axisLoop i.1 i.2 circleMidpoint, 0) := by
 rw[FramedSurface.branchCoords, comp_apply, boundaryPath_zero, PuncturedDisk.outlet_rootParam]

lemma branchPoint_mem : t.branchCoords i 0 ∈ t.base.zeroSection :=
  t.start i ▸ ⟨(t.base.axes_in (t.base.axisLoop_axes i.1.prop i.2 circleMidpoint)).1, rfl⟩

lemma at_branchPoint : t.branchChart i 0 = t.branchPoint i := by
  rw[branchChart, comp_apply, t.start i, branchPoint, t.circle_exit];rfl

lemma branchCoords_app : RegularAt (t.branchCoords i) 0 := by
 unfold FramedSurface.branchCoords
 apply branchCoords_regularAt.compWith
 rw[boundaryPath_zero];exact (t.base.injectiveRegularOn_exitChart i.2 i.1.prop (a := 1) (by intro;exact SmoothAt.away ..)).regularAt
    _ (rootParam_rootCircle _)

lemma branchChart_app : RegularAt (t.branchChart i) 0 :=
  (t.branchCoords_app _).compWith (t.regular.regularAt _ (t.branchPoint_mem _))

def axisCoords (r : TorusAxis) (z : ComplexPlanePair) : TwoTorus :=
  r.permute (circleParam (1/2+z.1.re), circleParam z.1.im)

lemma branchCoords_eq {z : ComplexPlanePair} (h : 0 < 1-z.2.re) :
   t.branchCoords i z = (t.base.torusChart i.1 (axisCoords i.2 z),
       complexMk (i.2.signed z.2.re) z.2.im) := by
 simp only [FramedSurface.branchCoords, comp_apply, PuncturedDisk.exitChart, twistNormal_one, id,
   TorusAxis.collarChart, Prod.map_apply, branchCoords_norm h, branchCoords_dir h,
   show (Surgery.branchCoords z).2 = complexMk z.1.im z.2.im from rfl,
   complexMk_re, complexMk_im, sub_sub_cancel, axisCoords]

lemma eventually_avoids_axes :
    ∀ᶠz in 𝓝 0, axisCoords i.2 z ∈ OpenPuncturedTorus ∧ (z.1.im ≠ 0→axisCoords i.2 z ∉ axes) := by
 have h:SmoothAt (axisCoords i.2) 0:=by unfold axisCoords;fun_prop
 have v:SmoothAt (fun z:ComplexPlanePair=>circleParam (1/2+z.1.re)) 0:=by fun_prop
 have w:ContinuousAt (fun z:ComplexPlanePair=>|z.1.im-0|) 0:= by fun_prop
 filter_upwards [h.cont.tendsto
    (open_OpenPuncturedTorus.mem_nhds
     (by simpa[axisCoords,TorusAxis.loop,circleMidpoint] using puncturedTorus_sub (axes_sub (arc_axes i.2 circleMidpoint)))),
    v.cont.eventually_ne (y := 1) (by simpa[circleMidpoint] using circleMidpoint_ne_one),
    w.tendsto (Iio_mem_nhds (a:=1) (by norm_num))]
      with z m n a

 refine ⟨m, fun d => ?_⟩
 have y:circleParam z.1.im≠1:=by rwa [←circleParam_zero,ne_eq,circleParam_eq_of_close a]
 cases i.2<;>simpa [axes, axisCoords, and_comm] using And.intro n y

def regularInterior := t.embedding '' t.base.regularInterior

lemma branchChart_first : ∀ᶠz in 𝓝 0,
      (t.branchChart i z ∈ t.support ↔ z.2 = 0) ∧
      (z ∈ openPlane → t.branchChart i z ∈ t.regularInterior) := by
 have j:ContinuousAt (fun z:ComplexPlanePair=>1-z.2.re) 0:=by fun_prop
 have s := (t.branchCoords_app i).smoothAt.cont.eventually
     (t.regular.toInjectiveImmersionOn.image_mem_iff t.base.isCompact_zeroSection (t.branchPoint_mem i))
 filter_upwards[j.tendsto (Ioi_mem_nhds (a := 0) (by norm_num)), s, eventually_avoids_axes t i]
   with z h w r
 rw[branchChart, comp_apply, t.support_eq, w, t.branchCoords_eq i h]
 constructor
 · refine ⟨fun m => ?_, fun u => ?_⟩
   · exact Complex.ext
        (i.2.signed_inj ((congr_arg Complex.re (show complexMk (i.2.signed z.2.re) z.2.im = 0 from m.2)).trans
            i.2.signed_zero.symm)) ((congr_arg Complex.im (show complexMk (i.2.signed z.2.re) z.2.im = 0 from m.2) : z.2.im = 0))
   rw[u];exact ⟨(t.base.torusChart_in i.1.prop r.1).1, by simp⟩
 rintro ⟨e, a⟩
 refine ⟨_, (t.base.torusChart_regularInterior i.1.prop r.1).mpr (r.2 a), ?_⟩
 simp[embedding, e]

lemma branchChart_third
   {C : Set ComplexPlanePair}
   (c : CollarGerm (t.exit i) C closedUnitDisk) :
    ∀ᶠz in 𝓝 0, t.branchChart i z ∈ C ↔ z.1.im = 0 ∧ z.2.im = 0 ∧ 0 ≤ z.2.re := by

 obtain ⟨q, d⟩ := (regularAt_twistNormal (a := t.twist i) (t.smooth_twists _ i.1.prop i.2)
     (z := rootParam circleMidpoint) (UnitSphere.coe_ne_zero _)).smoothInverseAt
 let R := rootParam circleMidpoint
 have e : twistNormal (t.twist i) R = R := twistNormal_on_base ..
 have d0 := d.left_apply; rw[e] at d0
 have q0 := d.smooth_inverse; rw[e] at q0

 have m :
     ∀ᶠu in 𝓝 (rootParam circleMidpoint), t.chart (t.base.exitChart i.1 i.2 1 u) ∈ C ↔ u ∈
       zeroSection closedUnitDisk := by
   have l := d.right;rw[e] at l
   filter_upwards [l, q0.cont.eventually (d0.symm ▸ c _ (rootParam_rootCircle _))]
      with u h k

   rw[comp_apply, id] at h
   simp only[t.exit_eq, PuncturedDisk.exitChart, comp_apply, h] at k
   rw[PuncturedDisk.exitChart, twistNormal_one, comp_id, comp_apply, k]
   nth_rw 2 [←h]
   simp only[zeroSection, twistNormal, mem_prod, mem_singleton_iff]
   exact and_congr Iff.rfl ((invertible_rotation _).injective.eq_iff' (map_zero _)).symm
 have j:ContinuousAt (fun z:ComplexPlanePair=>1-z.2.re) 0:=by fun_prop
 filter_upwards [branchCoords_regularAt.smoothAt.cont.eventually (boundaryPath_zero.symm ▸ m),
     j.tendsto (Ioi_mem_nhds (a:=0) (by norm_num))]
     with z t h
 refine t.trans ?_
 have a : complexMk z.1.im z.2.im = 0 ↔ z.1.im = 0 ∧ z.2.im = 0 := Complex.ext_iff
 simp [zeroSection, branchCoords_norm h, show (Surgery.branchCoords z).2 =
     complexMk z.1.im z.2.im from rfl, a, and_comm, and_assoc]

end FramedSurface

lemma FramedSurface.branch_germ (t : FramedSurface) (i : t.AxisIndex)
   {C W : Set ComplexPlanePair}
   (c : CollarGerm (t.exit i) C closedUnitDisk)
   (a : ∀ᶠx in 𝓝 (t.branchPoint i), x ∈ W ↔ x ∈ t.support∪C) :
   BranchChart W (t.branchChart i) := by
 refine ⟨t.branchChart_app i, ?_⟩
 rw[←t.at_branchPoint i] at a
 filter_upwards [t.branchChart_first i, t.branchChart_third i c,
     (t.branchChart_app i).smoothAt.cont.eventually a] with z p u w
 rw [w, mem_union, u, p.1]
 constructor
 · rintro (m|⟨h,e,b⟩)
   · left; exact m
   rcases b.eq_or_lt with b|b
   · left;exact Complex.ext b.symm e
   right;exact ⟨h, e, b⟩
 rintro (m|⟨h,e,b⟩)
 · left;exact m
 exact Or.inr ⟨h, e, b.le⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

structure PropagatesAcrossBranches (W P : Set ComplexPlanePair) : Prop where
  subset_regular : P ⊆ regularSheetLocus W
  locally_constant : ∀x ∈ regularSheetLocus W, ∀ᶠy in 𝓝 x, y ∈ regularSheetLocus W→(x ∈ P ↔ y ∈ P)
  crosses : ∀{χ}, BranchChart W χ→(∀ᶠy in 𝓝 0, y ∈ openPlane→χ y ∈ P)→∃ᶠz in 𝓝 0, z ∈ thirdPage ∧ χ z ∈ P

def AccessibleFrom(A H P : Set ComplexPlanePair) : Prop := ∃x ∈ A, ∃ᶠy in 𝓝 x, y ∈ H ∧ y ∈ P

def AgreeNear (E M W : Set ComplexPlanePair) : Prop :=
   ∀x ∈ E, ∀ᶠy in 𝓝 x, y ∈ W ↔ y ∈ M

structure PropagatingSupport (g : FramedLoop) (M B : Set ComplexPlanePair) : Prop where
  compact : IsCompact M
  root_subset : g.image ⊆ M
  propagates : M = g.image ∨ (CollarGerm g M closedUnitDisk ∧
      ∀W P,
       AgreeNear (M\(g.image∪B)) M W→
       PropagatesAcrossBranches W P→AccessibleFrom g.image (M\g.image) P→SmoothDimLE 1 (M\P))

variable {g : FramedLoop} {A B K H M N W P S : Set ComplexPlanePair}

lemma FramedLoop.dim_le(g : FramedLoop) : SmoothDimLE 1 g.image := by
 rw [g.image_eq_range, ←image_univ]
 exact smoothDimLE_source g.circle (fun _ _ => g.smoothAt _) (by intro _ _; rw[localDim_unitCircle])

lemma FramedLoop.propagatingSupport(g : FramedLoop) : PropagatingSupport g g.image B :=
  ⟨g.isCompact_image, Subset.rfl, Or.inl rfl⟩

lemma PropagatingSupport.congr {h : FramedLoop} (s : PropagatingSupport g M B)
    (t : AgreesNearCircle h.chart g.chart) :
    PropagatingSupport h M B := by
 refine ⟨s.compact, t.Z_eq.symm ▸ s.root_subset, ?_⟩
 rw[t.Z_eq]
 rcases s.propagates with v|v
 · exact Or.inl v
 right;exact ⟨v.1.congr t, v.2⟩

lemma PropagatesAcrossBranches.eq_regularLocus (u : PropagatesAcrossBranches W P)
    (h : SmoothDimLE 1 (W\P)) :
    P = regularSheetLocus W := by
 refine Subset.antisymm u.subset_regular ?_
 intro x i
 obtain ⟨z, ⟨m, b⟩, t⟩ :=
   ((RegularSheetAt.frequently_off_curve i h).and_eventually (u.locally_constant _ i)).exists
 exact (t m).mpr <| not_not.mp fun v=> b ⟨regularLocus_subset m,v⟩

lemma PropagatesAcrossBranches.of_meets (u : PropagatesAcrossBranches W P)
   (c : IsPreconnected H)(d : H ⊆ regularSheetLocus W)
   (l : (P∩H).Nonempty) : H ⊆ P := by
 obtain ⟨x, p, i⟩ := l
 intro y j
 refine (c.induction₂' (fun x y => x ∈ P ↔ y ∈ P) ?_
    (fun _ _ _ _ _ _ => Iff.trans) i j).mp p
 intro y n
 filter_upwards[self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
     (u.locally_constant y (d n))] with _ m h
 exact ⟨h (d m), (h (d m)).symm⟩

lemma AccessibleFrom.some (a : AccessibleFrom A H P)
    (b : ∀x ∈ A, ∀ᶠy in 𝓝 x, y ∈ H→y ∈ K) :
   (P∩K).Nonempty := by
 obtain ⟨x, i, d⟩ := a
 obtain ⟨y, ⟨j, k⟩, u⟩ := (d.and_eventually (b _ i)).exists
 exact ⟨y, k, u j⟩

structure AttachedSupports (t : FramedSurface) (C : t.AxisIndex→Set ComplexPlanePair)
    (B : Set ComplexPlanePair) :
    Prop where
  avoids : Disjoint t.support B
  exit_support : ∀i, PropagatingSupport (t.exit i) (C i) B
  meets_exit : ∀i, t.support ∩ C i = (t.exit i).image
  overlap : Pairwise (fun i j => C i∩C j ⊆ t.support∪B)

def branchUnion(t : FramedSurface) (C : t.AxisIndex→Set ComplexPlanePair) := t.support ∪ ⋃i, C i

namespace FramedSurface
variable (t : FramedSurface)

lemma branchPoint_mem_offRoot (i : t.AxisIndex) : t.branchPoint i ∈ t.offRoot :=
  t.exit_subset _ (t.branchPoint_edge i)

lemma regularInterior_eq : t.regularInterior = t.offRoot \ ⋃i, (t.exit i).image := by
 have h : t.base.axes=⋃i : t.AxisIndex, range (t.base.axisLoop i.1 i.2) := by
    ext
    constructor
    · intro m
      obtain ⟨p, i, r, u⟩ := (t.base.axes_iff).mp m;exact mem_iUnion.mpr ⟨(⟨_, i⟩, r), u⟩
    intro m
    obtain ⟨i, x, rfl⟩ := mem_iUnion.mp m;exact t.base.axisLoop_axes i.1.prop _ x
 rw[t.offRoot_eq, regularInterior, PuncturedDisk.regularInterior,
     (t.injectiveImmersion.inj.mono (show t.base.interior ⊆
         t.base.surfaceRegion from sdiff_subset)).image_sdiff_subset
     (show t.base.axes ⊆ t.base.interior from t.base.axes_in), h, image_iUnion]
 simp_rw[←range_comp t.embedding]
 congr;ext i
 simp[FramedLoop.image_eq_range, t.circle_exit]

lemma regularInterior_pre : IsPreconnected t.regularInterior := t.base.regularInterior_pre.image _
    (t.cont.mono (sdiff_subset.trans sdiff_subset))

lemma regularInterior_smoothDimLE : SmoothDimLE 1 (t.support\t.regularInterior) := by
 rw[regularInterior_eq]
 apply (t.root.dim_le.union (smoothDimLE_iUnion (fun i => (t.exit i).dim_le))).subset
 unfold offRoot;grind

end FramedSurface

namespace AttachedSupports
variable {t : FramedSurface} {C : t.AxisIndex→Set ComplexPlanePair} (h : AttachedSupports t C B)
include h

lemma subset_offRoot(i : t.AxisIndex) : C i ⊆ branchUnion t C \ t.root.image := by
 refine fun x m => ⟨Or.inr (mem_iUnion.mpr ⟨_, m⟩), fun v => ?_⟩
 exact (t.exit_subset i (h.meets_exit i ▸ mem_inter (t.root_subset v) m)).2 v

lemma contains(i : t.AxisIndex) : Disjoint t.regularInterior (C i) := by
 rw[t.regularInterior_eq]
 exact disjoint_left.mpr fun _ x y =>
    x.2 (mem_iUnion.mpr ⟨_, h.meets_exit i ▸ mem_inter x.1.1 y⟩)

lemma branchPoint_notMem_other_branch (i : t.AxisIndex) {j : t.AxisIndex} (n : i ≠ j) :
    t.branchPoint i ∉ C j :=
   fun y => t.branchPoint_notMem_other_exit i n (h.meets_exit j ▸ mem_inter
       (t.branchPoint_mem_offRoot i).1 y)

lemma eventually_mem_interior :
    ∀x ∈ t.root.image, ∀ᶠw in 𝓝 x, w ∈ branchUnion t C \ t.root.image→w ∈ t.regularInterior := by
 intro x m
 filter_upwards [eventually_all.mpr (fun i =>
   (h.exit_support i).compact.isClosed.isOpen_compl.mem_nhds (fun u => (h.subset_offRoot i u).2 m))]
   with w d v
 rw[t.regularInterior_eq]
 have e:w∉⋃i,C i:= fun y=>by obtain ⟨i,q⟩:=mem_iUnion.mp y;exact d i q

 exact ⟨⟨v.1.resolve_right e, v.2⟩, fun y => e (iUnion_mono
       (fun i => (h.exit_support i).root_subset) y)⟩

lemma agrees_interior :
    AgreeNear t.regularInterior t.support (branchUnion t C) := by
 intro x m
 filter_upwards [eventually_all.mpr (fun i =>
   (h.exit_support i).compact.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp (h.contains i) m))]
     with w d
 exact or_iff_left (fun y => by obtain ⟨_, q⟩ := mem_iUnion.mp y;exact d _ q)

lemma covers_interior
   (u : PropagatesAcrossBranches W P)
   (a : AgreeNear (branchUnion t C \ (t.root.image∪B)) (branchUnion t C) W)
   (r : AccessibleFrom t.root.image (branchUnion t C\t.root.image) P) :
   t.regularInterior ⊆ P := by
 refine u.of_meets (t.regularInterior_pre) (fun x i => ?_)
    (r.some h.eventually_mem_interior)
 have j := t.regularInterior_eq ▸ i
 exact (show RegularSheetAt t.support x from t.offRoot_regular j.1).congr
   ((h.agrees_interior _ i).mp ((a _ ⟨Or.inl j.1.1, not_or.mpr ⟨j.1.2, disjoint_left.mp h.avoids j.1.1⟩⟩).mono fun _ h e => h.trans e))

lemma subset_union(i : t.AxisIndex) : C i ⊆ branchUnion t C :=
   (h.subset_offRoot i).trans sdiff_subset

lemma branch_germ(i : t.AxisIndex)
   (a : AgreeNear (branchUnion t C \ (t.root.image∪B)) (branchUnion t C) W) :
   ∀ᶠx in 𝓝 (t.branchPoint i), x ∈ W ↔ x ∈ t.support∪C i := by
 filter_upwards[a _ ⟨Or.inl (t.branchPoint_mem_offRoot i).1,
    not_or.mpr ⟨(t.branchPoint_mem_offRoot i).2, disjoint_left.mp h.avoids (t.branchPoint_mem_offRoot i).1⟩⟩,
    eventually_all.mpr (fun j => eventually_all.mpr fun n : i ≠ j =>
     (show ∀ᶠx in 𝓝 (t.branchPoint i), x ∉ C j from (h.exit_support j).compact.isClosed.isOpen_compl.mem_nhds (h.branchPoint_notMem_other_branch _ n)))]
    with x u d
 rw[u]
 refine ⟨?_, fun y => union_subset (show t.support ⊆ branchUnion t C from subset_union_left)
      (h.subset_union i) y⟩
 rintro (q|q)
 ·exact Or.inl q
 obtain ⟨j, y⟩ := mem_iUnion.mp q
 exact Or.inr ((not_not.mp (fun v => d j v y)) ▸ y)

lemma accessible_from_exit(i : t.AxisIndex)
   (u : PropagatesAcrossBranches W P)
   (a : AgreeNear (branchUnion t C \ (t.root.image∪B)) (branchUnion t C) W)
   (z : t.regularInterior ⊆ P)
   (d : CollarGerm (t.exit i) (C i) closedUnitDisk) :
   AccessibleFrom (t.exit i).image (C i\(t.exit i).image) P := by
 refine ⟨_, t.branchPoint_edge i, ?_⟩
 let n := t.branchChart_app i
 rw [←t.at_branchPoint i]
 apply n.smoothAt.cont.frequently
 have l :=
   u.crosses (t.branch_germ _ d (h.branch_germ _ a)) ((t.branchChart_first i).mono fun _ w m => z
       (w.2 m))
 refine (l.and_eventually ((t.branchChart_first i).and (t.branchChart_third i d))).mono ?_
 rintro y ⟨⟨⟨m, k, f⟩, p⟩, ⟨x, -⟩, j⟩
 refine ⟨⟨j.mpr ⟨m, k, f.le⟩, fun v => f.ne' ?_⟩, p⟩
 exact congr_arg Complex.re (x.mp (t.exit_subset _ v).1)

lemma restrict
   (a : AgreeNear (branchUnion t C \ (t.root.image∪B)) (branchUnion t C) W)(i : t.AxisIndex) :
   AgreeNear (C i\((t.exit i).image∪B)) (C i) W := by
 intro x m
 have b := not_or.mp m.2
 have n : x ∉ t.support := fun j => b.1 (h.meets_exit i ▸ mem_inter j m.1)
 have d := not_or.mpr ⟨n, b.2⟩
 filter_upwards[a _ ⟨h.subset_union _ m.1, not_or.mpr ⟨(h.subset_offRoot _ m.1).2, b.2⟩⟩,
   t.isCompact_support.isClosed.isOpen_compl.mem_nhds n,
    eventually_all.mpr (fun j => eventually_all.mpr (fun v : i ≠ j =>
      (show ∀ᶠw in 𝓝 x, w ∉ C j from (h.exit_support j).compact.isClosed.isOpen_compl.mem_nhds
        (fun t => d (h.overlap v ⟨m.1, t⟩)))))]
    with y l r g
 rw[l]
 refine ⟨?_, fun v => h.subset_union i v⟩
 rintro (d|v)
 · exact (r d).elim
 obtain ⟨j, q⟩ := mem_iUnion.mp v
 exact (not_not.mp fun v => g j v q) ▸ q

lemma propagates_root : PropagatingSupport t.root (branchUnion t C) B := by
 have w : IsCompact (⋃i, C i) := isCompact_iUnion fun i => (h.exit_support i).compact
 refine ⟨t.isCompact_support.union w, t.root_subset.trans subset_union_left,
      Or.inr ⟨t.root_germ.add w.isClosed ?_, ?_⟩⟩
 · exact disjoint_iUnion_right.mpr fun i => (subset_sdiff.mp (h.subset_offRoot i)).2.symm

 intro W P a u r
 have e := h.covers_interior u a r
 rw[branchUnion, union_sdiff_distrib, iUnion_sdiff]
 refine SmoothDimLE.union (t.regularInterior_smoothDimLE.subset (sdiff_subset_sdiff_right e))
   (smoothDimLE_iUnion fun i => ?_)
 rcases (h.exit_support i).propagates with z|z
 · rw[z]; exact (FramedLoop.dim_le _).subset sdiff_subset
 exact z.2 _ _ (h.restrict a i) u <| h.accessible_from_exit i u a e z.1

end AttachedSupports

lemma FramedSurface.propagates (t : FramedSurface)
    (b : Disjoint t.support B) : PropagatingSupport t.root t.support B := by
  let C (i : t.AxisIndex) := (t.exit i).image
  have f : ∀i, C i ⊆ t.support := fun i => (t.exit_subset i).trans sdiff_subset
  have h : AttachedSupports t C B :=
     ⟨b, fun _ => FramedLoop.propagatingSupport _, fun i => inter_eq_self_of_subset_right (f _),
        fun _ _ _ => ((inter_subset_left).trans (f _)).trans subset_union_left⟩
  have w := h.propagates_root
  rwa [branchUnion, union_eq_self_of_subset_right (iUnion_subset f)] at w

end

end OAI.Geometry.DifferentialTopology.Surgery
