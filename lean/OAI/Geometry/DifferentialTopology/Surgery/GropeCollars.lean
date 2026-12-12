import OAI.Geometry.DifferentialTopology.Surgery.Gropes

/-!
Describe the germs of an embedded grope at its root and tips. Disk caps can be perturbed while
keeping the embedded collars fixed.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma InjectiveImmersionOn.image_mem_iff {X Y : Type}
    [TopologicalSpace X][SmoothRetract X][TopologicalSpace Y][SmoothRetract Y]
     {f : X→Y} {K : Set X}
     (h : InjectiveImmersionOn f K) (k : IsCompact K)
    {x : X}(m : x ∈ K) :
    ∀ᶠy in 𝓝 x, f y ∈ f '' K ↔ y ∈ K := by
 obtain ⟨O, o, a, b⟩ := h.exists_open_extension k
 filter_upwards[o.mem_nhds (a m)] with y i
 refine ⟨?_, mem_image_of_mem _⟩
 rintro ⟨z, w, e⟩;rwa[←b.inj (a w) i e]

variable {g h h' g' : Surgery.FramedLoop} {W U V L : Set Surgery.ComplexPlanePair} {B : Set ℂ}

def Surgery.CollarGerm (g : FramedLoop) (W : Set ComplexPlanePair) (B : Set ℂ) : Prop :=
   ∀ x ∈ rootCircle, ∀ᶠy in 𝓝 x, g.chart y ∈ W ↔ y ∈ zeroSection B

lemma Surgery.FramedLoop.collarGerm (g : FramedLoop) : CollarGerm g g.image unitCircleSet :=
  fun _ i => zeroSection_unitCircleSet.symm ▸ g.regular.toInjectiveImmersionOn.image_mem_iff
    isCompact_rootCircle i

lemma Surgery.CollarGerm.congr (d : CollarGerm g W B) (a : AgreesNearCircle h.chart g.chart) :
    CollarGerm h W B := by
 intro x i;filter_upwards [a.eventuallyEq_at i, d x i] with u e b;rwa [e]

lemma Surgery.CollarGerm.coincide (d : CollarGerm g W B)
     (a : ∀ z ∈ g.image, ∀ᶠw in 𝓝 z, w ∈ V ↔ w ∈ W) : CollarGerm g V B := fun _ i =>
  (d _ i).mp ((g.regular.smoothAt _ i).cont.eventually (a _ (mem_image_of_mem _ i))|>.mono fun _ h
      k => h.trans k)

lemma Surgery.FramedSurface.root_germ (t : FramedSurface) :
    CollarGerm t.root t.support closedUnitDisk := by
 intro x hx
 have h : x.1 ∈ unitCircleSet :=
   (zeroSection_unitCircleSet.symm ▸ hx : x ∈ zeroSection unitCircleSet).1
 filter_upwards[(t.base.entrance_rootCircle.smoothAt _ hx).cont.eventually
    (t.regular.toInjectiveImmersionOn.image_mem_iff t.base.isCompact_zeroSection (t.base.entrance_on hx)),
    continuousAt_fst.eventually (t.base.open_OpenPlane.mem_nhds <|
      t.base.planarRegion_subset (t.base.planarRegion_side h))] with v i m
 rw[t.support_eq, t.root_eq, comp_apply, i]
 exact and_congr (t.base.planarChart_F m) .rfl

def Surgery.InteriorGerm (g : FramedLoop) (W : Set ComplexPlanePair) : Prop :=
   ∀ x ∈ unitCircleSet, ∀ᶠy in 𝓝 x, ‖y‖ < 1→coreDisk g.chart y ∉ W

lemma Surgery.FramedLoop.base_unitCircleSet(g : FramedLoop) {x : ℂ} (h : x ∈ unitCircleSet) :
    coreDisk g.chart x ∈ g.image :=
    mem_image_of_mem g.chart (zeroSection_unitCircleSet ▸ (show (x, 0) ∈
          zeroSection unitCircleSet from ⟨h, rfl⟩))

lemma Surgery.rootCircle_unitCircleSet {x : ℂ} (hx : x ∈ unitCircleSet) : (x, 0) ∈ rootCircle :=
  zeroSection_unitCircleSet ▸ (show (x, 0) ∈ zeroSection unitCircleSet from ⟨hx, rfl⟩)

lemma Surgery.FramedLoop.continuousAt_coreDisk (g : FramedLoop) {x : ℂ} (h : x ∈ unitCircleSet) :
    ContinuousAt (coreDisk g.chart) x :=
   ((g.regular.smoothAt _ (rootCircle_unitCircleSet h )).cont.comp (f := fun v => (v, 0))
        (continuousAt_id.prodMk continuousAt_const))

lemma Surgery.CollarGerm.interiorGerm (a : CollarGerm g W B) (b : Disjoint B (ball 0 1)) :
    InteriorGerm g W := by
 intro x m
 filter_upwards[(continuousAt_id (x := x)).prodMk continuousAt_const|>.eventually
     (a _ (rootCircle_unitCircleSet m))] with y i h j
 exact disjoint_left.mp b (i.mp j).1 (mem_ball_zero_iff.mpr h)

lemma Surgery.FramedLoop.interiorGerm (g : FramedLoop) : InteriorGerm g g.image :=
  g.collarGerm.interiorGerm (disjoint_left.mpr fun _ i j =>
    (mem_ball_zero_iff.mp j).ne (by simpa [unitCircleSet,mem_sphere] using i))

namespace Surgery.InteriorGerm

lemma congr (a : InteriorGerm g W) (b : AgreesNearCircle h.chart g.chart) : InteriorGerm h W := by
 intro x i
 filter_upwards[a x i, (continuousAt_id (x := x)).prodMk continuousAt_const|>.eventually
    (b.eventuallyEq_at (rootCircle_unitCircleSet i))] with z u c l
 change h.chart _ ∉ _
 change h.chart (z, 0) = _ at c
 rw[c];exact u l

lemma union (a : InteriorGerm g W) (b : InteriorGerm g U) : InteriorGerm g (W∪U) := by
 intro x i
 filter_upwards[a x i, b x i] with _ l r h e
 exact e.elim (l h) (r h)

lemma many {I : Type}[Finite I] {W : I→Set ComplexPlanePair}
    (a : ∀i, InteriorGerm g (W i)) : InteriorGerm g (⋃i, W i) := by
 intro x i
 filter_upwards[eventually_all.mpr fun j => a j x i] with _ l r w
 obtain ⟨j, e⟩ := mem_iUnion.mp w
 exact l j r e

lemma mono(a : InteriorGerm g W) (b : V ⊆ W) : InteriorGerm g V := fun _ i =>
   (a _ i).mono fun _ h y z => h y (b z)

lemma of_closed_disjoint (b : ∀x ∈ g.image, Wᶜ∈𝓝 x) : InteriorGerm g W := fun _ i =>
  ((g.continuousAt_coreDisk i).eventually (b _ (g.base_unitCircleSet i))).mono fun _ h _ => h

lemma disj (c : IsClosed W) (d : Disjoint g.image W) : InteriorGerm g W :=
 of_closed_disjoint fun _ i => c.isOpen_compl.mem_nhds (disjoint_left.mp d i)

end Surgery.InteriorGerm

lemma Surgery.FramedSurface.interiorGerm_exit (t : FramedSurface) (i : t.AxisIndex) :
    InteriorGerm (t.exit i) t.support := by
 let l := t.base.exitChart i.1 i.2 (t.twist i)
 intro x h
 have m :=
   t.regular.toInjectiveImmersionOn.image_mem_iff t.base.isCompact_zeroSection
     ((t.base.outlet_mapsTo i.2 i.1.prop (a := t.twist i)) (rootCircle_unitCircleSet h))
 have s : SmoothAt l (x, 0) :=
   (t.base.injectiveRegularOn_exitChart i.2 i.1.prop (t.smooth_twists _ i.1.prop i.2)).smoothAt _
     (rootCircle_unitCircleSet h)
 filter_upwards[(continuousAt_id (x := x)).prodMk continuousAt_const|>.eventually
     (s.cont.eventually m)] with v p e w
 rw[t.support_eq, t.exit_eq] at w
 have r : (l (v, 0)).2 = 0 := (p.mp w).2
 rw[show l _ = _ from t.base.exitChart_on_base ..] at r
 have := i.2.signed_inj ((Complex.ofReal_eq_zero.mp r).trans i.2.signed_zero.symm)
 exact e.ne (sub_eq_zero.mp this).symm

def Surgery.SeparatedGerms (g h : FramedLoop) : Prop :=
   ∀ x ∈ unitCircleSet, ∀ y ∈ unitCircleSet, ∀ᶠv in 𝓝 (x, y),
     ‖v.1‖ < 1 → ‖v.2‖ < 1 → coreDisk g.chart v.1 ≠ coreDisk h.chart v.2

namespace Surgery.SeparatedGerms

lemma disj(d : Disjoint g.image h.image) : SeparatedGerms g h := by
 intro x i y j
 have q : coreDisk g.chart x ≠ coreDisk h.chart y := fun e =>
    disjoint_left.mp d (g.base_unitCircleSet i) <| e.symm ▸ h.base_unitCircleSet j
 have c : ContinuousAt (coreDisk g.chart ∘ Prod.fst) (x, y) :=
   ContinuousAt.comp (f := Prod.fst) (x := (x, y)) (g.continuousAt_coreDisk i) continuousAt_fst
 have c' : ContinuousAt (coreDisk h.chart ∘ Prod.snd) (x, y) :=
    ContinuousAt.comp (f := Prod.snd) (x := (x, y)) (h.continuousAt_coreDisk j) continuousAt_snd
 exact ((c.sub c').eventually_ne (sub_ne_zero.mpr q)).mono fun _ z _ _ => sub_ne_zero.mp z

lemma congr (a : SeparatedGerms g h) (b : AgreesNearCircle g'.chart g.chart)
    (c : AgreesNearCircle h'.chart h.chart) :
    SeparatedGerms g' h' := by
 intro x i y j
 filter_upwards[a _ i _ j, (continuousAt_fst (p := (x, y))).prodMk continuousAt_const|>.eventually
    (b.eventuallyEq_at (rootCircle_unitCircleSet i)), continuousAt_snd.prodMk continuousAt_const|>.eventually
    (c.eventuallyEq_at (rootCircle_unitCircleSet j))] with _ h d e u v w
 exact h u v (d.symm.trans <| w.trans e)

end Surgery.SeparatedGerms

lemma Surgery.FramedSurface.exit_eq_iff {t : FramedSurface} {i j : t.AxisIndex}
    {x y} (h : (t.exit i).circle x = (t.exit j).circle y) :
    i.1 = j.1 ∧ i.2.loop x = j.2.loop y := by
 rw [circle_exit, circle_exit] at h
 have := t.injectiveImmersion.inj (t.base.axes_in (t.base.axisLoop_axes i.1.prop i.2 x)).1
      (t.base.axes_in (t.base.axisLoop_axes j.1.prop j.2 y)).1 h
 obtain ⟨a, b⟩ := t.base.torusChart_eq i.1.prop j.1.prop
    (puncturedTorus_sub (axes_sub (arc_axes i.2 x)))
    (puncturedTorus_sub (axes_sub (arc_axes j.2 y))) this
 exact ⟨Subtype.ext a, b⟩

lemma Surgery.FramedSurface.separated_exits (t : FramedSurface) {i j : t.AxisIndex} (n : i ≠ j) :
    SeparatedGerms (t.exit i) (t.exit j) := by
 by_cases e : i.2 = j.2
 · apply Surgery.SeparatedGerms.disj
   refine disjoint_left.mpr ?_
   rw [(t.exit i).image_eq_range, (t.exit j).image_eq_range]
   rintro _ ⟨x, rfl⟩ ⟨y, h⟩
   exact n (Prod.ext (exit_eq_iff h.symm).1 e)
 let a := t.base.exitChart i.1 i.2 (t.twist i)
 let b := t.base.exitChart j.1 j.2 (t.twist j)
 intro x c y d
 obtain ⟨O, o, p, r⟩ := t.regular.exists_open_extension t.base.isCompact_zeroSection
 have u : ∀ᶠz in 𝓝 x, a (z, 0) ∈ O :=
  (continuousAt_id.prodMk continuousAt_const (x:=x)).eventually <|
    ((t.base.injectiveRegularOn_exitChart i.2 i.1.prop (t.smooth_twists _ i.1.prop i.2)).smoothAt _ (rootCircle_unitCircleSet c)).cont.eventually
      (o.mem_nhds (p (t.base.outlet_mapsTo i.2 i.1.prop (rootCircle_unitCircleSet c))))
 have v : ∀ᶠz in 𝓝 y, b (z, 0) ∈ O :=
  (continuousAt_id.prodMk continuousAt_const (x:=y)).eventually <|
    ((t.base.injectiveRegularOn_exitChart j.2 j.1.prop (t.smooth_twists _ j.1.prop j.2)).smoothAt _ (rootCircle_unitCircleSet d)).cont.eventually
      (o.mem_nhds (p (t.base.outlet_mapsTo j.2 j.1.prop (rootCircle_unitCircleSet d))))

 filter_upwards[(continuousAt_fst (p := (x, y))).eventually u, continuousAt_snd.eventually v] with z
   h k l s q
 have w := r.inj h k q
 unfold a b at w
 rw[t.base.exitChart_on_base, t.base.exitChart_on_base] at w
 have e':=(Surgery.TorusAxis.signed_eq i.2 e).mp <| Complex.ofReal_injective <|
    (Prod.mk.inj w).2
 linarith

lemma Surgery.SeparatedGerms.interiorGerm (a : SeparatedGerms g h) (b : InteriorGerm g h.image)
   {B : Set ℂ}
   (m : CollarGerm h W B) (k : B ⊆ closedUnitDisk) (c : IsClosed W)
   (d : g.image∩W ⊆ h.image) :
   InteriorGerm g W := by
 intro x i
 by_cases t : coreDisk g.chart x ∈ W
 case neg=> exact ((g.continuousAt_coreDisk i).eventually (c.isOpen_compl.mem_nhds t)).mono fun _ u _=>u
 obtain ⟨⟨y, z⟩, u, v⟩ := d ⟨g.base_unitCircleSet i, t⟩
 obtain ⟨j, rfl⟩ :=
   show y ∈ unitCircleSet ∧ z = 0 from (zeroSection_unitCircleSet.symm ▸ u : (y, z) ∈
       zeroSection unitCircleSet)
 have l := a _ i _ j
 rw[nhds_prod_eq] at l
 obtain ⟨P, p, Q, q, r⟩ := Filter.mem_prod_iff.mp l
 have hq := h.regular.regularAt _ u|>.image_mem_nhds
    (Filter.inter_mem (m _ u) (continuousAt_fst.eventually (p := fun z => z ∈ Q) q))
 rw[v] at hq
 filter_upwards[b _ i, p, (g.continuousAt_coreDisk i).eventually hq] with w e f h' s k'
 obtain ⟨⟨z, y⟩, ⟨j, f'⟩, v⟩ := h'
 obtain ⟨m, rfl⟩ := j.mp (v.symm ▸ k')
 rcases (mem_closedBall_zero_iff.mp (k m)).eq_or_lt with eq|lt
 · exact e s ⟨_,rootCircle_unitCircleSet <| by simpa [unitCircleSet,mem_sphere] using eq,v⟩
 exact (@r (w, z) ⟨f, f'⟩) s lt v.symm

lemma Surgery.CollarGerm.add (a : CollarGerm g W B) (c : IsClosed U) (d : Disjoint g.image U) :
   CollarGerm g (W∪U) B := a.coincide fun _ i =>
  (show ∀ᶠx in _, x ∉ U from c.isOpen_compl.mem_nhds (disjoint_left.mp d i)).mono
    fun _ h => or_iff_left h

namespace Surgery.GropeStage
variable {m : StageKind} (r : GropeStage m)

lemma root_germ : CollarGerm r.surface.root r.support closedUnitDisk := by
 by_cases e : m=.capped
 swap
 · rw[r.support_of_plain e];exact r.surface.root_germ
 rw[r.support_of_capped e]
 apply r.surface.root_germ.add (r.surface.base.finite.isCompact_biUnion fun p
     _ => (r.cap p).isCompact_support).isClosed
 exact disjoint_right.mpr fun x u =>
   (r.offRoot_eq ▸ (iUnion₂_subset (fun p => r.cap_subset e (p := p)) u) : x ∈ r.support\_).2

lemma separated_tips {i j : r.FreeTip} (n : i ≠ j) :
    SeparatedGerms (r.boundaryAt i) (r.boundaryAt j) :=
  r.surface.separated_exits (mt Subtype.ext n)

lemma interiorGerm_tip (i : r.FreeTip) : InteriorGerm (r.boundaryAt i) r.support := by
 by_cases e : m=.capped
 swap
 · rw[r.support_of_plain e];exact r.surface.interiorGerm_exit _
 rw[r.support_of_capped e, biUnion_eq_iUnion]
 apply (r.surface.interiorGerm_exit _).union
 refine InteriorGerm.many ?_
 intro p
 have n:i.val≠ (p,.first):=by rintro h;have k:=i.prop; simp [h,e,IsFreeTip] at k
 have l := (r.surface.separated_exits n).congr (g' := r.boundaryAt i) .rfl (r.root_agrees e p)
 refine l.interiorGerm ((r.surface.interiorGerm_exit i.val).mono
     ((r.cap_root_subset e p.prop).trans sdiff_subset))
     (r.cap p).root_germ Subset.rfl (r.cap p).isCompact_support.isClosed ?_
 exact (r.meets_cap e p.prop ▸ inter_subset_inter (r.surface.exit_subset i.val |>.trans
       sdiff_subset) Subset.rfl)

end Surgery.GropeStage

namespace Surgery.Grope

-- Points on the root curve.
def rootDomain : Grope→Set ℂ
| .leaf _=>unitCircleSet
| .attach ..=> closedUnitDisk

lemma rootDomain_sub (x : Grope) : x.rootDomain ⊆ closedUnitDisk := by
  cases x
  · exact sphere_subset_closedBall
  exact .rfl

namespace Embedded
variable {x : Grope}

lemma root_germ (h : x.Embedded) : CollarGerm x.root x.support x.rootDomain := by
 cases x with
 | leaf g=> exact g.collarGerm
 | attach r a=>
   exact r.root_germ.add
    (isCompact_iUnion fun i => (a i).isCompact_support).isClosed
    (disjoint_iUnion_right.mpr fun i => (h.disjoint_root i).symm)

lemma root_or_interior (h : x.Embedded) (i : x.TipIndex) :
    x.support = x.root.image ∧ x.boundaryAt i = x.root ∨ (x.boundaryAt i).image ⊆ x.offRoot := by
 cases x with
 | leaf g=>exact Or.inl ⟨rfl,rfl⟩
 | attach =>exact Or.inr (h.prior _)

variable {m : StageKind} {r : GropeStage m} {a : r.FreeTip→Grope} {i j : r.FreeTip}

lemma separated_roots(h : (Grope.attach r a).Embedded) (n : i ≠ j) :
   SeparatedGerms (a i).root (a j).root := (r.separated_tips n).congr (h.root_agrees i)
     (h.root_agrees j)

lemma separated_tips (h : x.Embedded) :
    Pairwise (fun i j => SeparatedGerms (x.boundaryAt i) (x.boundaryAt j)) := by
 induction x with
 | leaf g=>
   intro ⟨⟩ ⟨⟩ n;exact (n rfl).elim
 | @attach m r a H=>
   intro ⟨i, l⟩ ⟨j, k⟩ n
   change SeparatedGerms ((a i).boundaryAt l) ((a j).boundaryAt k)

   by_cases d : i = j
   · subst j
     exact H i (h.sub i) (mt (congrArg _) n)

   rcases (h.sub i).root_or_interior l with l'|l'
   swap;· exact .disj ((h.avoids_sibling d).mono l' ((a j).boundaryAt_in k))
   rcases (h.sub j).root_or_interior k with k'|k'
   swap;· exact .disj ((h.avoids_sibling (Ne.symm d)).symm.mono ((a i).boundaryAt_in l) k')
   rw[l'.2, k'.2]
   exact h.separated_roots d

lemma interiorGerm_tip (h : x.Embedded) (i : x.TipIndex) :
    InteriorGerm (x.boundaryAt i) x.support := by
 induction x with
 | leaf g=> exact g.interiorGerm
 | attach r a H=>
   obtain ⟨i, k⟩ := i
   change InteriorGerm ((a i).boundaryAt k) (_ ∪ _)
   have b : InteriorGerm (a i).root r.support := (r.interiorGerm_tip i).congr (h.root_agrees i)
   refine InteriorGerm.union ?_ (InteriorGerm.many ?_)
   · rcases (h.sub i).root_or_interior k with t|t
     · rwa[t.2]
     exact InteriorGerm.disj r.isCompact_support.isClosed ((h.avoids_stage i).mono_left t)
   intro j
   by_cases n : i = j
   · subst j; exact H i (h.sub i) k

   rcases (h.sub i).root_or_interior k with t|t
   swap
   · exact .disj (a j).isCompact_support.isClosed ((h.avoids_sibling n).mono_left t)
   rw[t.2]

   refine (h.separated_roots n).interiorGerm (b.mono ((h.entry_offRoot j).trans r.offRoot_subset))
      (h.sub j).root_germ (rootDomain_sub _) (a j).isCompact_support.isClosed ?_
   rw[←h.inter_eq_root j]
   exact inter_subset_inter ((h.entry_offRoot i).trans r.offRoot_subset) Subset.rfl

end Embedded
end Surgery.Grope

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

/-- A smooth sheet near a regular point. -/
def RegularSheetAt (W : Set ComplexPlanePair) (x : ComplexPlanePair) : Prop :=
  ∃ (f : ChartMap) (z : ComplexPlanePair), f z = x ∧
    RegularAt f z ∧ z.2 = 0 ∧ (∀ᶠ y in 𝓝 z, (f y ∈ W ↔ y.2 = 0))

lemma RegularSheetAt.mem{W : Set ComplexPlanePair} {x : ComplexPlanePair} (a : RegularSheetAt W x) :
    x ∈ W := by
 obtain ⟨f, z, rfl, -, m, l⟩ := a;exact l.self_of_nhds.mpr m

structure ExteriorCollar (V : Set ComplexPlanePair) where
  root : FramedLoop
  collar : Set ComplexPlanePair
  contains : root.image ⊆ collar
  subset : collar ⊆ V
  isOpen_diff : IsOpen (V\collar)
  agrees: CollarGerm root collar {z|1≤‖z‖}
  regular : ∀x ∈ collar\root.image, RegularSheetAt collar x
  preconnected : IsPreconnected (collar\root.image)

structure CollaredGrope (V : Set ComplexPlanePair) where
  collar : ExteriorCollar V
  grope : Grope
  embedded : grope.Embedded
  root_agrees : AgreesNearCircle grope.root.chart collar.root.chart
  offRoot_subset : grope.offRoot ⊆ V\collar.collar

variable {V U : Set ComplexPlanePair}

namespace ExteriorCollar

def trivialGrope (s : ExteriorCollar V) : CollaredGrope V where
 collar := s
 grope := .leaf s.root
 embedded := trivial
 root_agrees := .rfl
 offRoot_subset:=by simp

def openCollar (s : ExteriorCollar V) : Set ComplexPlanePair := s.collar\s.root.image

end ExteriorCollar

namespace CollaredGrope
variable (t : CollaredGrope V)

def support : Set ComplexPlanePair := t.collar.collar∪t.grope.support

lemma collar_subset : t.collar.collar ⊆ t.support := subset_union_left

lemma grope_subset : t.grope.support ⊆ t.support := subset_union_right

lemma root_subset_collar : t.grope.root.image ⊆ t.collar.collar :=
  t.root_agrees.Z_eq.symm ▸ t.collar.contains

lemma support_eq : t.support = t.collar.collar∪t.grope.offRoot := by
  rw[support, t.grope.support_eq_union]; grind [root_subset_collar]

lemma disjoint_interior : Disjoint t.grope.offRoot t.collar.collar :=
  subset_sdiff.mp t.offRoot_subset |>.2

lemma collar_inter_support : t.collar.collar∩t.grope.support = t.collar.root.image := by
 rw[←t.root_agrees.Z_eq, t.grope.support_eq_union, inter_union_distrib_left,
     t.disjoint_interior.symm.inter_eq,
     empty_union, inter_eq_self_of_subset_right t.root_subset_collar]

lemma support_subset : t.support ⊆ V := by
  rw[t.support_eq];exact union_subset t.collar.subset (t.offRoot_subset.trans sdiff_subset)

lemma isOpen_diff : IsOpen (V\t.support) := by
 rw[support, ←sdiff_sdiff]
 exact t.collar.isOpen_diff.sdiff t.grope.isCompact_support.isClosed

lemma tip_subset(i : t.grope.TipIndex) : (t.grope.boundaryAt i).image ⊆ t.support :=
  (t.grope.boundaryAt_in i).trans t.grope_subset

lemma interiorGerm_collar(i : t.grope.TipIndex) :
    InteriorGerm (t.grope.boundaryAt i) t.collar.collar := by
 rcases t.embedded.root_or_interior i with d|d
 · rw[d.2]
   refine t.collar.agrees.interiorGerm ?_ |>.congr t.root_agrees
   exact disjoint_left.mpr fun _ b c => (mem_ball_zero_iff.mp c).not_ge b
 exact InteriorGerm.of_closed_disjoint fun _ m => mem_of_superset (t.collar.isOpen_diff.mem_nhds
     (t.offRoot_subset (d m)))
    (fun _ j => j.2)

lemma interiorGerm_tip(i : t.grope.TipIndex) : InteriorGerm (t.grope.boundaryAt i) t.support :=
  InteriorGerm.union (t.interiorGerm_collar i) (t.embedded.interiorGerm_tip i)

end CollaredGrope

abbrev GropeFamily (I : Type) (V : Set ComplexPlanePair) := I→CollaredGrope V

namespace GropeFamily
variable {I : Type}[Finite I] (G : GropeFamily I V)

def TipIndex := Σi : I, (G i).grope.TipIndex

instance : Finite G.TipIndex := by unfold TipIndex; infer_instance

def tip (j : G.TipIndex) : FramedLoop := (G j.1).grope.boundaryAt j.2

def support:=⋃i, (G i).support

omit [Finite I] in lemma grope_subset (i:I):(G i).support⊆G.support:=subset_iUnion (fun j=>(G j).support) i
omit [Finite I] in lemma support_subset:G.support⊆V:=iUnion_subset fun i=>(G i).support_subset
lemma isOpen_diff (o : IsOpen V) : IsOpen (V\G.support) := by
 rw [show V\G.support = V ∩ (⋂i, V\(G i).support) by ext;simp [GropeFamily.support]; grind]
 exact o.inter (isOpen_iInter_of_finite fun i => (G i).isOpen_diff)

omit [Finite I] in lemma tip_subset (j:G.TipIndex):(G.tip j).image⊆G.support:= ((G j.1).tip_subset j.2).trans (G.grope_subset _)

def Disjoint : Prop := Pairwise (fun i j => _root_.Disjoint (G i).support (G j).support)

variable {G}

omit [Finite I] in lemma Disjoint.separated_tips (a:G.Disjoint):
    Pairwise (fun i j => SeparatedGerms (G.tip i) (G.tip j)) := by
 intro ⟨i, j⟩ ⟨k, l⟩ n
 by_cases e : i = k
 · subst k
   exact (G i).embedded.separated_tips (mt (congrArg _) n)
 exact .disj ((a e).mono ((G i).tip_subset _) ((G k).tip_subset _))

lemma Disjoint.interiorGerm_tip (a : G.Disjoint) (i : G.TipIndex) :
    InteriorGerm (G.tip i) G.support := by
 obtain ⟨i, j⟩ := i
 apply InteriorGerm.many
 intro k
 by_cases e : i = k
 · subst k
   exact (G i).interiorGerm_tip _
 exact InteriorGerm.of_closed_disjoint fun _ m =>
   let h := (G i).tip_subset j m
   mem_of_superset ((G k).isOpen_diff.mem_nhds (And.intro ((G i).support_subset h)
     (disjoint_left.mp (a e) h))) (fun _ i => i.2)

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma GeneralPosition.enlarge_fixed {X Y : Type}
    [TopologicalSpace X][SmoothRetract X][TopologicalSpace Y][SmoothRetract Y]
    {f : X→Y}{K L M : Set X}{T : Set (TestMap Y)}
    (h : GeneralPosition f K L T)(d : K∩L ⊆ M) : GeneralPosition f K M T :=
 ⟨h.smoothAt, fun _ i n => h.immersion _ i (fun l => n (d ⟨i, l⟩)),
    fun _ i _ j n => h.transverse_self _ i _ j (fun l => n (d ⟨i, l⟩)),
    fun _ i _ j _ k n => h.no_triple _ i _ j _ k (fun l => n (d ⟨i, l⟩)),
    fun _ i n => h.transverse_test _ i (fun l => n (d ⟨i, l⟩)),
    fun _ i n => h.no_triple_test _ i (fun l => n (d ⟨i, l⟩))⟩

variable {I : Type} {d : I→Surgery.ChartMap} {V : Set Surgery.ComplexPlanePair} {r : ℝ}

def Surgery.collarSamples (I : Type) (r : ℝ) : Set (I× ℂ) := univ×ˢclosedAnnulus r

def Surgery.EmbeddedCollars (d : I→ChartMap) (r : ℝ) (V : Set ComplexPlanePair) : Prop :=
  ∀p ∈ collarSamples I r, ∀q ∈ collarSamples I r,
    diskMap d p ∈ V→diskMap d p = diskMap d q→p = q

lemma Surgery.diskCap_indexedDisks (t : ∀i, DiskCap (d i) V)
    [TopologicalSpace I][SmoothRetract I][DiscreteTopology I]
    {p : I× ℂ}
    (m : p ∈ indexedDisks univ) :
   ImmersionAt (diskMap d) p := by
 rcases p with ⟨i, x⟩
 exact discreteRetract_immersionAt.mpr ((t i).thickeningAt m.2).immersionAt

lemma Surgery.EmbeddedCollars.perturb [Finite I]
   (h : EmbeddedCollars d r V) (a : 0 < r) (v : r < 1)
   (o : IsOpen V)
   (t : ∀i, DiskCap (d i) V) :
 ∃g, GenericDisks g univ V ∧ (∀i, AgreesNearCircle (g i) (d i)) ∧ (∀i, DiskCap (g i) V) := by
 let : TopologicalSpace I:=⊥
 let : DiscreteTopology I := ⟨rfl⟩
 let := discreteRetract I

 have u := indexedDisks_compact (A := (univ : Set I))
 have w : collarSamples I r ⊆ indexedDisks univ := prod_mono Subset.rfl (closedAnnulus_sub _)
 have y: GenericImmersion (diskMap d) (collarSamples I r) V:=⟨fun _ m=>diskCap_indexedDisks t (w m), fun p i q j n u e=>(n <| h p i q j u e).elim⟩
 have sky(p)(z : p ∈ indexedDisks univ) := (diskCap_indexedDisks t z).smoothAt
 let L:Set (I× ℂ):={u|r≤‖u.2‖}
 obtain ⟨b, j, -, l⟩ :=
   exists_smooth_support ((isClosed_le continuous_const continuous_snd.norm :
         IsClosed L).isOpen_compl)
 obtain ⟨S, _, _, _, n, c⟩ := exists_jetPerturbation (I× ℂ) (Ambient ComplexPlanePair)
 have g := eventually_generalPosition u countable_empty sky c j l
 let f := perturbFamily (diskMap d) n b
 have s (p)(z : p ∈ indexedDisks (univ : Set I)) : SmoothAt f (0, p) :=
   (regularPerturbationAt_zero (sky _ z) (c.smoothAt p) (j p)).smoothAt

 let G(i : I)(q : S×ComplexPlanePair) := d i q.2 + (f (q.1, i, q.2.1) - coreDisk (d i) q.2.1)
 have e(i x):G i (0,x)=d i x:=by simp[G,f,diskMap]
 have M(i : I) :
     ∀ᶠu in 𝓝 (0 : S), ∀x ∈ zeroSection closedUnitDisk, RegularAt (fun v => G i (u, v)) x := by
    apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds
        (isCompact_zeroSection isCompact_closedUnitDisk))
    intro x m
    have k := (t i).regular x m
    have y := s (i, x.1) ⟨trivial, m.1⟩
    have z := ((t i).thickeningAt m.1).immersionAt.smoothAt
    have sf : SmoothAt (G i) (0, x) := by
       have sk := k.smoothAt
       apply ((SmoothAt.snd _).compWith sk).add
       have yn : SmoothAt (fun q : S×ComplexPlanePair => f (q.1, i, q.2.1)) (0, x) :=
         ((SmoothAt.fst ((0 : S), x)).mk ((SmoothAt.away ((0 : S), x) i).mk ((SmoothAt.snd _).compWith (SmoothAt.fst _)))).compWith (g := f) y
       exact yn.sub (((SmoothAt.snd ((0 : S), x)).compWith (SmoothAt.fst _)).compWith
           (g := coreDisk (d i)) z)
    have h:RegularAt (fun v=>G i (0,v)) x:=by rw[funext (e i)];exact k
    exact (h.track sf).eventually.mono (fun w y => y.ofTrack (x := w.2))
 have y0 := (perturb_closeness sky c (fun x _ => j x))
 have d1 : r ≠ 0 := a.ne'
 have p0 := (isCompact_univ (X := I)).prod (isCompact_complexDisk r)
 have q : MapsTo (diskMap d) (univ×ˢcomplexDisk r) V :=
   fun p e => (t p.1).interior p.2 ((complexDisk_mem.mp e.2).trans_lt v)
 have z: univ ×ˢ complexDisk r⊆indexedDisks (univ:Set I):= fun _ e=>⟨trivial,mem_closedUnitDisk.mpr <| (complexDisk_mem.mp e.2).trans v.le⟩

 obtain ⟨u, ⟨mu, ax⟩, G0⟩ :=
   (((eventually_all.mpr M).and (y0.eventually (compactOpenNhds_open p0 z o q))).filter_mono inf_le_left |>.and g).exists
 let H (i : I)(x) := G i (u, x)
 have E:diskMap H=DifferentialTopology.perturb (diskMap d) n b u:=by funext p;simp[diskMap,H,G,coreDisk,f,waves]
 have l0 : EqOn b 0 L := fun p h => not_not.mp fun ne => l.le (@mem_support .. |>.mpr ne) h
 have cl : AgreesToFirstOrder (DifferentialTopology.perturb (diskMap d) n b u) (diskMap d) (collarSamples I r) := by

    have a' p (m : p ∈ collarSamples I r) : RegularPerturbationAt (diskMap d) n b u p :=
      ⟨y.immersion _ m|>.smoothAt, c.smoothAt _, j _,
       by rw[ambientPerturbation_of_zero _ _ _ (l0 m.2.1)]; exact SmoothAt.retract _,
       by rw[ambientPerturbation_of_zero _ _ _ (l0 m.2.1)];exact surjectiveDeriv_retract _⟩

    exact ⟨fun p m => (a' p m).smooth_slice, fun _ m => perturb_of_zero _ _ _ (l0 m.2.1),
        fun p m => (a' p m).deriv_eq_of_cutoff_zero (l0 m.2.1)⟩

 have sb : indexedDisks (univ : Set I)∩L ⊆ collarSamples I r :=
   fun _ m => ⟨trivial, m.2, mem_closedUnitDisk.mp m.1.2⟩
 have k := Surgery.GenericImmersion.clamped cl (G0.enlarge_fixed sb) y indexedDisks_hasDimension
 rw [←E] at k cl ax
 refine ⟨H, k.genericDisks (fun _ e => mu _ _ ⟨e.2, rfl⟩), ?_, ?_⟩

 · intro i
   refine eventually_nhdsSet_iff_forall.mpr ?_
   intro x m
   filter_upwards[continuousAt_fst.norm.tendsto (Ioi_mem_nhds ((rootCircle_iff.mp m).1.symm ▸ v))]
      with q e
   have m : f (u, i, q.1) = coreDisk (d i) q.1 :=
     perturb_of_zero _ _ u (l0 (x := (i, q.1)) (show r ≤ ‖q.1‖ from le_of_lt e))
   dsimp [H, G];rw[m, sub_self, add_zero]
 intro i
 refine ⟨mu i, fun x h => ?_⟩
 rcases le_total ‖x‖ r with d|d
 · exact ax (x := (i, x)) ⟨trivial, complexDisk_mem.mpr d⟩
 change diskMap H (i, x) ∈ V;rw [cl.eqOn ⟨trivial, d, h.le⟩];exact (t i).interior x h

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma closedAnnulus_pair
   {P : ℂ× ℂ→Prop}(h : ∀x ∈ unitCircleSet, ∀ y ∈ unitCircleSet, ∀ᶠz in 𝓝 (x, y), P z) :
   ∀ᶠr : ℝ in 𝓝 1, ∀u ∈ closedAnnulus r, ∀v ∈ closedAnnulus r, P (u, v) := by
 obtain ⟨a,e,c⟩:= Metric.eventually_nhds_iff.mp <|
    OAI.Topology.Compactness.eventually_forall_fiber (isCompact_closedUnitDisk.prod isCompact_closedUnitDisk) ((continuous_fst.norm.add continuous_snd.norm).continuousOn)
       (p := P) (y := 2)
        (by
          rintro ⟨x, y⟩ ⟨i, j⟩ k; dsimp at k
          refine (h _ (mem_unitCircleSet.mpr ?_) _ (mem_unitCircleSet.mpr ?_)).filter_mono
            nhdsWithin_le_nhds
          all_goals linarith[mem_closedUnitDisk.mp i, mem_closedUnitDisk.mp j])
 filter_upwards [lt_mem_nhds <| sub_lt_self (1:ℝ) (_root_.half_pos e)] with r i z w x y
 exact c (show dist (‖z‖+‖x‖) 2 < a by rw[Real.dist_eq,abs_lt];constructor <;>
       linarith [w.1, w.2, y.1, y.2]) _ ⟨mem_closedUnitDisk.mpr w.2, mem_closedUnitDisk.mpr y.2⟩ rfl

lemma InteriorGerm.avoids_on_annulus {g : FramedLoop} {V : Set ComplexPlanePair}
    (h : InteriorGerm g V) :
   ∀ᶠr : ℝ in 𝓝 1, ∀v ∈ closedAnnulus r,‖v‖ < 1→coreDisk g.chart v ∉ V :=
  closedAnnulus_close fun _ i => (h _ i).filter_mono nhdsWithin_le_nhds

variable {g h : FramedLoop} {f : ChartMap}

lemma SeparatedGerms.separated_on_annulus (d : SeparatedGerms g h) :
    ∀ᶠr : ℝ in 𝓝 1, ∀x ∈ closedAnnulus r, ∀y ∈ closedAnnulus r,
        ‖x‖ < 1→‖y‖ < 1→coreDisk g.chart x ≠ coreDisk h.chart y :=
  closedAnnulus_pair d

lemma FramedLoop.injectiveRegularOn_close (g : FramedLoop) :
   ∀ᶠr : ℝ in 𝓝 1, InjectiveRegularOn g.chart (zeroSection (closedAnnulus r)) := by
  obtain ⟨A, o, i, p⟩ := g.regular.exists_open_extension isCompact_rootCircle
  exact (zeroSection_close <| o.mem_nhdsSet.mpr i).mono fun _ d=>p.mono d

lemma FramedLoop.injOn_annulus(g : FramedLoop) :
    ∀ᶠr : ℝ in 𝓝 1, InjOn (coreDisk g.chart) (closedAnnulus r) :=
      g.injectiveRegularOn_close.mono fun _ p a i b j e =>
   congr_arg Prod.fst <| @p.inj (a,0) ⟨i,rfl⟩ (b,0) ⟨j,rfl⟩ e

lemma FramedLoop.annulus_mapsTo(g : FramedLoop) {U : Set ComplexPlanePair}
   (u : U∈𝓝ˢ g.image) :
    ∀ᶠr : ℝ in 𝓝 1, MapsTo g.chart (zeroSection (closedAnnulus r)) U :=
  zeroSection_close (mem_nhdsSet_iff_forall.mpr fun _ m =>
         (g.regular.smoothAt _ m).cont
          (mem_nhdsSet_iff_forall.mp u _ (mem_image_of_mem _ m)))

lemma AgreesNearCircle.close {f g : ChartMap} (h : AgreesNearCircle f g) :
   ∀ᶠr : ℝ in 𝓝 1, EqOn (coreDisk f) (coreDisk g) (closedAnnulus r) :=
     (zeroSection_close h).mono fun _ p _ m => p ⟨m, mem_singleton 0⟩

variable {J : Type}[Finite J] {z : J→FramedLoop} {d : J→ChartMap} {V : Set ComplexPlanePair}

/-- Caps entering the open set from outside have disjoint short collars inside it. -/
lemma intact_eventually
    (s : ∀j, AgreesNearCircle (d j) (z j).chart)
    (p : Pairwise (fun i j => SeparatedGerms (z i) (z j)))
    (w : ∀j, Disjoint (z j).image V) :
   ∀ᶠr : ℝ in 𝓝 1, EmbeddedCollars d r V := by
 filter_upwards [eventually_all.mpr fun i => (s i).close,
   eventually_all.mpr fun i => (z i).injOn_annulus,
   eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h : i ≠ j =>
     (p h).separated_on_annulus] with r f a D
 have l (i x) (m : x ∈ closedAnnulus r) (v : coreDisk (z i).chart x ∈ V) : ‖x‖ < 1 :=
    lt_of_le_of_ne m.2 fun e => disjoint_left.mp (w _)
      ((z i).base_unitCircleSet (mem_unitCircleSet.mpr e)) v
 rintro ⟨i, x⟩ t ⟨j, y⟩ u v h
 change coreDisk (d i) x = _ at h
 change coreDisk (d i) x ∈ V at v
 have b := (f i t.2).symm.trans (h.trans (f j u.2))
 rw[f i t.2] at v

 by_cases n : i = j
 · subst j
   exact Prod.ext rfl <| a _ t.2 u.2 b
 exact (D i j n x t.2 y u.2 (l _ _ t.2 v) (l _ _ u.2 (b ▸ v)) b).elim

end

end OAI.Geometry.DifferentialTopology.Surgery
