import OAI.Geometry.Skein.Projection.RelativePerturbation

/-!
For movies conical at the marked points and at infinity, compare truncations near the vertices and
at large time.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinkFamily
/-- Sweep theorem input (without normal-crossing assumptions). -/
structure UniformGluingData {n : ℕ} (C : LinkFamily n) (E Z : ℝ→FramedSurface) (a b d : ℝ) :
    Prop where
  start_neg : a < 0
  seam_pos : 0 < d
  seam_lt_end : d < b
  regular_before : ∀p ∈ unitSegment, RegularSlab E p a d
  background_bound : ∃K, IsClosed K ∧
        (∀i, C.centers i ∈ K ∧ ∀r ∈ Icc 0 d, C.copySupport r C.baseCenters i ⊆ K)
         ∧ ∀p ∈ unitSegment, ∀t ∈ Icc 0 d, Disjoint K ((E p).slice t).support
  separated : ∀r ∈ Icc (0 : ℝ) d, C.DisjointProjections r
  regular_after : ∀p ∈ unitSegment, RegularSlab Z p d b
  zeroOffSupport : ∀q, (E q).ZeroOffSupport
  empty_start : ∀p ∈ unitSegment, ((E p).slice a).support=∅
  agree_near_seam : ∀p ∈ unitSegment, ∀ᶠ z in 𝓝 (p, d), AgreeAtTime (E z.1+C.expandingSum) (Z z.1) z.2
  generic_end : ∀p ∈ unitSegment, (Z p).genericSlice b
  left : ∀t ∈ Icc a d, ((E 0).slice t).support=∅
  right : ∀t ∈ Icc a d, ((E 1).slice t).support=∅

variable {n : ℕ} {C : LinkFamily n} {E Z : ℝ→FramedSurface} {a b d : ℝ}

def CenterAbscissas (C : LinkFamily n) : Set ℝ := range fun i => (C.centers i).1

theorem UniformGluingData.terminal_maps_agree (k : UniformGluingData C E Z a b d)
    (y : GenericEndpoints C.CenterAbscissas E) :
   ∃i, ClosedMovieMap (Z 0) d b i ∧ ClosedMovieMap (Z 1) d b i := by
 obtain ⟨K, _, m, l⟩ := k.background_bound
 obtain ⟨w, s, e⟩ :
    ∃w : TransverseCenters n, (∀i, (C.baseCenters i).1 ≠ (w i).1) ∧
    ∀p ∈ unitSegment, ∀t ∈ Icc a d, ∀i, ∀v ∈ ((E p).slice t).support, v.2.1 ≠ (w i).1 := by
   obtain ⟨u, h⟩ :=
     ((compact_totalSlab isCompact_Icc k.regular_before).image continuous_snd.snd.snd.fst).bddAbove
   refine ⟨fun i => (max (C.baseCenters i).1 u+1, 0),
      fun i => ne_of_lt ((le_max_left ..).trans_lt (lt_add_one _)), ?_⟩
   intro p v t j i x l
   have a:x.2.1≤u:= h (mem_image_of_mem _ (show (p,t,x)∈{z|z.1∈unitSegment ∧ z.2∈(E z.1).slab a d} from ⟨v,j,l⟩))
   exact ne_of_lt (a.trans_lt ((le_max_right ..).trans_lt (lt_add_one _)))
 refine same_terminal_map (C := C) (w := w) ⟨fun p z => ?_, fun p z => ?_,
     fun p z => ?_⟩ k.left k.right

 · exact ⟨k.start_neg, k.seam_pos, k.seam_lt_end, k.regular_before p z,
     fun _ d _ u i => Disjoint.mono_right ((m i).2 _ u) (l p z _ d).symm,
     k.separated, k.regular_after p z, e p z, k.zeroOffSupport, k.empty_start p z, k.agree_near_seam p z, k.generic_end p z⟩
 · exact ⟨fun i => (y.busy _ z _ _).countable _ ⟨le_rfl, le_rfl⟩,
    fun i => ⟨s _,
       disjoint_left.mp (l p z _ ⟨le_rfl, k.seam_pos.le⟩) (m i).1,
       fun q => e _ z 0 ⟨k.start_neg.le, k.seam_pos.le⟩ _ _ q rfl⟩⟩

 by_contra t
 rw [not_frequently] at t
 obtain ⟨x, h⟩ :
     ∃x : ℚ, (x : ℝ) ∈ unitSegment ∧ ¬((x : ℝ) ∈ unitSegment ∧ RegularCenters C (E x)) := by

    rcases z.2.lt_or_eq with l|l
    · obtain ⟨i, _, _, h, _, _, _⟩ :=
        GenericProjection.exists_three_rationals p (t.and (show ∀ᶠ x in 𝓝 p,
              x < 1 from gt_mem_nhds l))
      exact ⟨i, ⟨z.1.trans h.1.le, h.2.2.le⟩, h.2.1⟩
    exact ⟨1, by rw[Rat.cast_one, ←l];exact ⟨z, t.self_of_nhds⟩⟩
 exact h.2 ⟨h.1, y.white _ h.1, fun i => y.pale _ h.1 _ (mem_range_self _)⟩

theorem UniformGluingData.shared (k : UniformGluingData C E Z a b d) :
  ∃i, ClosedMovieMap (Z 0) d b i ∧ ClosedMovieMap (Z 1) d b i := by
 obtain ⟨K, v, x, h⟩ := k.background_bound
 obtain ⟨f, q, s, n, l⟩ := perturb_relative (S := C.CenterAbscissas) (countable_range _)
    k.regular_before ⟨k.start_neg, k.seam_pos⟩ v (fun _ i => h _ i 0 ⟨le_rfl, k.seam_pos.le⟩)
 let T := fun p => (E p).pullback (f p)
 have spans(p)(u : p ∈ unitSegment)(z : SpaceTime)(r : z.1 ∈ Icc a d) : (f p z).1 ∈ Icc a d := by
   by_contra m
   have y : f p (f p z) = f p z :=
     l _ _ (.inr fun g => m ⟨g.1.le, g.2.trans_le (half_le_self k.seam_pos.le)|>.le⟩)
   exact m ((n p u).bijective.1 y|>.symm ▸ r)
 have z(p)(u : p ∈ unitSegment) (j : ∀t ∈ Icc a d, ((E p).slice t).support=∅)(t)(g : t ∈ Icc a d) :
   ((T p).slice t).support=∅:=eq_empty_of_forall_notMem fun z e =>
    (show (f p (t, z)).2 ∉ ((E p).slice (f p (t, z)).1).support from by simp [j _ (spans _ u (t, z) g)]) e

 refine UniformGluingData.terminal_maps_agree (a := a) (E := T) ?_ q
 refine ⟨k.start_neg, k.seam_pos, k.seam_lt_end, s,
   ⟨K, v, x, fun p i t y => ?_⟩, k.separated, k.regular_after,
    fun _ => (k.zeroOffSupport _).etch _, fun p i => ?_, fun p i => ?_,
    k.generic_end, z _ zero_mem_unitSegment k.left, z _ one_mem_unitSegment k.right⟩

 · apply disjoint_left.mpr
   intro a j r
   apply disjoint_left.mp (h p i t y) j
   change f p (t, a) ∈ (E p).support at r
   show (t, a) ∈ (E p).support
   rwa [l _ _ (.inl j)] at r
 · refine eq_empty_of_forall_notMem fun v b => ?_
   have h0:v∉((E p).slice a).support:=by simp [k.empty_start p i]
   exact h0 (show (a, v) ∈ (E p).support from l p (a, v) (.inr left_notMem_Ioo) ▸
       (show f p (a, v) ∈ _ from b))
 filter_upwards [k.agree_near_seam p i, continuousAt_snd.eventually
      (lt_mem_nhds (half_lt_self k.seam_pos) : ∀ᶠ t in 𝓝 d, d/2 < t)] with z m u
 refine ((show AgreeAtTime (T z.1) (E z.1) z.2 from ?_).add AgreeAtTime.refl).trans m
 rw [←FramedSurface.pullback_id (E z.1)]
 apply AgreeAtTime.etch
 exact fun _ => (continuousAt_fst.eventually (lt_mem_nhds u : ∀ᶠ t in 𝓝 z.2, d/2 < t)).mono
   fun _ d => l _ _ (.inr fun m => not_le_of_gt d m.2.le)

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace FramedSurface

def AgreeAt (W Z : FramedSurface) (x : SpaceTime) :=
  (x ∈ W.support ↔ x ∈ Z.support) ∧ W.conormal x = Z.conormal x

variable {W Z T : FramedSurface} {x : SpaceTime} {f g : SpaceTime→SpaceTime}

lemma AgreeAt.refl (W : FramedSurface) (x) : AgreeAt W W x := ⟨Iff.rfl, rfl⟩

lemma AgreeAt.trans (a : W.AgreeAt Z x) (b : Z.AgreeAt T x) : W.AgreeAt T x :=
  ⟨a.1.trans b.1, a.2.trans b.2⟩

lemma AgreeAt.symm (a : W.AgreeAt Z x) : Z.AgreeAt W x := ⟨a.1.symm, a.2.symm⟩

lemma AgreeAt.like (a : W.AgreeAt Z x) : (framedLocus W).AgreeAt (framedLocus Z) x :=
  ⟨a.1, fun _ => a.2⟩

lemma AgreeAt.etch (a : W.AgreeAt Z (f x)) (w : f=ᶠ[𝓝 x]g) :
   AgreeAt (W.pullback f) (Z.pullback g) x := by
   simp [AgreeAt, FramedSurface.pullback, w.fderiv_eq, ←w.self_of_nhds, a.2, a.1]

lemma AgreeAt.comp {f g : SpaceTime→SpaceTime} (W : FramedSurface)
 (d : DifferentiableAt ℝ f (g x))(e : DifferentiableAt ℝ g x) :
 AgreeAt ((W.pullback f).pullback g) (W.pullback (f ∘ g)) x := by
   exact ⟨Iff.rfl, by change _ = _ ∘L _;rw[fderiv_comp x d e];rfl⟩

/-- Keep on arbitrary subset, 0 outside. -/
def restrict (W : FramedSurface) (S : Set SpaceTime) : FramedSurface :=
  ⟨W.support∩S, S.piecewise W.conormal 0⟩

lemma restrict_inside {S} (p : x ∈ S) : AgreeAt (W.restrict S) W x :=
  ⟨and_iff_left p, piecewise_eq_of_mem S _ _ p⟩

lemma restrict_outside {S} (p : x ∉ S) : AgreeAt (W.restrict S) 0 x :=
  ⟨⟨fun v => (p v.2).elim, fun e => (notMem_empty x e).elim⟩, piecewise_eq_of_notMem S _ _ p⟩

lemma ZeroOffSupport.on {S} (w : W.ZeroOffSupport) : (W.restrict S).ZeroOffSupport := by
 intro x h
 by_cases e : x ∈ S
 · exact (restrict_inside e).2.trans (w x fun k => h ⟨k, e⟩)
 exact (restrict_outside e).2

lemma AgreeAt.add {A : FramedSurface} (a : AgreeAt W Z x) (b : AgreeAt T A x) :
    AgreeAt (W+T) (Z+A) x :=
 ⟨or_congr a.1 b.1, congrArg₂ (·+·) a.2 b.2⟩

lemma ZeroOffSupport.copy {W : FramedSurface} (a : ZeroOffSupport W) (p : x ∉ W.support) :
    AgreeAt W 0 x :=
  ⟨iff_of_false p (notMem_empty x), a x p⟩

lemma AgreeAt.new {W Z T : FramedSurface} (a : AgreeAt W Z x) (b : AgreeAt T 0 x) :
    AgreeAt (W+T) Z x := by
  simpa using a.add b

end FramedSurface

namespace GenericLink

def Cone (M : GenericLink) (y : Space) : FramedSurface :=
  (movingLink M id (fun _=>y)).restrict {x | 0<x.1}

lemma zeroOffSupport_cone (M : GenericLink) (y) : (M.Cone y).ZeroOffSupport :=
  (movingLink_zeroOffSupport _ _ _).on

def vertex(y : Space) : SpaceTime := (0, y)

variable {M : GenericLink} {y : Space}

lemma agrees_with_movingLink {t : ℝ} (d : 0 < t) :
    AgreeAtTime (M.Cone y) (movingLink M id (fun _ => y)) t :=
  fun _ => FramedSurface.restrict_inside d

lemma regularSlice_cone {t : ℝ} (d : 0 < t) :
    RegularSlice (fun _ : ℝ => M.Cone y) 0 t := by
 refine RegularSlice.congr
   (RegularSlice.movingLink (s := fun _ : ℝ => id) (f := fun _ _ => y) (M := M) (p := 0) d.ne'
      (Eventually.of_forall fun _ => contDiffAt_snd) (Eventually.of_forall fun _ => contDiffAt_const)) ?_
 exact (continuousAt_snd.eventually (lt_mem_nhds d)).mono fun _ h => (agrees_with_movingLink h).symm

lemma generic_cone {t : ℝ} (d : 0 < t) : (M.Cone y).genericSlice t := by
 unfold FramedSurface.genericSlice
 rw[(agrees_with_movingLink d).ends]
 exact generic_movingLink (p := (0 : ℝ)) (s := fun _ => id) (f := fun _ _ => y) d.ne'
   (Eventually.of_forall fun _ => contDiffAt_snd) (Eventually.of_forall fun _ => contDiffAt_const)

lemma shell {x : SpaceTime} (p : x ∈ (M.Cone y).support) :
   0 < x.1 ∧ ∃v ∈ M.curve.support, x.2 = x.1 • v+y :=
     ⟨p.2, (support_movingLink (s := id) (ne_of_gt p.2)).mp p.1⟩

lemma locally_contained (M : GenericLink) {y U} (v : U∈𝓝 y) :
     ∀ᶠ t in 𝓝 (0 : ℝ), (dilation t y '' M.curve.support) ⊆ U :=
  (UpperCompactAt.near_uniform (P := fun t u => dilation t y u ∈ U)
    M.regular.1 fun b _ =>
      ((continuous_fst.smul continuous_snd).add continuous_const).continuousAt.eventually
      (show U∈𝓝 ((0 : ℝ) • b+y) by simpa using v)
    ).mono (by rintro t h _ ⟨_,j,rfl⟩;exact h _ j)

lemma compact_bound_cone (M : GenericLink) (y : Space) (b : ℝ) :
    ∃H, IsCompact H ∧ ∀x ∈ (M.Cone y).support, x.1 ≤ b→x ∈ H :=
 ⟨(fun z : ℝ×Space => (z.1, z.1 • z.2+y)) '' (Icc (0 : ℝ) b ×ˢ M.curve.support),
    (isCompact_Icc.prod M.regular.1).image (by fun_prop),
    by
      intro x e g
      obtain ⟨i, v, h, k⟩ := shell e
      exact ⟨(x.1, v), ⟨⟨i.le, g⟩, h⟩, Prod.ext rfl k.symm⟩⟩

/-- Homothety centered at puncture. -/
def zoom (y v : Space) (k : ℝ) : SpaceTime→SpaceTime := fun x => k • (x-vertex y)+vertex v

lemma smooth_zoom (y v k) : ContDiff ℝ ∞ (zoom y v k) := by unfold zoom;fun_prop

def radialCoordinate(y : Space) : SpaceTime→Space := fun x => x.1⁻¹ • (x.2-y)

lemma smoothAt_radialCoordinate {x : SpaceTime} (p : 0 < x.1) {y} :
    ContDiffAt ℝ ∞ (radialCoordinate y) x := by
  unfold radialCoordinate; fun_prop (disch := exact p.ne')

lemma radial_pullback {x : SpaceTime} (p : 0 < x.1) :
    FramedSurface.AgreeAt (M.Cone y) (pullbackMovie M.curve (radialCoordinate y)) x := by
 refine (FramedSurface.restrict_inside p).trans ?_
 let j := spatialDilation (fun t => t⁻¹) (fun t => -(t⁻¹) • y)
 have h :Prod.snd ∘ j = radialCoordinate y := funext fun z=>by simp [radialCoordinate,j,spatialDilation,dilation,sub_eq_add_neg,smul_add]
 rw [←h]
 have m : j = (fun z : SpaceTime => (z.1, radialCoordinate y z)) :=
   funext fun _ => Prod.ext rfl (congrFun h _)
 have u:DifferentiableAt ℝ j x:=by rw[m]; exact differentiableAt_fst.prodMk ((smoothAt_radialCoordinate p).differentiableAt (by simp))
 exact ⟨Iff.rfl, by change _ = _ ∘L _;rw [fderiv_comp _ (by exact differentiableAt_snd) u];rfl⟩

lemma time_zoom (y v k) (x) : (zoom y v k x).1 = k*x.1 := by simp [zoom, vertex]

lemma radialCoordinate_dilation (y v : Space) {k : ℝ} (h : k ≠ 0) :
    radialCoordinate v ∘ zoom y v k=radialCoordinate y:=funext fun z=> by simp [zoom,radialCoordinate,vertex,smul_smul,h]

lemma scale {k : ℝ} (i : 0 < k) (M : GenericLink) (y v : Space) (x : SpaceTime) :
  FramedSurface.AgreeAt ((M.Cone v).pullback (zoom y v k)) (M.Cone y) x := by
 by_cases u : 0 < x.1
 · have w:0<(zoom y v k x).1:=by rw[time_zoom];exact mul_pos i u
   refine ((radial_pullback w).etch EventuallyEq.rfl).trans
     ((show FramedSurface.AgreeAt ((pullbackMovie M.curve (radialCoordinate v)).pullback _)
         (pullbackMovie M.curve (radialCoordinate y)) x from ?_).trans (radial_pullback u).symm)
   rw [←radialCoordinate_dilation y v i.ne']
   exact ⟨Iff.rfl,by change _=_ ∘L _;rw [fderiv_comp _ ((smoothAt_radialCoordinate w).differentiableAt (by simp))
                  ((smooth_zoom y v k).differentiable (by simp) _)];rfl⟩
 have h:¬0<(zoom y v k x).1:=by simpa [time_zoom,i] using u
 exact FramedSurface.AgreeAt.trans
   (((M.zeroOffSupport_cone v).etch _).copy (fun g => h (shell g).1))
   ((M.zeroOffSupport_cone y).copy (fun g => u (shell g).1)).symm

end GenericLink

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinkFamily

structure ConicalMovie {n} (C : LinkFamily n) (N : GenericLink) (W : FramedSurface) : Prop where
 zeroOffSupport : W.ZeroOffSupport
 regularOffVertices (x)(free : ∀i, x ≠ GenericLink.vertex (C.centers i)) : FramedLocus.RegularAt (fun _ : ℝ => framedLocus W) 0 x
 agreesNearVertex (i) : ∀ᶠ x in 𝓝 (GenericLink.vertex (C.centers i)), W.AgreeAt ((C.links i).Cone (C.centers i)) x
 agreesAtInfinity : ∀ᶠ x in cocompact SpaceTime, W.AgreeAt (N.Cone 0) x

structure PositiveConicalMovie {n} (C : LinkFamily n) (N : GenericLink) (W : FramedSurface) :
    Prop extends C.ConicalMovie N W where
 positive (x : SpaceTime)(e : x ∈ W.support) : 0 < x.1

structure ConicalIsotopy {n} (C : LinkFamily n) (N : GenericLink) (σ : ℝ→FramedSurface) : Prop where
 zeroOffSupport(p) : (σ p).ZeroOffSupport
 regularOffVertices(p)(u : p ∈ unitSegment)(x)(free : ∀i, x ≠ GenericLink.vertex (C.centers i)) :
   FramedLocus.RegularAt (fun q => framedLocus (σ q)) p x
 agreesNearVertex(p)(u : p ∈ unitSegment)(i) :
   ∀ᶠ z in 𝓝 (p, GenericLink.vertex (C.centers i)), (σ z.1).AgreeAt ((C.links i).Cone (C.centers i)) z.2
 agreesAtInfinity : ∀ᶠ x in cocompact SpaceTime, ∀p, (σ p).AgreeAt (N.Cone 0) x

variable {n : ℕ} {C : LinkFamily n} {N : GenericLink} {σ : ℝ→FramedSurface} {W : FramedSurface}
open GenericLink

lemma ConicalMovie.conicalIsotopy (w : C.ConicalMovie N W) : C.ConicalIsotopy N (fun _ => W) :=
 ⟨fun _ => w.zeroOffSupport,
  fun _ _ x f => (w.regularOffVertices x f).pull (r := fun _ => 0)
    (Eventually.of_forall fun _ => contDiffAt_const),
  fun _ _ i => continuousAt_snd.eventually (w.agreesNearVertex i),
  w.agreesAtInfinity.mono fun _ e _ => e⟩

variable (w : C.ConicalIsotopy N σ)

include w in
lemma ConicalIsotopy.agrees_atTop : ∀ᶠ t in atTop, ∀p, AgreeAtTime (σ p) (N.Cone 0) t := by
 obtain ⟨K, j, m⟩ := mem_cocompact.mp w.agreesAtInfinity
 obtain ⟨d, u⟩ := (j.image continuous_fst).bddAbove
 filter_upwards [eventually_gt_atTop d] with t z p v
 refine show (σ p).AgreeAt (N.Cone 0) (t, v) from m (show (t, v) ∈ Kᶜ from ?_) p
 exact fun n => (not_le.mpr z) (u (mem_image_of_mem _ n))

lemma ConicalIsotopy.generic_atTop (w : C.ConicalIsotopy N σ) :
    ∀ᶠ t in atTop, ∀p, (σ p).genericSlice t := by
 filter_upwards [w.agrees_atTop, eventually_gt_atTop (0 : ℝ)] with t j m p
 exact show FramedCurve.generic _ from ((j p).ends) ▸
   (show (N.Cone 0|>.slice t).generic from generic_cone m)

include w
lemma ConicalIsotopy.compact_boundBelow (b : ℝ) :
    ∃H, IsCompact H ∧ ∀p, ∀x ∈ (σ p).support, x.1 ≤ b→ x ∈ H := by
 obtain ⟨K, j, u⟩ := mem_cocompact.mp w.agreesAtInfinity
 obtain ⟨L, e, l⟩ := N.compact_bound_cone 0 b
 exact ⟨K∪L, j.union e, fun p x m a => or_iff_not_imp_left.mpr fun h => l x ((u h p).1.mp m) a⟩

lemma ConicalIsotopy.local_compact_bound (t : ℝ) (p : ℝ) :
 ∃K, IsCompact K ∧ ∀ᶠ z in 𝓝 (p, t), ((σ z.1).slice z.2).support ⊆ K := by
 obtain ⟨H, j, k⟩ := w.compact_boundBelow (t+1)
 exact ⟨Prod.snd '' H, j.image continuous_snd,
   (continuousAt_snd.eventually (gt_mem_nhds (lt_add_one t) : ∀ᶠ t' in 𝓝 t, t' < t+1)).mono
    (fun _ h _ v => mem_image_of_mem _ (k _ _ v h.le))⟩

lemma ConicalIsotopy.regularSlice {t p : ℝ} (m : p ∈ unitSegment) (h : t ≠ 0) :
    RegularSlice σ p t :=
 RegularSlice.of_framedLocus (fun _ => w.regularOffVertices _ m _
     (fun _ n => h (congrArg Prod.fst n))) (w.local_compact_bound t p)

omit w
lemma ConicalMovie.regularSlice {W : FramedSurface} (k : C.ConicalMovie N W) {t : ℝ} (m : t ≠ 0) :
 RegularSlice (fun _ : ℝ => W) 0 t := k.conicalIsotopy.regularSlice zero_mem_unitSegment m

def cones (C : LinkFamily n) : FramedSurface:=∑i : Fin n, (C.links i).Cone (C.centers i)

lemma agrees_with_expandingSum {t : ℝ} (d : 0 < t) (C : LinkFamily n) :
    AgreeAtTime C.cones C.expandingSum t := by
 unfold cones expandingSum movingSum
 exact AgreeAtTime.sum _ (fun _ => agrees_with_movingLink d)

lemma zeroOffSupport_cones (C : LinkFamily n) : C.cones.ZeroOffSupport :=
 FramedSurface.ZeroOffSupport.sum _ _ fun _ => zeroOffSupport_cone _ _

lemma locally_avoids_vertex {x y : Space} (M : GenericLink) (u : x ≠ y) :
 ∀ᶠ z in 𝓝 (GenericLink.vertex y), z ∉ (M.Cone x).support := by
 obtain ⟨U, V, o, p, h, k, d⟩ := t2_separation u
 exact ((continuousAt_fst.eventually (M.locally_contained (o.mem_nhds h))).and
    (continuousAt_snd.eventually (p.eventually_mem k))).mono fun z i a=>by
       obtain ⟨_, r, b, e⟩ := shell a
       exact disjoint_left.mp d (i.1 ⟨r, b, e.symm⟩) i.2

lemma agrees_with_single_cone(i) (x : SpaceTime) (m : ∀j, j ≠ i→ x ∉
      ((C.links j).Cone (C.centers j)).support) :
    C.cones.AgreeAt ((C.links i).Cone (C.centers i)) x := by
 unfold cones
 simp only [FramedSurface.AgreeAt, FramedSurface.mem_support_sum,
     FramedSurface.conormal_sum_eq_single _ _ (fun _ => zeroOffSupport_cone _ _) i
     (Finset.mem_univ _) x (show ∀j ∈ Finset.univ, j ≠ i→_ from fun j _ => m j)]
 refine ⟨⟨?_, fun g => ⟨_, Finset.mem_univ _, g⟩⟩, trivial⟩
 rintro ⟨j, _, e⟩
 obtain rfl : j = i := by_contra fun g => m _ g e
 exact e

lemma agrees_near_vertex(C : LinkFamily n) (i) :
 ∀ᶠ z in 𝓝 (GenericLink.vertex (C.centers i)), C.cones.AgreeAt ((C.links i).Cone (C.centers i)) z :=
 (eventually_all.mpr (fun j => (eventually_all.mpr fun g : j ≠ i =>
    locally_avoids_vertex (C.links j) (show C.centers j ≠ C.centers i from fun e => C.distinct_x.ne g (congrArg _ e))))).mono fun _ h => agrees_with_single_cone i _ h

include w in
lemma ConicalIsotopy.agrees_near_vertex {p : ℝ} (u : p ∈ unitSegment) (i : Fin n) :
 ∀ᶠ z in 𝓝 (p, GenericLink.vertex (C.centers i)), (σ z.1).AgreeAt C.cones z.2 :=
 ((w.agreesNearVertex p u i).and (continuousAt_snd.eventually (LinkFamily.agrees_near_vertex C i))).mono
    (fun _ e => e.1.trans e.2.symm)

variable (C)

lemma locally_contained_in {U : Set Space} (h : ∀i, U∈𝓝 (C.centers i)) :
   ∀ᶠ t in 𝓝 (0 : ℝ), (∀i, C.copySupport t C.baseCenters i ⊆ U) ∧ (C.cones.slice t).support ⊆
     U := by
 have u : ∀ᶠ t in 𝓝 (0 : ℝ), ∀i, C.copySupport t C.baseCenters i ⊆ U :=
   eventually_all.mpr fun i => (C.links i).locally_contained (h i)
 unfold cones
 refine u.mono fun t g => ⟨g, fun x m => ?_⟩
 obtain ⟨i, _, n⟩ := (FramedSurface.mem_support_sum ..).mp m
 obtain ⟨_, v, p, q⟩ := shell n
 exact g i ⟨v, p, q.symm⟩

variable {C}

include w in
lemma ConicalIsotopy.uniformConeNeighborhood :
    ∃A T K, IsOpen A ∧ unitSegment ⊆ A ∧ IsOpen T ∧ (0 : ℝ) ∈ T ∧
    IsClosed K ∧ range C.centers ⊆ interior K ∧
    ∀p ∈ A, ∀t ∈ T, ∀v ∈ K, (σ p).AgreeAt C.cones (t, v) := by
 let D:={z:ℝ×SpaceTime | (σ z.1).AgreeAt C.cones z.2}
 have h : unitSegment ×ˢ ({0} ×ˢ range C.centers) ⊆ interior D := by
   rintro ⟨p, t, v⟩ ⟨u, g, i, e⟩
   change _ = v at e; subst v; change t ∈ {(0 : ℝ)} at g
   cases Set.mem_singleton_iff.mp g
   exact mem_interior_iff_mem_nhds.mpr (w.agrees_near_vertex u i)

 have d : IsCompact (range C.centers) := (finite_range _).isCompact
 obtain ⟨A, V, o, m, u, k, l⟩ :=
   generalized_tube_lemma isCompact_Icc (isCompact_singleton.prod d) isOpen_interior h
 obtain ⟨I, K, r, s, b, c, q⟩ := generalized_tube_lemma isCompact_singleton d m k
 -- Shrink via normal spaces.
 obtain ⟨L, a, n, h'⟩ := normal_exists_closure_subset d.isClosed s c
 exact ⟨A, I, closure L, o, u, r, b (mem_singleton _), isClosed_closure,
      n.trans (fun _ e => mem_interior_iff_mem_nhds.mpr (mem_of_superset (a.mem_nhds e) subset_closure)),
      fun p i t j v e => show (p, t, v) ∈ D from interior_subset (s := D) (l ⟨i, q ⟨j, h' e⟩⟩)⟩

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinkFamily
variable {n : ℕ} {C : LinkFamily n} {N : GenericLink} {W : FramedSurface}

lemma PositiveConicalMovie.eventually_subset (k : C.PositiveConicalMovie N W) {U : Set Space}
    (o : IsOpen U) (h : range C.centers ⊆ U) :
 ∀ᶠ t in 𝓝 (0 : ℝ), (W.slice t).support ⊆ U := by
 obtain ⟨K, u, e⟩ := k.toConicalMovie.conicalIsotopy.local_compact_bound 0 0
 have s : ∀v : Space, ∀ᶠ x in 𝓝 ((0 : ℝ), v), x ∈ W.support→x.2 ∈ U := by
   intro v
   by_cases m : v ∈ U
   · exact (continuousAt_snd.eventually (o.eventually_mem m)).mono fun _ i _ => i
   have g := k.regularOffVertices (0, v) (fun i r => m (h ⟨i, (congrArg Prod.snd r).symm⟩))
   exact ((continuousAt_const (y := 0) |>.prodMk continuousAt_id).eventually
       (g.away (fun v => lt_irrefl _ (k.positive _ v)))).mono fun _ i v => (i v).elim
 exact ((UpperCompactAt.near_uniform (P := fun t v => (t, v) ∈ W.support → v ∈
         U) u fun v _ => s v).and
        ((continuousAt_const.prodMk continuousAt_id).eventually e)).mono fun _ i _ v => i.1 _ (i.2 v) v

lemma PositiveConicalMovie.agrees_near_zero (k : C.PositiveConicalMovie N W) :
    ∀ᶠ t in 𝓝 (0 : ℝ), AgreeAtTime W C.cones t := by
 obtain ⟨A, T, K, _, j, m, i, _, y, g⟩ := k.toConicalMovie.conicalIsotopy.uniformConeNeighborhood
 filter_upwards [m.mem_nhds i, k.eventually_subset isOpen_interior y, C.locally_contained_in
    (fun i => isOpen_interior.mem_nhds (y (mem_range_self i)))] with t e v u z
 by_cases n : z ∈ K
 · exact g _ (j zero_mem_unitSegment) _ e _ n
 exact (k.zeroOffSupport.copy (fun h => n (interior_subset (v h)))).trans
    (C.zeroOffSupport_cones.copy (fun h => n (interior_subset (u.2 h)))).symm

lemma PositiveConicalMovie.generic_near_zero (k : C.PositiveConicalMovie N W) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), W.genericSlice t := by
 filter_upwards [k.agrees_near_zero.filter_mono nhdsWithin_le_nhds,
     C.locally_disjoint_projections.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t y z h
 have h : 0 < t := h
 change FramedCurve.generic _
 rw[y.ends, (C.agrees_with_expandingSum h).ends]
 exact generic_movingSum (J := ℝ) (ρ := fun _ => id) (u := fun _ _ => C.baseCenters) (t := t)
   (p := 0) C h.ne'
    z (Eventually.of_forall fun _ => contDiffAt_snd)
      (Eventually.of_forall fun _ => contDiffAt_const)

end LinkFamily

def LimitingMovieMap (W : FramedSurface) (i : ClosedMap) : Prop :=
  ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, ClosedMovieMap W a b i

variable {i j : ClosedMap} {a b c d : ℝ} {W : FramedSurface}

lemma LimitingMovieMap.unique(h : LimitingMovieMap W i) (k : LimitingMovieMap W j) :
    i.Homotopic j := by
 obtain ⟨_, m, n⟩ := (h.and k).exists
 obtain ⟨_, u, v⟩ := (m.and n).exists
 exact u.unique v

lemma LimitingMovieMap.resp(h : LimitingMovieMap W i) (k : i.Homotopic j) : LimitingMovieMap W j :=
  h.mono fun _ g => g.mono fun _ e => e.congr k

structure GenericEnds(W : FramedSurface) (a b : ℝ) : Prop where
 span : a ∈ Ioo 0 b
 left : ∀t ∈ Ioc 0 a, W.genericSlice t
 right : ∀t ∈ Ici b, W.genericSlice t

abbrev regularPositiveSlices (W : FramedSurface) := ∀t > 0, RegularSlice (fun _ : ℝ => W) 0 t

lemma GenericEnds.still (h : GenericEnds W a b) (k : regularPositiveSlices W) :
    AdmissibleMovie W a b :=
  ⟨fun _ e => k _ (h.span.1.trans_le e.1), h.span.2,
    h.left _ ⟨h.span.1, le_rfl⟩, h.right _ self_mem_Ici⟩

lemma ClosedMovieMap.limitingMovieMap (m : ClosedMovieMap W a b i) (h : GenericEnds W a b)
    (k : regularPositiveSlices W) (z : W.ZeroOffSupport) :
    LimitingMovieMap W i := by
 have q := h.span
 filter_upwards [(Ioo_mem_nhdsGT q.1 :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 a)] with t v
 obtain ⟨e, n⟩ :=
   (ClosedMovieMap.identity_of_constant (a := t) (b := a) (fun _ y => k _ (v.1.trans_le y.1)) v.2
   (fun p y => h.left p ⟨v.1.trans_le y.1, y.2⟩) (z.framedCurve t)).compose m
 change closedWord _ = _ at e
 rw[e, MovieMap.identity_comp] at n
 filter_upwards [eventually_gt_atTop b] with u w
 obtain ⟨f, r⟩ :=
   n.compose (ClosedMovieMap.identity_of_constant (fun _ y => k _ ((q.1.trans q.2).trans_le y.1)) w
   (fun p y => h.right p y.1) (z.framedCurve b))
 change _ = closedWord _ at f
 rwa [←f, MovieMap.comp_identity] at r

lemma LimitingMovieMap.closedMovieMap (m : LimitingMovieMap W i) (h : GenericEnds W a b)
    (k : regularPositiveSlices W) (z : W.ZeroOffSupport) :
    ClosedMovieMap W a b i := by
 obtain ⟨j, p⟩ := ClosedMovieMap.exists_map (h.still k)
 exact p.congr ((p.limitingMovieMap h k z).unique m)

variable {n} {C : LinkFamily n} {N : GenericLink}

lemma LinkFamily.ConicalMovie.upperCompactAt(h : C.ConicalMovie N W) : regularPositiveSlices W :=
  fun _ m => h.regularSlice m.ne'

lemma eventually_Ioc{P : ℝ→Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t) :
   ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀s ∈ Ioc 0 t, P s := by
   obtain ⟨a, y, m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
   exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨a, y, fun _ q _ r => m ⟨r.1, r.2.trans_lt q.2⟩⟩

lemma LinkFamily.PositiveConicalMovie.genericEnds(h : C.PositiveConicalMovie N W) :
     ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, GenericEnds W a b := by
 obtain ⟨t, s⟩ := eventually_atTop.1 h.toConicalMovie.conicalIsotopy.generic_atTop
 filter_upwards [eventually_Ioc h.generic_near_zero, self_mem_nhdsWithin] with a j e
 exact ((eventually_ge_atTop t).and (eventually_gt_atTop a)).mono fun b m =>
      ⟨⟨e, m.2⟩, j, fun _ y => s _ (m.1.trans y) 0⟩

lemma LinkFamily.PositiveConicalMovie.exists_limitingMap(h : C.PositiveConicalMovie N W) :
    ∃i, LimitingMovieMap W i := by
 obtain ⟨a, j⟩ := h.genericEnds.exists
 obtain ⟨b, m⟩ := j.exists
 obtain ⟨i, u⟩ := ClosedMovieMap.exists_map (m.still h.toConicalMovie.upperCompactAt)
 exact ⟨i, u.limitingMovieMap m h.toConicalMovie.upperCompactAt h.zeroOffSupport⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinkFamily
variable {n : ℕ} {C : LinkFamily n} {N : GenericLink} {W : FramedSurface} {σ : ℝ→FramedSurface}

def outsideCones (σ : ℝ→FramedSurface) (K : Set Space) (p : ℝ) : FramedSurface :=
  (σ p).restrict {x | x.1<0 ∨ x.2∉K}

structure UniformConeNeighborhood (C : LinkFamily n) (σ : ℝ→FramedSurface) (A T : Set ℝ)
    (K : Set Space) :
    Prop where
  open_parameterSet : IsOpen A
  contains_segment : unitSegment ⊆ A
  open_timeSet : IsOpen T
  zero_mem : (0 : ℝ) ∈ T
  closed_region : IsClosed K
  centers_mem : range C.centers ⊆ interior K
  agrees : ∀p ∈ A, ∀t ∈ T, ∀v ∈ K, (σ p).AgreeAt C.cones (t, v)
  contains_cones : ∀t ∈ T, (∀i, C.copySupport t C.baseCenters i ⊆ interior K) ∧ (C.cones.slice t).support ⊆ interior K

lemma ConicalIsotopy.exists_uniform_neighborhood (w : C.ConicalIsotopy N σ) :
    ∃A T K, UniformConeNeighborhood C σ A T K := by
 obtain ⟨A, T, K, v, p, q, r, l, h, d⟩ := w.uniformConeNeighborhood
 obtain ⟨U, a, b, c⟩ := mem_nhds_iff.mp (C.locally_contained_in
    (fun i => isOpen_interior.mem_nhds (h (mem_range_self _))))
 exact ⟨A, T∩U, K, v, p, q.inter b, ⟨r, c⟩, l, h,
   fun e m x i => d e m x i.1,
   fun _ s => a s.2⟩

lemma cones_empty_nonpositive {t : ℝ} (C : LinkFamily n) (d : t ≤ 0) : AgreeAtTime C.cones 0 t := by
 unfold cones
 have i(i) : AgreeAtTime ((C.links i).Cone (C.centers i)) 0 t :=
   fun _ => FramedSurface.restrict_outside (not_lt_of_ge d)
 simpa using (AgreeAtTime.sum Finset.univ i)

variable {A T : Set ℝ} {K : Set Space}

lemma UniformConeNeighborhood.excluded (s : UniformConeNeighborhood C σ A T K) {p t v} (k : p ∈ A)
    (l : t ∈ T) (i : v ∈ K) :
   (outsideCones σ K p).AgreeAt 0 (t, v) := by
 rcases lt_or_ge t 0 with d|d
 · exact FramedSurface.AgreeAt.trans (FramedSurface.restrict_inside (Or.inl d))
     ((s.agrees p k t l v i).trans (cones_empty_nonpositive C d.le v))
 exact FramedSurface.restrict_outside (not_or.mpr ⟨not_lt.mpr d, not_not.mpr i⟩)

lemma UniformConeNeighborhood.regularSlice (s : UniformConeNeighborhood C σ A T K)
    (w : C.ConicalIsotopy N σ) {p t} (k : p ∈ unitSegment) (l : t < 0 ∨ t ∈ T) :
    RegularSlice (outsideCones σ K) p t := by
  obtain ⟨H, j, n⟩ := w.local_compact_bound t p
  refine RegularSlice.of_framedLocus (fun v => ?_) ⟨H, j, n.mono fun _ u _ q => u q.1⟩
  rcases l with e|e
  · exact (w.regularOffVertices p k _ (fun _ x=>ne_of_lt e (congrArg Prod.fst x))).like <|
      (continuousAt_snd.fst.eventually (gt_mem_nhds e : ∀ᶠ y in 𝓝 t, y < 0)).mono fun _ h =>
        FramedSurface.AgreeAt.like (FramedSurface.AgreeAt.symm (FramedSurface.restrict_inside (Or.inl h)))

  by_cases i : v ∈ interior K
  · refine ((RegularSlice.zero (p := p) (t := t)).framedLocus v).like ?_
    filter_upwards [continuousAt_fst.eventually (s.open_parameterSet.eventually_mem
          (s.contains_segment k)),
      continuousAt_snd.fst.eventually (s.open_timeSet.eventually_mem e),
      continuousAt_snd.snd.eventually (isOpen_interior.eventually_mem i)] with z x y g
    exact (s.excluded x y (interior_subset g)).symm.like
  have y :=
    w.regularOffVertices _ k (t, v) (fun b z => i (s.centers_mem ⟨b, (congrArg Prod.snd z).symm⟩))

  by_cases f : v ∈ K
  · have h : (t, v) ∉ (σ p).support := fun m => i ((s.contains_cones t e).2
        ((s.agrees p (s.contains_segment k) t e v f).1.mp m))
    refine y.like ((y.away h).mono fun z u => ⟨iff_of_false u (fun a => u a.1),
          fun d => (u d).elim⟩)
  exact y.like ((continuousAt_snd.snd.eventually (s.closed_region.isOpen_compl.eventually_mem
          (show v ∈ Kᶜ from f))).mono
      fun _ u => FramedSurface.AgreeAt.like (FramedSurface.AgreeAt.symm (FramedSurface.restrict_inside (Or.inr u))))

lemma UniformConeNeighborhood.agreeAtTime(s : UniformConeNeighborhood C σ A T K) {p t} (k : p ∈ A)
    (g : t ∈ T) :
   AgreeAtTime (outsideCones σ K p + C.cones) (σ p) t := by
 intro x
 by_cases e : x ∈ K
 · rw[add_comm]
   exact (FramedSurface.AgreeAt.new ((s.agrees p k t g x e).symm) (s.excluded k g e))
 exact FramedSurface.AgreeAt.new (FramedSurface.restrict_inside (Or.inr e))
   (C.zeroOffSupport_cones.copy
    (fun h => e (interior_subset ((s.contains_cones t g).2 h))))

theorem ConicalIsotopy.common_limitingMap (w : C.ConicalIsotopy N σ)
  (v : C.PositiveConicalMovie N (σ 0))(m : C.PositiveConicalMovie N (σ 1)) :
    ∃i, LimitingMovieMap (σ 0) i ∧ LimitingMovieMap (σ 1) i := by
 obtain ⟨A, T, K, s⟩ := w.exists_uniform_neighborhood
 have l := s.open_timeSet.mem_nhds s.zero_mem
 have hit : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀r ∈ Icc 0 d, C.DisjointProjections r ∧
      r ∈ T ∧ AgreeAtTime (σ 0) C.cones r ∧ AgreeAtTime (σ 1) C.cones r := by
    have g : ∀ᶠ t in 𝓝 (0 : ℝ), C.DisjointProjections t ∧ t ∈ T ∧
       AgreeAtTime (σ 0) C.cones t ∧ AgreeAtTime (σ 1) C.cones t :=
       C.locally_disjoint_projections.and ((show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ T from l).and (v.agrees_near_zero.and m.agrees_near_zero))
    refine (eventually_Ioc (g.filter_mono nhdsWithin_le_nhds)).mono ?_
    intro a h x y
    rcases y.1.lt_or_eq with e|e
    · exact h _ ⟨e, y.2⟩
    exact e ▸ g.self_of_nhds
 obtain ⟨d, z, h, k⟩ := (hit.and (v.genericEnds.and m.genericEnds)).exists
 obtain ⟨b, n, f, c⟩ := (w.generic_atTop.and (h.and k)).exists
 have j := z d (right_mem_Icc.mpr f.span.1.le)

 obtain ⟨a, u, p⟩ : ∃a : ℝ, a < 0 ∧ ∀p, ((σ p).slice a).support = ∅:=by
    obtain ⟨H, i, y⟩ := w.compact_boundBelow 0
    obtain ⟨g, n⟩ := (i.image continuous_fst).bddBelow
    obtain ⟨a, m⟩ := exists_lt (min 0 g)
    exact ⟨a, (lt_min_iff.mp m).1, fun p => eq_empty_of_forall_notMem
       (fun x e => not_lt_of_ge (n (mem_image_of_mem _ (y _ _ e (lt_min_iff.mp m).1.le))) (lt_min_iff.mp m).2)⟩
 have r : ∀p, C.PositiveConicalMovie N (σ p) → (∀t ∈ Icc 0 d, AgreeAtTime (σ p) C.cones t) →
      ∀t ∈ Icc a d, ((outsideCones σ K p).slice t).support=∅:=
    fun p q y t e => eq_empty_of_forall_notMem fun v i => by
      have x := q.positive (t, v) i.1
      have g : t ∈ Icc 0 d := ⟨x.le, e.2⟩
      exact i.2.elim (not_lt_of_ge x.le) (fun b => b (interior_subset
       ((s.contains_cones t (z t g).2.1).2 ((y _ g v).1.mp i.1))))
 have l : UniformGluingData C (outsideCones σ K) σ a b d :=
  ⟨u, f.span.1, f.span.2, fun _ x _ y => s.regularSlice w x (Classical.or_iff_not_imp_left.mpr
    fun v => (z _ ⟨le_of_not_gt v, y.2⟩).2.1),
   ⟨K, s.closed_region, fun i => ⟨interior_subset (s.centers_mem (mem_range_self i)), fun t e =>
     ((s.contains_cones _ (z t e).2.1).1 i).trans interior_subset⟩, fun q h _ e =>
       disjoint_left.mpr fun y j => mt (s.excluded (s.contains_segment h) (z _ e).2.1 j).1.mp (notMem_empty _)⟩,
   fun _ x => (z _ x).1,
   fun _ y _ e => w.regularSlice y (f.span.1.trans_le e.1).ne', fun _ => (w.zeroOffSupport _).on,
   fun q _ => eq_empty_of_forall_notMem fun v t => (notMem_empty _ ((p q) ▸ (show v ∈ ((σ q).slice a).support from t.1))),
   fun q x => by
     filter_upwards [continuousAt_fst.eventually (s.open_parameterSet.eventually_mem
           (s.contains_segment x)),
        continuousAt_snd.eventually (s.open_timeSet.eventually_mem j.2.1),
        continuousAt_snd.eventually (lt_mem_nhds f.span.1 : ∀ᶠ z in 𝓝 d, 0 < z)] with z v k u
     exact (AgreeAtTime.add AgreeAtTime.refl (C.agrees_with_expandingSum u).symm).trans
       (s.agreeAtTime v k),
   fun p _ => n p, r _ v (fun _ y => (z _ y).2.2.1), r _ m (fun _ y => (z _ y).2.2.2)⟩
 obtain ⟨i, y, e⟩ := l.shared
 exact ⟨i, y.limitingMovieMap f v.toConicalMovie.upperCompactAt v.zeroOffSupport,
     e.limitingMovieMap c m.toConicalMovie.upperCompactAt m.zeroOffSupport⟩

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinkFamily
variable {n r : ℕ} {C : LinkFamily n} {B : LinkFamily r} {N : GenericLink} {W : FramedSurface}
  {f : ℝ→SpaceTime→SpaceTime}
open GenericLink

lemma conicalIsotopy_pullback (k : C.ConicalMovie N W) (π : Fin r ≃ Fin n)
 (h : ∀i, C.links (π i) = B.links i)
 (d : DiffeomorphismFamily f)
 (large : ∀ᶠ x in cocompact SpaceTime, ∀p, f p x = x)
 (l : ∀p ∈ unitSegment, ∀i, ∃u : ℝ→ℝ, ∀ᶠ z in 𝓝 (p, GenericLink.vertex (B.centers i)),
       f z.1 z.2 = zoom (B.centers i) (C.centers (π i)) (u z.1) z.2 ∧ 0 < u z.1) :
 B.ConicalIsotopy N (fun p => W.pullback (f p)) := by
  have a(p)(j : p ∈ unitSegment)(i) :
     f p (GenericLink.vertex (B.centers i)) = GenericLink.vertex (C.centers (π i)) := by
      rw[(l p j i).choose_spec.self_of_nhds.1]
      simp[zoom]
  refine ⟨fun p => k.zeroOffSupport.etch _, fun p j x y => ?_, ?_, ?_⟩

  · exact FramedLocus.RegularAt.pullback (r := fun _ => 0)
      (Eventually.of_forall fun _ => contDiffAt_const)
      (l := f) (Eventually.of_forall fun _ => d.smooth.contDiffAt)
      (k.regularOffVertices _ (fun i z=>y (π.symm i) <| (d.invertible _).bijective.1 <|
        by rw[z,a _ j,Equiv.apply_symm_apply])) ((d.invertible _).surjective_fderiv x)
  · intro p j i
    have e := d.smooth.continuous.continuousAt (x := (p, GenericLink.vertex (B.centers i)))
    obtain ⟨u, y⟩ := l p j i
    filter_upwards [y.eventually_nhds, e.eventually (show ∀ᶠ _ in _, _ from
      show ∀ᶠ x in 𝓝 (f p (GenericLink.vertex (B.centers i))), _ by rw[a _ j]; exact k.agreesNearVertex (π i))] with z m n
    exact (FramedSurface.AgreeAt.etch n ((((continuousAt_const.prodMk continuousAt_id) :
        Tendsto (fun y => (z.1, y)) (𝓝 z.2) (𝓝 z)).eventually m).mono fun _ q => q.1)).trans
        (by rw[←h];exact scale (m.self_of_nhds.2) _ _ _ _)
  obtain ⟨K, j, s⟩ := mem_cocompact.mp large
  filter_upwards [j.compl_mem_cocompact, k.agreesAtInfinity] with x m j' p
  have w : (W.pullback (f p)).AgreeAt (W.pullback id) x :=
    FramedSurface.AgreeAt.etch (FramedSurface.AgreeAt.refl ..) ((j.isClosed.isOpen_compl.eventually_mem m).mono fun _ k => s k p)
  exact w.trans (by simpa only [show W.pullback id = W from W.pullback_id] using j')

lemma ConicalIsotopy.conicalMovie {σ : ℝ→FramedSurface} (h : C.ConicalIsotopy N σ) {p}
    (y : p ∈ unitSegment) :
    C.ConicalMovie N (σ p) :=
  ⟨h.zeroOffSupport _, fun x z => FramedLocus.RegularAt.pull
     (r := fun _ => p) (Eventually.of_forall fun _ => contDiffAt_const)
       (h.regularOffVertices p y x z),
     fun i => (continuousAt_const.prodMk continuousAt_id).eventually (h.agreesNearVertex p y i),
     h.agreesAtInfinity.mono fun _ u => u p⟩

lemma ConicalMovie.move (k : C.ConicalMovie N W) (π : Fin r ≃ Fin n)
 (h : ∀i, C.links (π i) = B.links i) {f : SpaceTime→SpaceTime} (d : SmoothInvertible f)
   (u : f=ᶠ[cocompact SpaceTime] id)
 (l : ∀i, ∃k : ℝ, 0 < k ∧ f=ᶠ[𝓝 (GenericLink.vertex (B.centers i))]zoom (B.centers i)
     (C.centers (π i)) k) :
 B.ConicalMovie N (W.pullback f) :=
    (conicalIsotopy_pullback (f := fun _ => f) k π h ⟨fun _ => d, d.smooth.comp contDiff_snd⟩
    (u.mono fun _ e _ => e) (fun _ _ i => by
     obtain ⟨a, b, c⟩ := l i
     exact ⟨fun _ => a, (continuousAt_snd.eventually c.eventually).mono fun _ y => ⟨y, b⟩⟩)).conicalMovie zero_mem_unitSegment

end LinkFamily

end

end OAI.Geometry.Skein.Projection
