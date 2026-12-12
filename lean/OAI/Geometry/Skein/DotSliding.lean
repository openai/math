import OAI.Geometry.Skein.BallSplitting
import OAI.Geometry.Skein.DiskInsertion

/-!
Label insertion is locally constant along the framed surface. The resulting dot operator commutes
with substitution of nested balls.
-/

namespace OAI.Geometry.Skein.DiskLabels.Puncture

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut CompactIsotopy

noncomputable section

open EulerShift
variable {H : BallOperations} {K : FramedLink} (p : DiskReading.Filling H K)

def interior := p.body∩ usable p

lemma mem_interior_iff {x : AmbientSpace} :
    x ∈ interior p ↔ x ∈ p.sheet.support ∧ x ∈ usable p := by
 constructor; intro p; exact ⟨p.1.1.1, p.2⟩
 rintro ⟨u, w⟩; exact ⟨⟨⟨u, fun t => w.2 (interiors_subset_bodies _ t)⟩, Metric.ball_subset_closedBall w.1⟩, w⟩

namespace BoundaryValue

private theorem locally_connected_closure {p : FramedSubmanifold AmbientSpace AmbientSpace 2}
    (x : p.support) {E : Set p.support}
    {f : p.support→ℝ} (k : Topology.NeighborhoodRetract.IsRegularAt f x)
    (h : ∀ᶠ y in 𝓝 x, y ∈ E ↔ f x < f y) : x ∈ closure E ∧ ∃ T ∈𝓝 x, IsPreconnected (T∩E) := by
 obtain ⟨g, i, u⟩ := k.chart
 let v := g x; let M := Prod.snd (α := ℝ) ⁻¹' Ioi v.2
 have B : ∀ᶠ y in 𝓝 v, y ∈ g.target ∧ (g.symm y ∈ E ↔ y ∈ M) := by
   have p := g.symm_apply_apply i
   filter_upwards [g.open_target.mem_nhds (g.mem_target i), g.symm.continuousAt
       (g.mem_target i) |>.eventually (show ∀ᶠ t in 𝓝 (g.symm v), _ from p ▸ h)] with y k b
   refine ⟨k, ?_⟩; rw [b, p, u i, u (g.mem_source k)]; simp only [comp_apply, g.apply_symm_apply k]; rfl
 obtain ⟨z, p', t⟩ := Metric.mem_nhds_iff.mp B
 let U := Metric.ball v z
 let J := g.symm '' U
 have s : U ⊆ g.target := fun x i => (t i).1
 have j : v ∈ U := Metric.mem_ball_self p'
 have c : J∈𝓝 x := by rw [← g.symm_apply_apply i]; exact (g.symm.isOpen_image Metric.isOpen_ball s).mem_nhds (mem_image_of_mem _ j)
 have e : J∩ E = g.symm '' (U∩ M) := by
   ext x; constructor
   · rintro ⟨⟨y, k, rfl⟩, v⟩; exact ⟨y, ⟨k, (t k).2.mp v⟩, rfl⟩
   rintro ⟨y, k, rfl⟩; exact ⟨mem_image_of_mem _ k.1, (t k.1).2.mpr k.2⟩
 have d : IsPreconnected (U∩ M) :=
   ((convex_ball _ _).inter ((convex_Ioi v.2).linear_preimage (LinearMap.snd ℝ ℝ ℝ))).isPreconnected
 refine ⟨?_, J, c, e ▸ d.image _ (g.symm.continuousOn.mono (inter_subset_left.trans s))⟩
 have k : v ∈ closure M := by
   have e : M = (univ : Set ℝ) ×ˢ Ioi v.2 := (Set.ext fun x => (and_iff_right (mem_univ _)).symm)
   rw [e, closure_prod_eq, closure_Ioi]; exact ⟨subset_closure trivial, by simp⟩
 apply closure_mono (s := J∩E) inter_subset_right
 rw [e, ← g.symm_apply_apply i]
 exact mem_closure_image (g.symm.continuousAt (g.mem_target i)) (mem_closure_iff_frequently.mpr
     (Filter.Frequently.and_eventually (mem_closure_iff_frequently.mp k)
       (Metric.isOpen_ball.eventually_mem j) |>.mono fun x p => ⟨p.2, p.1⟩))

-- Express positive directions on each actual input/output sphere. These germs see the true interior
-- vs regular open set cut by that sphere.
private theorem interiorValue_agrees {V : ChartPath.Surface} (f : ChartPath.LocalChart)
    (i : closedDisk 4 ⊆ f.source) (x : V.support) (z : ThreeSphere) (h : f z.val = x.val) :
    let r := Topology.NeighborhoodRetract.collarHeight (s := V) (RadialCoordinates.radial.trans f)
    ∀ᶠ y in 𝓝 x, (r x < r y ↔ y.val ∉ f '' closedDisk 4) ∧ (r y < r x ↔ y.val ∈ f '' disk 4) := by
 intro r; let g := RadialCoordinates.radial.trans f
 have p : (0, z) ∈ g.source := ⟨trivial, i (by change RadialCoordinates.radial (0, z) ∈ _; rw [RadialCoordinates.radial_apply, Real.exp_zero, one_smul]; exact Metric.sphere_subset_closedBall z.prop)⟩
 have u:g (0,z)=x.val:= by change f (RadialCoordinates.radial _)=_; simp [h]
 have a : r x = 0 := by
   change (g.symm x.val).1 = 0; rw [←u, g.symm_apply_apply p]
 filter_upwards [continuous_subtype_val.continuousAt (g.open_target.mem_nhds (show x.val ∈
         g.target from u ▸ g.mem_target p))] with y j
 let v := g.symm y.val
 change (_ < v.1 ↔ _) ∧ (v.1 < _ ↔ _)
 rw [show y.val = f (RadialCoordinates.radial v) from (g.apply_symm_apply j).symm, f.injOn_source.mem_image_iff i (show RadialCoordinates.radial v ∈ f.source from (g.mem_source j).2), f.injOn_source.mem_image_iff (Metric.ball_subset_closedBall.trans i) (show RadialCoordinates.radial v ∈ f.source from (g.mem_source j).2), a, radial_mem_disk, radial_mem_closedDisk]; simp

def interiorSupport : Set p.sheet.support := Subtype.val ⁻¹' interior p

lemma mem_interiorSupport_iff {x : p.sheet.support} : x ∈ interiorSupport p ↔ x.val ∈ usable p := by
  change x.val ∈ interior p ↔ _; rw [mem_interior_iff]; exact and_iff_right x.prop

def Accessible {p : DiskReading.Filling H K} (x : p.sheet.support) :=
  x ∈ closure (interiorSupport p) ∧ (x ∈ interiorSupport p ∨ ∃ T∈𝓝 x,
      IsPreconnected (T∩interiorSupport p))

lemma accessible_of_mem (x : p.sheet.support) (h : x.val ∈ p.body) : Accessible x := by
 classical
 by_cases a : x ∈ interiorSupport p; exact ⟨subset_closure a, Or.inl a⟩
 suffices x ∈ closure (interiorSupport p) ∧ ∃ T∈𝓝 x, IsPreconnected
     (T∩interiorSupport p) from ⟨this.1, Or.inr this.2⟩
 by_cases s : x.val ∈ holeBodies p.holes
 · obtain ⟨f, j, k⟩ := mem_iUnion₂.mp s
   let g := f.port
   have i : x.val ∈ g.boundary :=
     ((g.body_eq ▸ k) : x.val ∈ g.inside∪g.boundary).resolve_left
       (fun i => h.1.2 (slotInteriors_mem.mpr ⟨f, j, i⟩))
   obtain ⟨z, m, l⟩ := i
   let v : ThreeSphere := ⟨z, m⟩
   have g' :=
     Topology.NeighborhoodRetract.regular_rim g.chart g.disk_subset_source x v l
       (((p.valid.matching f j).collar z (Metric.sphere_subset_closedBall m)
           (ne_zero_of_mem_unit_sphere v)).self_of_nhds)
   apply locally_connected_closure x g'

   obtain ⟨L, N, F⟩ := List.mem_iff_append.mp j
   have k' := p.valid.apart
   rw [F, List.pairwise_append] at k'
   have jL : x.val ∉ holeBodies L := by
      intro e; obtain ⟨z, p, d⟩ := mem_iUnion₂.mp e; exact Set.disjoint_left.mp (show z.Apart f from k'.2.2 z p f (by simp)) d k
   have jR : x.val ∉ holeBodies N := by
      intro e; obtain ⟨z, p, d⟩ := mem_iUnion₂.mp e; exact Set.disjoint_left.mp (show f.Apart z from (List.pairwise_cons.mp k'.2.1).1 z p) k d
   let S := L++N
   have z0:x.val∉holeBodies S := by rw [show holeBodies S=_ from holeBodies_append L N]; exact fun m=> m.elim jL jR
   have P : holeBodies p.holes=holeBodies S∪g.body := by erw [F,holeBodies_append, show f::N=[f]++N from rfl, holeBodies_append,holeBodies_singleton,show holeBodies S= _ from holeBodies_append L N]; grind
   have y : x.val ∈ disk 4 := p.valid.fits f j k
   filter_upwards [interiorValue_agrees g.chart g.disk_subset_source x v l,
       continuous_subtype_val.continuousAt (Metric.isOpen_ball.mem_nhds y),
       continuous_subtype_val.continuousAt ((isClosed_holeBodies S).isOpen_compl.mem_nhds
         z0)] with y q t m
   rw [mem_interiorSupport_iff, usable, P]; refine Iff.trans (?_ : _ ↔ y.val ∉ g.body) q.1.symm; simp only [Set.mem_sdiff, mem_union, show y.val ∈ disk 4 from t, not_or, show y.val ∉ _ from (show y.val ∉ holeBodies S from m), true_and, not_false_iff]
 have l : x.val ∉ disk 4 := fun v => a ((mem_interiorSupport_iff p).mpr ⟨v, s⟩)
 let g : ChartPath.LocalChart := refl AmbientSpace AmbientSpace
 have d : x.val ∈ Metric.sphere (0 : AmbientSpace) 1 := le_antisymm h.2 (le_of_not_gt l)
 let z : ThreeSphere := ⟨x.val, d⟩
 have t : (p.sheet.frame x.val).comp (g.tangent x.val)=K.cone.frame x.val := by rw [show g.tangent x.val= _ from tangent_refl ..,ContinuousLinearMap.comp_id]; exact (p.valid.outerCollar x.val l).self_of_nhds
 have q := Topology.NeighborhoodRetract.regular_rim g (subset_univ _) x z rfl t
 apply locally_connected_closure x (Topology.NeighborhoodRetract.regularAt_neg q)
 filter_upwards [continuous_subtype_val.continuousAt ((isClosed_holeBodies _).isOpen_compl.mem_nhds
       s), interiorValue_agrees g (subset_univ _) x z rfl] with y k t
 rw [neg_lt_neg_iff, mem_interiorSupport_iff]; rw [usable, Set.mem_sdiff, and_iff_left (show y.val ∉ holeBodies _ from k), t.2]; change _ ↔ y.val ∈ _root_.id '' disk 4; simp

variable (q : EvaluationLaws H) (j : Bidegree) (a : H.Label unknot j)

include q in
lemma exists_insertionValue (x : AmbientSpace) (i : x ∈ interior p) :
    ∃ k : Fiber H K, ∀ B : EmbeddedBall ℬ, ∀ n : FramedBall p.sheet (usable p) B, B.center ℬ =
      x→ k = (insertLabel p n a).evaluation := by
 obtain ⟨B, g, d⟩ :=
   FramedBall.exists_ball_at (p := p.sheet) (x := x) (W := usable p) (usable_open p) i.2
     (mem_interior_iff p|>.mp i|>.1)
 refine ⟨(insertLabel p g a).evaluation, fun R e h => ?_⟩; have t := g.isotopic_of_same_center e (d.trans h.symm) (usable_open p)
 obtain ⟨l⟩ := isotopic_insertLabel p g e a t; exact q.isotopy l

open Classical in
def interiorValue (x : p.sheet.support) : Fiber H K :=
  if h : x ∈ interiorSupport p then (exists_insertionValue p q j a _ h).choose else 0

lemma interiorValue_eq_evaluation {B : EmbeddedBall ℬ} (e : FramedBall p.sheet (usable p) B)
    (x : p.sheet.support) (h : B.center ℬ = x.val) :
    interiorValue p q j a x = (insertLabel p e a).evaluation := by
 have k : x ∈ interiorSupport p :=
   (mem_interiorSupport_iff p).mpr (h ▸ (e.body_subset (B.center_body _)))
 unfold interiorValue; rw [dite_eq_left k]; exact (exists_insertionValue p q j a x.val k).choose_spec _ _ h

lemma locally_constant_interiorValue (x : p.sheet.support) (h : x ∈ interiorSupport p) :
    ∀ᶠ y in 𝓝 x, y ∈ interiorSupport p ∧ interiorValue p q j a y = interiorValue p q j a x := by
 obtain ⟨B, g, d⟩ :=
   FramedBall.exists_ball_at (usable_open p) ((mem_interiorSupport_iff p).mp h) x.prop
 have v := g.isotopic_near (usable_open p)
 have l :
     ∀ᶠ y : AmbientSpace in 𝓝 x.val, y ∈ _→∀ R : EmbeddedBall ℬ, FramedBall p.sheet
       (usable p) R→R.center ℬ = y→FramedBall.Isotopic p.sheet (usable p) B R :=
   (show _ from d ▸ v)
 filter_upwards [continuous_subtype_val.continuousAt.eventually l,
     continuous_subtype_val.continuousAt ((usable_open p).mem_nhds
       ((mem_interiorSupport_iff p).mp h))] with y l k
 obtain ⟨D, v, m⟩ := FramedBall.exists_ball_at (usable_open p) (show y.val ∈ usable p from k) y.prop
 obtain ⟨u⟩ := isotopic_insertLabel p g v a (l y.prop D v m)
 exact ⟨(mem_interiorSupport_iff p).mpr k, (interiorValue_eq_evaluation p q j a v y m).trans
     ((q.isotopy u).symm.trans (interiorValue_eq_evaluation p q j a g x d).symm)⟩

private lemma constancy {Y X : Type} [TopologicalSpace Y] {f : Y→ X} {U : Set Y}
    (e : IsPreconnected U) (k : ∀ x ∈ U, ∀ᶠ y in 𝓝[U] x, f y = f x) {x y : Y} (h : x ∈ U)
    (w : y ∈ U) :
    f x = f y :=
 letI := isPreconnected_iff_preconnectedSpace.mp e
 let m : IsLocallyConstant (U.domRestrict f) := (IsLocallyConstant.iff_eventually_eq _).mpr (fun x => by have d := k x x.prop; rw [nhdsWithin_eq_map_subtype_coe x.prop, eventually_map] at d; exact d)
 m.apply_eq_of_preconnectedSpace ⟨x, h⟩ ⟨y, w⟩

private lemma exists_boundaryValue (x : p.sheet.support) (h : x.val ∈ p.body) :
    ∃ Z : Fiber H K, ∀ᶠ y in 𝓝[interiorSupport p] x, interiorValue p q j a y = Z := by
 rcases (accessible_of_mem p x h).2 with k|⟨T,t,w⟩
 · exact ⟨_, mem_nhdsWithin_of_mem_nhds ((locally_constant_interiorValue p q j a x k).mono fun _
         r => r.2)⟩
 obtain ⟨v, u, V⟩ := mem_closure_iff_nhds.mp (accessible_of_mem p x h).1 T t
 refine ⟨interiorValue p q j a v, ?_⟩
 filter_upwards [mem_nhdsWithin_of_mem_nhds t, self_mem_nhdsWithin] with y k i
 apply constancy w _ ⟨k, i⟩ ⟨u, V⟩
 exact fun x j' => mem_nhdsWithin_of_mem_nhds ((locally_constant_interiorValue p q j a x j'.2).mono
     fun _ s => s.2)

open Classical in
def insertionValue (x : AmbientSpace) : Fiber H K :=
  if h : x ∈ p.body then (exists_boundaryValue p q j a ⟨x, h.1.1⟩ h).choose else 0

lemma eventually_eq_boundaryValue (x : p.sheet.support) (h : x.val ∈ p.body) :
    ∀ᶠ y in 𝓝[interiorSupport p] x, interiorValue p q j a y = insertionValue p q j a x.val := by
  unfold insertionValue; rw [dite_eq_left h]; exact (exists_boundaryValue p q j a x h).choose_spec

lemma insertionValue_eq_evaluation {B : EmbeddedBall ℬ} (e : FramedBall p.sheet (usable p) B) :
    insertionValue p q j a (B.center ℬ) = (insertLabel p e a).evaluation := by
 let x : p.sheet.support := ⟨_, e.center_mem⟩; let i : x ∈ interiorSupport p := (mem_interiorSupport_iff p).mpr (e.body_subset (B.center_body _))
 have d : x.val ∈ interior p := i
 rw [← (eventually_eq_boundaryValue p q j a x d.1).self_of_nhdsWithin i]; exact interiorValue_eq_evaluation p q j a e x rfl

lemma locally_constant_insertionValue (x : AmbientSpace) (h : x ∈ p.body) :
    ∀ᶠ y in 𝓝[p.body] x, insertionValue p q j a y = insertionValue p q j a x := by
 let X : p.sheet.support := ⟨x, h.1.1⟩
 have k := eventually_eq_boundaryValue p q j a X h
 obtain ⟨A,v,t,d⟩:=mem_nhdsWithin.mp k -- Open form check.
 suffices f :
     ∀ᶠ y in 𝓝 X, y.val ∈ p.body→ insertionValue p q j a y.val = insertionValue p q j a x by
    obtain ⟨V, v, w⟩ := mem_nhds_subtype p.sheet.support X _ |>.1 f
    filter_upwards [mem_nhdsWithin_of_mem_nhds v, self_mem_nhdsWithin] with y k i
    exact w (show (⟨y, (show y ∈ p.body from i).1.1⟩ : p.sheet.support) ∈
        _ from (show y ∈ V from k)) i
 filter_upwards [v.mem_nhds t] with y r i; let k := eventually_eq_boundaryValue p q j a y i
 have := mem_closure_iff_nhdsWithin_neBot.mp (accessible_of_mem p y i).1
 obtain ⟨w, e, m⟩ :=
   Filter.nonempty_of_mem (inter_mem k (inter_mem self_mem_nhdsWithin
         (mem_nhdsWithin_of_mem_nhds (v.mem_nhds r))))
 exact e.symm.trans (d (show w ∈ A∩ interiorSupport p from ⟨m.2, m.1⟩))
lemma insertionValue_constant {A : Set AmbientSpace} (t : A ⊆ p.body) (e : IsPreconnected A)
    {x y : AmbientSpace} (h : x ∈ A) (v : y ∈ A) :
    insertionValue p q j a x = insertionValue p q j a y :=
  constancy e (fun x h => (locally_constant_insertionValue p q j a x (t h)).filter_mono
      (nhdsWithin_mono x t)) h v

end BoundaryValue

end

end OAI.Geometry.Skein.DiskLabels.Puncture

/-! Only ordinary `BallOperations` operation is used (no prescribed dot homomorphisms between
abstract vector spaces). -/

namespace OAI.Geometry.Skein.DiskLabels.DotInsertion

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut CompactIsotopy

noncomputable section

open Puncture EulerShift
open _root_.OAI.Geometry.Skein.RadialCoordinates (radial radial_apply)
variable {H : BallOperations} (K : FramedLink) (e : EvaluationLaws H) (h : HasEulerShift H)

abbrev innerBall := roundPort (-1)

private lemma innerBall_subset : innerBall.body ⊆ disk 4 := by
  rw [body_roundPort]; exact Metric.closedBall_subset_ball (by simp)

abbrev radialInterval := Icc (-1 : ℝ) 0

private def annulusMap (K : FramedLink) (x : K.sheet.support × (↑radialInterval)) :=
  radial (x.2.val, x.1.val)

lemma range_annulusMap :
    range (annulusMap K) = (K.cone.support ∩ innerBall.insideᶜ)∩closedDisk 4 := by
 ext x; constructor
 · rintro ⟨⟨l, s⟩, rfl⟩; exact ⟨⟨(K.cone_radial _ l.val).2 l.prop, mt radial_mem_inside.mp s.prop.1.not_gt⟩, radial_mem_closedDisk.mpr s.prop.2⟩
 rintro ⟨⟨i, t⟩, u⟩; have v : x ∈ radial.target := fun h => K.zero_not_mem_cone ((show x = 0 from h) ▸ i)
 rw [← radial.apply_symm_apply v] at i t u ⊢; generalize radial.symm x = p at *
 exact ⟨(⟨p.2, (K.cone_radial ..).1 i⟩, ⟨p.1, le_of_not_gt (mt radial_mem_inside.mpr t),
         radial_mem_closedDisk.mp u⟩), rfl⟩

lemma continuous_annulusMap : Continuous (annulusMap K) := by
 unfold annulusMap; simp_rw [radial_apply]; fun_prop

private local instance compactLink : CompactSpace K.sheet.support := isCompact_iff_compactSpace.mp K.closed.isCompact
private local instance compactInterval : CompactSpace (↑radialInterval) := isCompact_iff_compactSpace.mp isCompact_Icc

variable (j : Bidegree) (a : H.Label K j)

def cylinder : DiskReading.Filling H K := {
 holes := [⟨innerBall, K, j, a⟩], sheet := K.cone, valid := {
  apart:= by simp
  fits:= fun f i=> by rw [List.mem_singleton.mp i]; exact innerBall_subset
  matching t i := by
    obtain rfl := List.mem_singleton.mp i; refine ⟨?_, ?_⟩
    · change innerBall.center ℬ ∉ _; rw [roundPort_center]; exact K.zero_not_mem_cone
    intro x u w; filter_upwards with x
    rw [show innerBall.chart.tangent x = _ from tangent_ofLinearEquiv (radialDilation (-1)) x]; exact cyl_pull K (-1) x
  outerCollar := fun _ _ => EventuallyEq.rfl
  compact:=by rw [slotInteriors_one, ←range_annulusMap K]; exact isCompact_range (continuous_annulusMap _) } }
include h
lemma degree_cylinder : (cylinder K j a).degree = j := by
 open OAI.Topology.AlexanderSpanier in
 have p : HasEuler (cylinder K j a).body 0 := by
   rw [Filling.body, show slotInteriors _ = innerBall.inside from slotInteriors_one _]; change HasEuler (K.cone.support ∩ innerBall.insideᶜ ∩ closedDisk 4 : Set AmbientSpace) 0
   rw [show _∩closedDisk 4 = _ from (range_annulusMap K).symm]; refine hasEuler_range ((continuous_annulusMap _).isClosedEmbedding ?_).isEmbedding ?_
   · rintro ⟨u, l⟩ ⟨v, w⟩ e
     have t : ((l : ℝ), (u : ThreeSphere)) = (w.val, v.val) :=
       radial.injOn_source (by trivial) (by trivial) e
     exact Prod.ext (Subtype.ext (congrArg Prod.snd t)) (Subtype.ext (congrArg Prod.fst t))
   have j := Topology.NeighborhoodRetract.euler_link K.sheet K.closed.isCompact
   have : ContractibleSpace (↑radialInterval) :=
     (convex_Icc (-1 : ℝ) 0|>.contractibleSpace (nonempty_Icc.mpr (by linarith)))
   let e :=
     fun i => LinearEquiv.ofBijective _ (bijective_fst ℚ (Y:=↥radialInterval) (↥K.sheet.support) i)
   exact ⟨Complex.FiniteCohomology.of_equiv (fun i => (e i).symm) j.1,
       (Complex.euler_equiv (fun i => (e i).symm)).trans j.2⟩
 rw [degree_surface _ h, p.2, neg_zero]; change j+0+(0, 0) = j; rw [add_zero]; exact add_zero _
include e
omit h in
lemma evaluation_cylinder : (cylinder K j a).evaluation = includeLabel H K j a :=
  e.id _ _ _ _ (by linarith) rfl rfl

lemma parent_cylinder {B : EmbeddedBall ℬ} :
    (cylinder K j a).toIndexed.parent B = ⟨B, K, j, a⟩ := by
 have p := degree_cylinder K h j a
 have m := evaluation_cylinder K e j a; rw [Filling.evaluation] at m
 have k (s : Bidegree) (x : H.Label K s) (p:s=j) (e' : includeLabel H K s x=includeLabel H K j a) : Slot.mk B K s x=Slot.mk B K j a:= by subst s; have v:= (show Injective (includeLabel H K j) from DFinsupp.single_injective) e'; rw [v]
 exact k _ _ p m
omit h e
lemma free_cylinder : usable (cylinder K j a) = disk 4 \ innerBall.body := by
  rw [usable, cylinder]; simp only [Puncture.holeBodies_singleton]

abbrev midDepth : ℝ := -(1/2 : ℝ)

variable (x : ThreeSphere) (y : x ∈ K.sheet.support) (m : H.Label unknot (0, 1))

lemma radial_mem_body (s : ℝ) (v : s ∈ radialInterval) (y : x ∈ K.sheet.support) :
    RadialCoordinates.radial (s, x) ∈ (cylinder K j a).body := by
 rw [Filling.body, cylinder]; simp only [slotInteriors_one]; rw [← show range (annulusMap K) = _ from range_annulusMap K]; exact ⟨(⟨x, y⟩, ⟨s, v⟩), rfl⟩

lemma middle_mem_free : RadialCoordinates.radial (midDepth, x) ∈ usable (cylinder K j a) := by
 rw [free_cylinder]; exact ⟨radial_mem_disk.mpr (show midDepth < (0 : ℝ) by unfold midDepth; linarith), fun t => (DiskReading.radial_mem_body.mp t).not_gt (show (-1 : ℝ) < midDepth by unfold midDepth;linarith)⟩

include y in
lemma exists_midBall :
    ∃ B : EmbeddedBall ℬ, (FramedBall (cylinder K j a).sheet (usable (cylinder K j a)) B) ∧
      B.center ℬ = RadialCoordinates.radial (midDepth, x) :=
  FramedBall.exists_ball_at (usable_open _) (middle_mem_free K j a x) ((K.cone_radial _ x).2 y)

include e y
abbrev insertionValue :=
  BoundaryValue.insertionValue (cylinder K j a) e (0, 1) m (radial (midDepth, x))

omit y in
lemma insertionValue_constant (B : Set ThreeSphere) (i : B ⊆ K.sheet.support) (t : IsPreconnected B)
    {r : ThreeSphere} (v : x ∈ B) (p : r ∈ B) :
    insertionValue K e j a x m = insertionValue K e j a r m := by
 let s := fun q : ThreeSphere => radial (midDepth, q)
 exact BoundaryValue.insertionValue_constant _ _ _ _ (A := s '' B) (image_subset_iff.mpr fun x k => DotInsertion.radial_mem_body K j a x _ (by norm_num [midDepth, radialInterval]) (i k)) (t.image _ ( (show Continuous s from by unfold s; simp only [radial_apply]; fun_prop).continuousOn)) (mem_image_of_mem _ v) (mem_image_of_mem _ p)

lemma insertionValue_eq_at_radius (v) (t : v ∈ radialInterval) :
    insertionValue K e j a x m = BoundaryValue.insertionValue (cylinder K j a) e (0, 1) m
      (radial (v, x)) := by
 let s := fun q : ℝ => radial (q, x)
 exact BoundaryValue.insertionValue_constant _ _ _ _ (A := s '' radialInterval) (image_subset_iff.mpr fun z p => DotInsertion.radial_mem_body K j a x z p y) (isPreconnected_Icc.image s ((show Continuous s from by unfold s; simp only [radial_apply]; fun_prop).continuousOn)) (mem_image_of_mem _ (by norm_num [radialInterval, midDepth] : midDepth ∈ radialInterval)) (mem_image_of_mem _ t)
include h
omit e y in
lemma degree_puncture {B : EmbeddedBall ℬ} (f : FramedBall (cylinder K j a).sheet
      (usable (cylinder K j a)) B) :
    (insertLabel (cylinder K j a) f m).degree = dotDegree j := by
 rw [degree_insertLabel _ _ h, degree_cylinder K h]; ext <;> simp; ring

omit h y in
lemma insertionValue_eq_evaluation {B : EmbeddedBall ℬ} (f : FramedBall (cylinder K j a).sheet
      (usable (cylinder K j a)) B) (t : B.center ℬ = radial (midDepth, x)) :
    insertionValue K e j a x m = (insertLabel (cylinder K j a) f m).evaluation :=
  (congrArg (BoundaryValue.insertionValue _ _ _ m) t).symm.trans
    (BoundaryValue.insertionValue_eq_evaluation ..)

private lemma exists_dotValue :
    ∃ v, insertionValue K e j a x m = includeLabel H K (dotDegree j) v := by
 obtain ⟨B, g, d⟩ := exists_midBall K j a x y
 rw [insertionValue_eq_evaluation K e j a x m g d]
 let q := insertLabel _ g m
 have i : q.degree = dotDegree j := degree_puncture K h j a m g
 have S (p : Bidegree) (d:p=dotDegree j) (v : H.Label K p) : ∃ v',includeLabel _ _ _ v=includeLabel H K (dotDegree j) v' := by subst p; exact ⟨_,rfl⟩
 exact S _ i q.label

omit h in
lemma insertionValue_linear (d : H.Label K j) (u v : ℂ) :
    insertionValue K e j (u • a+v • d) x m = u • insertionValue K e j a x m +
      v • insertionValue K e j d x m := by
 obtain ⟨B, g, t⟩ := exists_midBall K j a x y
 have U (i:H.Label K j) : FramedBall (cylinder K j i).sheet (usable (cylinder K j i)) B := by rw [free_cylinder] at *; exact g
 rw [insertionValue_eq_evaluation _ _ _ _ x _ (U _) t, insertionValue_eq_evaluation _ _ _ _ x _
     (U _) t, insertionValue_eq_evaluation _ _ _ _ x _ (U _) t]
 exact e.linear ⟨[⟨B, unknot, (0, 1), m⟩],[], innerBall, K, j, a, d, rfl, rfl, rfl, rfl, rfl⟩

private def dotValue := (exists_dotValue K e h j a x y m).choose

lemma includeLabel_dotValue :
    insertionValue K e j a x m = includeLabel H K _ (dotValue K e h j a x y m) :=
  (exists_dotValue K e h j a x y m).choose_spec

private lemma dotValue_linear (d : H.Label K j) (u v : ℂ) :
    dotValue K e h j (u • a+v • d) x y m = u • dotValue K e h j a x y m +
      v • dotValue K e h j d x y m := by
 apply (show Injective (includeLabel H K (dotDegree j)) from DFinsupp.single_injective)
 rw [map_add, map_smul, map_smul, ← includeLabel_dotValue, ← includeLabel_dotValue, ← includeLabel_dotValue]; exact insertionValue_linear K e j a x y m d u v

def dotMap : H.Label K j→ₗ[ℂ] H.Label K (dotDegree j) where
 toFun a := dotValue K e h j a x y m
 map_add' r a:= by simpa using dotValue_linear K e h j r x y m a 1 1
 map_smul' r a:= by simpa using dotValue_linear K e h j a x y m a r 0
omit y
open Classical in
def dot : DotAction H := ⟨fun K x j => if u : x ∈ K.sheet.support then dotMap K e h j x u m else 0⟩
include y
lemma includeLabel_dot :
    includeLabel H K _ ((dot e h m).dot K x j a) = insertionValue K e j a x m := by
 rw [show (dot e h m).dot K x j = _ from (show _ = dotMap K e h j x y m from dite_eq_left y)]; exact (includeLabel_dotValue K e h j a x y m).symm

lemma dot_constant (B : Set ThreeSphere) (i : B ⊆ K.sheet.support) (t : IsPreconnected B)
    {r : ThreeSphere} (v : x ∈ B) (p : r ∈ B) :
    (dot e h m).onTotal K x = (dot e h m).onTotal K r := by
 apply DirectSum.linearMap_ext ℂ; intro j; apply LinearMap.ext; intro z
 change (dot e h m).onTotal K x (includeLabel H K j z) = (dot e h m).onTotal K r
   (includeLabel H K j z)
 rw [DotAction.onTotal_includeLabel, DotAction.onTotal_includeLabel, includeLabel_dot _ _ _ _ _ x y, includeLabel_dot _ _ _ _ _ _ (i p)]; exact insertionValue_constant K e j z x m B i t v p

lemma compare_ball_insertions {B} {C} (n : FramedBall (W := usable (cylinder K j a))
      (cylinder K j a).sheet B) (l : B.center ℬ = radial (midDepth, x)) :
    (insertLabel (cylinder K j a) n m).toIndexed.parent C = ⟨C, K, dotDegree j,
        (dot e h m).dot K x j a⟩ := by
 let R := insertLabel (cylinder K j a) n m; let X := (dot e h m).dot K x j a
 have p : includeLabel H K (dotDegree j) X = includeLabel H K R.degree R.label :=
   (includeLabel_dot K e h j a x y m).trans (insertionValue_eq_evaluation K e j a x m n l)
 have Q (s : Bidegree) (t : s = dotDegree j) (d : H.Label K s)
     (i : includeLabel H K (dotDegree j) X = includeLabel H K s d) :
     Slot.mk C K s d = Slot.mk C K (dotDegree j) X := by
   subst s; rw [←(show Injective (includeLabel H K (dotDegree j)) from DFinsupp.single_injective) i]
 exact Q R.degree (degree_puncture K h j a m n) R.label p

end

end OAI.Geometry.Skein.DiskLabels.DotInsertion

/-!
## Germs of `DiskReading.Filling` grafts

Punctures under punctures.
-/

namespace OAI.Geometry.Skein.DiskLabels

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut

noncomputable section

open Puncture DotInsertion
variable {H : BallOperations}
namespace Substitution
variable (B : EmbeddedBall ℬ)

open Classical in
def includeHole (s : DiskReading.Slot H) :=
  if v : s.port.body ⊆ disk 4 then s.rechart (s.port.place B.chart B.preserves_orientation
      (v.trans (Metric.ball_subset_closedBall.trans B.disk_subset_source))) else s

lemma includeHole_eq_rechart (s : DiskReading.Slot H) (k : s.port.body ⊆ disk 4) :
    includeHole B s = s.rechart (s.port.place B.chart B.preserves_orientation
        (k.trans (Metric.ball_subset_closedBall.trans B.disk_subset_source))) :=
  dite_eq_left k

variable (L : List (DiskReading.Slot H)) {K K' : FramedLink} (f : DiskReading.Filling H K)

lemma children_eq_map_list (f : DiskReading.IndexedFilling H K) :
    f.children B = f.list.holes.map (includeHole B) := by
 unfold IndexedFilling.children; rw [show f.list.holes = _ from (show f.list.holes = List.ofFn f.slot from rfl), List.map_ofFn]; exact List.ofFn_inj.mpr (funext fun x => (includeHole_eq_rechart B (f.slot x) (f.ball.interior x)).symm)

lemma children_eq_map : f.toIndexed.children B = f.holes.map (includeHole B) := by
  rw [children_eq_map_list, f.toIndexed_list]

lemma bodies_children : holeBodies (f.toIndexed.children B) = B.chart '' holeBodies f.holes := by
 rw [children_eq_map, holeBodies, holeBodies, image_iUnion]; simp_rw [image_iUnion]
 ext x; constructor
 · intro a; obtain ⟨y, k, v⟩ := mem_iUnion₂.mp a; obtain ⟨y, j, rfl⟩ := List.mem_map.mp k; exact mem_iUnion₂.mpr ⟨y, j, by simpa only [includeHole_eq_rechart B y (f.valid.fits y j), Slot.rechart_port, EmbeddedBall.place_body] using v⟩
 intro a; obtain ⟨y, k, v⟩ := mem_iUnion₂.mp a; exact mem_iUnion₂.mpr ⟨includeHole B y, List.mem_map_of_mem k, by rw [includeHole_eq_rechart B y (f.valid.fits y k), Slot.rechart_port, EmbeddedBall.place_body]; exact v⟩

lemma interiors_children :
    slotInteriors (f.toIndexed.children B) = B.chart '' slotInteriors f.holes := by
 rw [children_eq_map, slotInteriors, slotInteriors, image_iUnion]; simp_rw [image_iUnion]; ext x; constructor
 · intro a; obtain ⟨y, k, v⟩ := mem_iUnion₂.mp a; obtain ⟨y, j, rfl⟩ := List.mem_map.mp k; exact mem_iUnion₂.mpr ⟨y, j, by simpa only [includeHole_eq_rechart B y (f.valid.fits y j), Slot.rechart_port, EmbeddedBall.place_inside] using v⟩
 intro a; obtain ⟨y, k, v⟩ := mem_iUnion₂.mp a; exact mem_iUnion₂.mpr ⟨includeHole B y, List.mem_map_of_mem k, by rw [includeHole_eq_rechart B y (f.valid.fits y k), Slot.rechart_port, EmbeddedBall.place_inside]; exact v⟩

lemma bodies_subset_disk (f : DiskReading.Filling H K) : holeBodies f.holes ⊆ disk 4 :=
  iUnion₂_subset (f.valid.fits)

lemma bodies_children_subset : holeBodies (f.toIndexed.children B) ⊆ B.inside := by
  rw [bodies_children]; exact image_mono (bodies_subset_disk f)

lemma holes_in : slotInteriors (f.toIndexed.children B) ⊆ B.inside :=
  (Puncture.interiors_subset_bodies _).trans (bodies_children_subset B f)

variable (z : DiskReading.Slot H)

lemma apart_of_insert {l r : List (DiskReading.Slot H)} (h : f.holes = l++z::r) :
    List.Pairwise DiskReading.Slot.Apart (l++r) ∧ Disjoint z.port.body (holeBodies (l++r)) := by
 have t := f.valid.apart; rw [h, List.pairwise_append] at t
 have k := List.pairwise_cons.mp t.2.1
 refine ⟨List.pairwise_append.mpr ⟨t.1, k.2, fun x h y p => t.2.2 x h y (List.mem_cons_of_mem _ p)⟩,
     ?_⟩
 rw [holeBodies_append]; refine disjoint_left.mpr (fun x i g => ?_)
 rcases g with a|b
 · obtain ⟨y, w, p⟩ := mem_iUnion₂.mp a; exact disjoint_left.mp (show y.Apart z from t.2.2 y w z (by simp)) p i
 obtain ⟨y, w, p⟩ := mem_iUnion₂.mp b; exact disjoint_left.mp (k.1 _ w) i p

lemma holes_formula {l r : List (DiskReading.Slot H)} (h : f.holes = l++z::r) :
    slotInteriors f.holes = z.port.inside∪slotInteriors (l++r) := by
 rw [h, show z::r=[z]++r from rfl]; simp only [slotInteriors_append, slotInteriors_one, union_left_comm]

lemma body_formula {l r : List (DiskReading.Slot H)} (h : f.holes = l++z::r) :
    holeBodies f.holes = z.port.body∪holeBodies (l++r) := by
 rw [h, show z::r=[z]++r from rfl]; simp only [holeBodies_append, holeBodies_singleton, union_left_comm]

structure Expands (t : DiskReading.Filling H K') (B : EmbeddedBall ℬ)
    (l r : List (DiskReading.Slot H)) (f g : DiskReading.Filling H K) :
    Prop where
  parent_holes : f.holes = l++ (t.toIndexed.parent B)::r
  child_holes : g.holes = l++ t.toIndexed.children B ++ r
  frame_outside (x) (s : x ∉ B.inside) : g.sheet.frame =ᶠ[𝓝 x] f.sheet.frame
  frame_inside (x) (s : x ∈ B.body) : g.sheet.frame =ᶠ[𝓝 x] (t.sheet.pushforward B.chart).frame

namespace Expands
variable {f} {t : DiskReading.Filling H K'} {l r : List (DiskReading.Slot H)}
  {g : DiskReading.Filling H K} {B} (v : Expands t B l r f g)
include v
lemma evaluation_eq (s : EvaluationLaws H) : f.evaluation = g.evaluation := by
 refine s.substitute ⟨K', t.toIndexed, B, l, r, v.parent_holes, ?_,
     fun x i => (v.frame_outside _ i).self_of_nhds.symm,
     fun x i => (v.frame_inside _ (B.inside_sub i)).self_of_nhds.symm⟩
 rw [v.child_holes, List.append_assoc]; exact List.forall₂_refl _

lemma apart : Disjoint B.body (holeBodies (l++r)) := (apart_of_insert _ _ v.parent_holes).2

lemma body_subset_disk : B.body ⊆ disk 4 :=
  f.valid.fits (t.toIndexed.parent B) (v.parent_holes.symm ▸ List.mem_append.mpr
      (Or.inr (List.mem_cons_self)))

lemma interiors_child :
    slotInteriors g.holes = slotInteriors (t.toIndexed.children B)∪slotInteriors (l++r) := by
  rw [v.child_holes]; simp only [List.append_assoc, slotInteriors_append, union_left_comm]

lemma bodies_child :
    holeBodies g.holes = holeBodies (t.toIndexed.children B)∪holeBodies (l++r) := by
  rw [v.child_holes]; simp only [List.append_assoc, holeBodies_append, union_left_comm]

lemma free_subset : usable f ⊆ usable g := by
 rw [usable, usable]; refine sdiff_subset_sdiff_right ?_; rw [v.bodies_child, body_formula _ _ v.parent_holes]; exact union_subset_union_left _ ((bodies_children_subset B t).trans B.inside_sub)

lemma body_subset : f.body ⊆ g.body := by
 rintro x ⟨⟨a, k⟩, b⟩
 have h : x ∉ B.inside∪ slotInteriors (l++r) := holes_formula f _ v.parent_holes ▸ k
 refine ⟨⟨?_, v.interiors_child.symm ▸ (fun e => h (e.imp_left (fun x => holes_in B t x)))⟩, b⟩
 rw [← FramedSubmanifold.frame_ne, (v.frame_outside x (mt Or.inl h)).self_of_nhds]; exact f.sheet.frame_ne.mpr a

lemma image_free_subset : B.chart '' usable t ⊆ usable g := by
 rintro x ⟨y, h, rfl⟩; have m : B.chart y ∈ B.inside := mem_image_of_mem _ h.1
 refine ⟨v.body_subset_disk (B.inside_sub m), ?_⟩
 rw [v.bodies_child]; apply not_or.mpr
 exact ⟨fun p => h.2 (B.chart.injOn_source.mem_image_iff ((bodies_subset_disk t).trans
         (Metric.ball_subset_closedBall.trans B.disk_subset_source))
       (B.disk_subset_source (Metric.ball_subset_closedBall h.1))|>.1 ((bodies_children B t) ▸ p)),
     disjoint_left.mp v.apart (B.inside_sub m)⟩

lemma image_body_subset : B.chart '' t.body ⊆ g.body := by
 rintro x ⟨y, ⟨⟨p, k⟩, w⟩, rfl⟩; have i : B.chart y ∈ B.body := mem_image_of_mem _ w
 refine ⟨⟨?_, fun t' => ?_⟩, Metric.ball_subset_closedBall (v.body_subset_disk i)⟩
 · rw [← FramedSubmanifold.frame_ne, (v.frame_inside _ i).self_of_nhds, FramedSubmanifold.frame_ne]; exact (t.sheet.mem_pushforward_apply B.chart (B.disk_subset_source w)).2 p
 change B.chart y∈ slotInteriors g.holes at t'; rw [v.interiors_child] at t'; rcases t' with yk|u
 ·
   apply k; apply (B.chart.injOn_source.mem_image_iff ?_ (B.disk_subset_source w)).mp ((interiors_children B _) ▸ yk);
   exact (Puncture.interiors_subset_bodies _).trans ((bodies_subset_disk _).trans
       (Metric.ball_subset_closedBall.trans B.disk_subset_source))
 exact disjoint_left.mp v.apart i (Puncture.interiors_subset_bodies _ u)

end Expands

variable (t : DiskReading.Filling H K') (l r : List (DiskReading.Slot H))
local notation "Z" => t.toIndexed.parent B
local notation "ll" => t.toIndexed.children B

private lemma frame_near (u : f.holes = l++ (t.toIndexed.parent B)::r) (x : AmbientSpace)
    (k : x ∈ B.boundary) :
    f.sheet.frame=ᶠ[𝓝 x] (t.sheet.pushforward B.chart).frame := by
 obtain ⟨z, p, rfl⟩ := k; have i : z ∈ unitBall := Metric.sphere_subset_closedBall p
 apply (B.chart.eventually_iff_comp (B.disk_subset_source i)).mpr
 have j : z ≠ 0 := ne_zero_of_mem_unit_sphere (show ThreeSphere from ⟨z, p⟩); have h : z ∉ disk 4 := fun q => ne_of_lt (show _ < _ from q) p
 have v := (f.valid.matching Z (by simp [u])).collar z i j
 filter_upwards [v, t.valid.outerCollar _ h, B.chart.open_source.mem_nhds
     (B.disk_subset_source i)] with x v t p
 apply ContinuousLinearMap.ext; intro y; obtain ⟨w, rfl⟩ := (B.chart.tangentIso p).surjective y
 exact (DFunLike.congr_fun v w).trans ((DFunLike.congr_fun t w).symm.trans
     (FramedSubmanifold.pushforward_frame_apply _ _ p w).symm)

omit B in
lemma mem_holes (k : f.holes = l++ z::r) (s : DiskReading.Slot H) (v : s ∈ l++r) : s ∈ f.holes := by
  rw [k]; exact List.mem_append.mpr ((List.mem_append.mp v).imp_right (List.mem_cons_of_mem z))

private lemma includeHole_matches (L : DiskReading.Filling H K') (x : DiskReading.Slot H)
    (p : x ∈ L.holes) :
    (includeHole B x).Matches (L.sheet.pushforward B.chart) := by
 rw [includeHole_eq_rechart B x (L.valid.fits x p)]; let v := L.valid.fits x p; let S := x.rechart (x.port.place B.chart B.preserves_orientation (v.trans (Metric.ball_subset_closedBall.trans B.disk_subset_source)))
 have s := L.valid.matching x p
 have e : x.port.body ⊆ B.chart.source :=
   v.trans (Metric.ball_subset_closedBall.trans B.disk_subset_source)
 have w : closedDisk 4 ⊆ (x.port.chart.trans B.chart).source := S.port.disk_subset_source
 refine ⟨mt (FramedSubmanifold.mem_pushforward_apply L.sheet B.chart (e (x.port.center_body ℬ))).mp
     s.omitted, fun z k a => ?_⟩
 filter_upwards [(x.port.chart.trans B.chart).open_source.mem_nhds (w k), s.collar z k a] with y b j
 apply ContinuousLinearMap.ext; intro r
 change (L.sheet.pushforward B.chart).frame (B.chart (x.port.chart y))
   (((x.port.chart.trans B.chart).tangent y) r) = _
 rw [tangent_trans x.port.chart B.chart b]; exact (L.sheet.pushforward_frame_apply B.chart (show _ from b.2) _).trans (DFunLike.congr_fun j r)

private lemma children_apart : (t.toIndexed.children B).Pairwise DiskReading.Slot.Apart := by
 rw [children_eq_map]; apply List.pairwise_map.mpr
 have f := t.valid.apart
 rw [List.pairwise_iff_get] at f ⊢
 intro i j h
 let a := t.holes.get i; let z := t.holes.get j
 change Disjoint (includeHole B a).port.body (includeHole B z).port.body
 have s := t.valid.fits a (List.get_mem ..); have t := t.valid.fits z (List.get_mem ..)
 rw [includeHole_eq_rechart B a s, includeHole_eq_rechart B z t, Slot.rechart_port, Slot.rechart_port, EmbeddedBall.place_body, EmbeddedBall.place_body, Set.disjoint_left]; rintro _ ⟨x, k, rfl⟩ ⟨y, m, c⟩
 have v := f i j h; exact disjoint_left.mp (show a.Apart z from v) k (B.chart.injOn_source (B.disk_subset_source (Metric.ball_subset_closedBall (t m))) (B.disk_subset_source (Metric.ball_subset_closedBall (s k))) c ▸ m)

lemma exists_expansion (a : f.holes = l++ t.toIndexed.parent B::r) : ∃ g, Expands t B l r f g := by
 let x := frame_near B f t l r a
 let y :=
   fun z (k : z ∈ B.body\ B.inside) => (x z (((B.body_eq ▸ k.1) : z ∈ B.inside ∪
           B.boundary).resolve_left k.2)).symm
 let F := BallSplitting.SheetGluing.sheet B.inside_open B.body_closed B.inside_sub y
 have i₀ {x} (h : x ∈ B.body) : F.frame=ᶠ[𝓝 x] (t.sheet.pushforward B.chart).frame :=
   BallSplitting.SheetGluing.inside _ _ _ _ h
 have i₁ {x} (h : x ∉ B.inside) : F.frame=ᶠ[𝓝 x] f.sheet.frame :=
   BallSplitting.SheetGluing.outside _ _ _ _ h
 have q := apart_of_insert f _ a; have m : Disjoint B.body (holeBodies (l++r)) := q.2
 have d := bodies_children_subset B t
 have v : B.body ⊆ disk 4 :=
   f.valid.fits (t.toIndexed.parent B) (a.symm ▸ List.mem_append.mpr (Or.inr (List.mem_cons_self)))
 let P := (l++r)
 have k : IsFilling K (ll++P) F := by
   -- Exact graft components.
   constructor
   · exact List.pairwise_append.mpr ⟨children_apart B t, q.1,
         fun _ x _ t => (m.mono ((subset_holeBodies x).trans (d.trans B.inside_sub))
           (subset_holeBodies t))⟩
   · intro s m; rcases List.mem_append.mp m with w|t; exacts [ (subset_holeBodies w).trans (d.trans (B.inside_sub.trans v)), f.valid.fits s (Substitution.mem_holes f _ l r a s t) ]
   · intro s m'; rcases List.mem_append.mp m' with w|w;
     · obtain ⟨u, i, e⟩ := List.mem_map.mp (children_eq_map B t ▸ w); apply DiskReading.Slot.Matches.congr s (e ▸ includeHole_matches B t u i); exact fun _ x => (i₀ (B.inside_sub (d (subset_holeBodies w x)))).symm
     exact DiskReading.Slot.Matches.congr _ (f.valid.matching s
         (Substitution.mem_holes f _ l r a s w))
       (fun _ i => (i₁ (mt (fun x => B.inside_sub x) (disjoint_right.mp m
             (subset_holeBodies w i)))).symm)
   · exact fun x i => (i₁ (mt (fun z => v (B.inside_sub z)) i)).trans (f.valid.outerCollar x i)
   rw [slotInteriors_append]
   suffices p' : F.support ∩ (slotInteriors ll ∪ slotInteriors P)ᶜ ∩ closedDisk 4=f.body∪ B.chart '' t.body by rw [p']; exact f.body_compact.union (t.body_compact.image_of_continuousOn (B.chart.continuousOn.mono (inter_subset_right.trans B.disk_subset_source)))
   have j : slotInteriors f.holes = B.inside∪ slotInteriors P := holes_formula _ _ a
   have S (x:AmbientSpace) (k:x∉B.inside) : x∈F.support ↔ x∈ f.sheet.support := by rw [← FramedSubmanifold.frame_ne,← FramedSubmanifold.frame_ne,(i₁ k).self_of_nhds]
   have R (x:AmbientSpace) (k:x∈unitBall) : B.chart x∈F.support ↔ x∈ t.sheet.support := by rw [←FramedSubmanifold.frame_ne, (i₀ (x:=B.chart x) (mem_image_of_mem _ k)).self_of_nhds,FramedSubmanifold.frame_ne]; exact (t.sheet.mem_pushforward_apply _ (B.disk_subset_source k))
   have v' (x:AmbientSpace) (k:x∈unitBall) : B.chart x∈ slotInteriors ll ↔ x∈slotInteriors t.holes := by rw [interiors_children]; exact B.chart.injOn_source.mem_image_iff ((Puncture.interiors_subset_bodies _).trans ((bodies_subset_disk _).trans (Metric.ball_subset_closedBall.trans B.disk_subset_source))) (B.disk_subset_source k)
   ext x; constructor
   · rintro ⟨⟨q, b⟩, p⟩
     by_cases i : x ∈ B.inside; swap
     · exact Or.inl ⟨⟨(S _ i).1 q, j.symm ▸ (fun t => t.elim i (mt Or.inr b))⟩, p⟩
     obtain ⟨v, h, rfl⟩ := i; let l := Metric.ball_subset_closedBall h
     exact Or.inr ⟨v, ⟨⟨(R _ l).1 q, fun s => b (Or.inl ((v' _ l).mpr s))⟩, l⟩, rfl⟩
   rintro (⟨⟨p,w⟩,i⟩|⟨x,⟨⟨p,w⟩,i⟩,rfl⟩)
   · have k : x ∉ B.inside∪ slotInteriors P := j ▸ w
     exact ⟨⟨(S _ (mt Or.inl k)).mpr p, fun h => k (h.imp_left (fun t => holes_in B _ t))⟩, i⟩
   have h : B.chart x ∈ B.body := mem_image_of_mem _ i
   exact ⟨⟨(R _ i).2 p, fun t => t.elim (fun y => w ((v' _ i).1 y)) (fun y => disjoint_left.mp m h
           (Puncture.interiors_subset_bodies _ y))⟩, Metric.ball_subset_closedBall (v h)⟩
 let g : DiskReading.Filling H K := {
   holes := l++ll++r
   sheet := F
   valid:=k.perm (by rw [←List.append_assoc]; exact (List.perm_append_comm ..).append_right _) }
 exact ⟨g, a, rfl, fun x p => i₁ p, fun x p => i₀ p⟩
end Substitution

end

end OAI.Geometry.Skein.DiskLabels

namespace OAI.Geometry.Skein.DiskLabels

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut

noncomputable section

open EulerShift DotInsertion Puncture Puncture.BoundaryValue
namespace DotNaturality
variable {H : BallOperations} {K K' : FramedLink} (f : DiskReading.Filling H K)

lemma mem_closure_interior {x : AmbientSpace} (a : x ∈ f.body) : x ∈ closure (interior f) := by
 let y : f.sheet.support := ⟨x, a.1.1⟩
 have p : y ∈ closure (interiorSupport f) := (accessible_of_mem f y a).1
 exact continuous_subtype_val.closure_preimage_subset _ p

lemma rim_mem_body {x : ThreeSphere} (v : x ∈ K.sheet.support) : x.val ∈ f.body :=
  (script_body f) ▸ (mem_ballSurface_iff f.toIndexed.ball x).2 v

lemma boundary_mem_body (t) (w : t ∈ f.holes) {x : ThreeSphere} (v : x ∈ t.link.sheet.support) :
    t.port.chart x.val ∈ f.body := by
 obtain ⟨l, r, s⟩ := List.mem_iff_append.mp w
 have i : t.port.chart x.val ∈ t.port.boundary := mem_image_of_mem _ x.prop
 have k := t.port.boundary_sub i
 have z := (f.valid.matching t w).collar
 refine ⟨⟨(mem_rim_support t.port _ z x).2 v, fun h => ?_⟩, Metric.ball_subset_closedBall
     (f.valid.fits _ w k)⟩
 change t.port.chart x.val ∈ slotInteriors _ at h; rw [Substitution.holes_formula f _ s] at h; exact h.elim (fun z => Set.disjoint_right.mp t.port.inside_disj_boundary i z) (fun z => Set.disjoint_left.mp (Substitution.apart_of_insert f _ s).2 k (Puncture.interiors_subset_bodies _ z))

end DotNaturality

namespace Substitution.Expands
variable {H : BallOperations} {K L : FramedLink} {B D : EmbeddedBall ℬ}
  {l r : List (DiskReading.Slot H)} {f g : DiskReading.Filling H K} {t : DiskReading.Filling H L}
variable (v : Expands t B l r f g)
include v
private lemma outer_disjoint (q : FramedBall f.sheet (usable f) D) : Disjoint D.body B.body := by
 have b : B.body ⊆ holeBodies f.holes :=
   subset_holeBodies (v.parent_holes.symm ▸ (List.mem_append.mpr (Or.inr (List.mem_cons_self)) : _))
 exact (disjoint_body f q).symm.mono_right b

private lemma outerFramedBall (q : FramedBall f.sheet (usable f) D) :
    FramedBall g.sheet (usable g) D := by
 refine ⟨q.body_subset.trans v.free_subset, fun x k => ?_⟩
 have i : D.chart x ∉ B.inside :=
   Set.disjoint_left.mp ((v.outer_disjoint q).mono_right B.inside_sub) (mem_image_of_mem _ k)
 filter_upwards [D.chart.continuousAt (D.disk_subset_source k)|>.eventually (v.frame_outside _ i),
     q.near _ k] with y p w
 exact (congrArg (fun z => ContinuousLinearMap.comp z (D.chart.tangent y)) p).trans w

private lemma puncture_outer {j} (z : H.Label unknot j) (a : FramedBall f.sheet (usable f) D) :
    Expands t B (Slot.mk D unknot j z::l) r (insertLabel f a z)
      (insertLabel g (v.outerFramedBall a) z) := by
 constructor
 · change _::f.holes = _; rw [v.parent_holes]; rfl
 · change _::g.holes = _; rw [v.child_holes]; rfl
 · intro x m; by_cases i : x ∈ D.inside; swap; exact ((v.outerFramedBall a).patch_out i).trans ((v.frame_outside _ m).trans (a.patch_out i).symm)
   exact ((v.outerFramedBall a).patch_in (D.inside_sub i)).trans (a.patch_in (D.inside_sub i)).symm
 intro x m; exact ((v.outerFramedBall a).patch_out (mt (fun z => D.inside_sub z) (disjoint_right.mp (v.outer_disjoint a) m))).trans (v.frame_inside _ m)

lemma outer_insertionValue {j} (s : EvaluationLaws H) {x : AmbientSpace} (h : x ∈ f.body)
    (z : H.Label unknot j) :
    BoundaryValue.insertionValue f s j z x = BoundaryValue.insertionValue g s j z x := by
 have k :
     ∀ᶠ y in 𝓝[interior f] x, BoundaryValue.insertionValue f s j z y =
       BoundaryValue.insertionValue f s j z x :=
   (locally_constant_insertionValue f s j z x h).filter_mono (nhdsWithin_mono x inter_subset_left)
 have e :
     ∀ᶠ y in 𝓝[interior f] x, BoundaryValue.insertionValue g s j z y =
       BoundaryValue.insertionValue g s j z x :=
   (locally_constant_insertionValue g s j z x (v.body_subset h)).filter_mono
     (nhdsWithin_mono x (inter_subset_left.trans v.body_subset))
 have := mem_closure_iff_nhdsWithin_neBot.mp (DotNaturality.mem_closure_interior f h)
 obtain ⟨y, p, k, m⟩ := Filter.nonempty_of_mem (inter_mem  self_mem_nhdsWithin (inter_mem k e))
 obtain ⟨B, d, T⟩ :=
   FramedBall.exists_ball_at (usable_open f) ((mem_interior_iff f).1 p).2
     ((mem_interior_iff f).1 p).1
 refine k.symm.trans ((Eq.trans ?_ (v.puncture_outer z d|>.evaluation_eq s)).trans (Eq.trans ?_ m))
 · rw [←T]; exact BoundaryValue.insertionValue_eq_evaluation f s _ z d
 rw [←T]; exact (BoundaryValue.insertionValue_eq_evaluation g s _ z (v.outerFramedBall d)).symm

private abbrev placeBall (B : EmbeddedBall ℬ) (p : FramedBall t.sheet (usable t) D) :=
  D.place B.chart B.preserves_orientation ((Puncture.body_subset_disk _ p).trans
      (Metric.ball_subset_closedBall.trans B.disk_subset_source))

private lemma innerFramedBall (p : FramedBall t.sheet (usable t) D) :
    FramedBall g.sheet (usable g) (placeBall B p) := by
 refine ⟨?_, fun x k => ?_⟩
 · unfold placeBall; rw [EmbeddedBall.place_body]; exact (image_mono p.body_subset).trans v.image_free_subset
 let f := placeBall B p; have e : f.chart x ∈ B.body := mem_image_of_mem _ (Metric.ball_subset_closedBall (Puncture.body_subset_disk _ p (mem_image_of_mem _ k)))
 filter_upwards [f.chart.open_source.mem_nhds (f.disk_subset_source k),
     (f.chart.continuousAt (f.disk_subset_source k)).eventually (v.frame_inside _ e),
     p.near x k] with y i t d
 apply ContinuousLinearMap.ext; intro z
 change g.sheet.frame (f.chart y) (( (D.chart.trans B.chart).tangent y) z) = _
 rw [show g.sheet.frame _ = _ from (show g.sheet.frame (f.chart y) = _ from t), tangent_trans D.chart B.chart i]; exact (FramedSubmanifold.pushforward_frame_apply _ _ (show D.chart y ∈ B.chart.source from i.2) _).trans (DFunLike.congr_fun d z)

private lemma innerFramedBall_frame (a : FramedBall t.sheet (usable t) D) {x : AmbientSpace}
    (i : x ∈ B.body) :
    (v.innerFramedBall a).puncturedSurface.frame=ᶠ[𝓝 x]
      (a.puncturedSurface.pushforward B.chart).frame := by
 let y := B.chart.symm x; have m := B.body_sub_target i; have j : B.chart y = x := B.chart.apply_symm_apply m
 let d := placeBall B a; by_cases k : x ∈ d.inside
 · refine ((v.innerFramedBall a).patch_in (d.inside_sub k)).trans ?_
   have rust :
       unknot.cone.pushforward d.chart = (unknot.cone.pushforward D.chart).pushforward B.chart :=
     (unknot.cone.pushforward_pushforward ..).symm
   rw [rust]
   have p : y ∈ D.body := by
     have p := d.inside_sub k; unfold d placeBall at p; rw [EmbeddedBall.place_body] at p
     obtain ⟨w, d', e⟩ := p; unfold y; exact ((B.chart.injOn_source (B.disk_subset_source (Metric.ball_subset_closedBall (Puncture.body_subset_disk t a d'))) (B.chart.mem_source m) (e.trans j.symm)) ▸ d')
   filter_upwards [B.chart.open_target.mem_nhds m, (B.chart.symm.continuousAt m).eventually
       (a.patch_in p)] with z q v
   exact (FramedSubmanifold.pushforward_frame _ B.chart q).trans
     ((congrArg (fun n => ContinuousLinearMap.comp n _) v.symm).trans
       (FramedSubmanifold.pushforward_frame _ _ q).symm)
 have p : y ∉ D.inside := by
   intro u
   unfold d placeBall at k; rw [EmbeddedBall.place_inside] at k; exact k ⟨_, u, j⟩
 refine ((v.innerFramedBall a).patch_out k).trans ((v.frame_inside _ i).trans ?_)
 filter_upwards [B.chart.open_target.mem_nhds m, (B.chart.symm.continuousAt m).eventually
     (a.patch_out p)] with z q v
 exact (FramedSubmanifold.pushforward_frame _ B.chart q).trans
   ((congrArg (fun n => ContinuousLinearMap.comp n _) v.symm).trans
     (FramedSubmanifold.pushforward_frame _ _ q).symm)

-- Sign interchange requires first coordinate 0 here. all our transfer uses that.
lemma inner_insertionValue {R : DiskReading.Filling H K} (a : FramedBall t.sheet (usable t) D)
    (z : H.Label unknot (0, 1)) (s : EvaluationLaws H) (q : R.holes =
      l++ (insertLabel t a z).toIndexed.parent B :: r) (t' : R.sheet = f.sheet) :
    BoundaryValue.insertionValue g s (0, 1) z (B.chart (D.center ℬ)) = R.evaluation := by
 let E := insertLabel t a z; let F := insertLabel g (v.innerFramedBall a) z
 have b : B.chart (D.center ℬ) = (placeBall B a).center ℬ := rfl
 rw [b, BoundaryValue.insertionValue_eq_evaluation g s _ z (v.innerFramedBall a)]; change F.evaluation = _
 let H' := E.toIndexed.children B
 have hK : H' = Slot.mk (placeBall B a) unknot (0, 1) z :: (t.toIndexed.children B) := by
    rw [show H' = _ from children_eq_map B E]; unfold E insertLabel; dsimp only; rw [List.map_cons, includeHole_eq_rechart, children_eq_map]; rfl; exact Puncture.body_subset_disk _ a
 have u : SignedPerm DiskReading.Slot.h F.holes (l++H'++r) 1 := by
    change SignedPerm DiskReading.Slot.h (_:: g.holes) _ _; rw [hK, v.child_holes, List.append_assoc, List.append_assoc, List.cons_append]
    convert (SignedPerm.block DiskReading.Slot.h [Slot.mk (placeBall B a) unknot (0, 1) z] l).suffixWith ((t.toIndexed.children B)++r) using 1 <;> simp [DiskReading.Slot.h]
 let J := F.perm _ u.perm
 refine Eq.trans ?_ (Eq.symm (Expands.evaluation_eq (g := J) ⟨q, rfl, ?_,
         fun _ i => v.innerFramedBall_frame _ i⟩ s))
 · exact (s.exchange u (show F.sheet = J.sheet from rfl)).trans (one_smul ..)
 intro x k; rw [t']; refine ((v.innerFramedBall a).patch_out ?_).trans (v.frame_outside _ k)
 refine fun m => k ?_; have g := (placeBall B a).inside_sub m; unfold placeBall at g; rw [EmbeddedBall.place_body] at g; exact image_mono (Puncture.body_subset_disk _ a) g

end Substitution.Expands

namespace DotNaturality
open Substitution
variable {H : BallOperations} {K : FramedLink} (s : EvaluationLaws H) (h : HasEulerShift H)
  (p : DiskReading.Filling H K) (z : H.Label unknot (0, 1))

private abbrev cylinder := DotInsertion.cylinder K p.degree p.label

private lemma insertionValue_inner {g : DiskReading.Filling H K}
    (j : Expands p innerBall [] [] (DotNaturality.cylinder p) g) (x : AmbientSpace)
    (t : x ∈ p.body) :
    BoundaryValue.insertionValue p s _ z x = BoundaryValue.insertionValue g s _ z
      (innerBall.chart x) := by
 have Q : MapsTo innerBall.chart (interior p) g.body :=
   fun x t => j.image_body_subset (mem_image_of_mem _ t.1)
 have w :=
   ((locally_constant_insertionValue g s _ z _ (j.image_body_subset
           (mem_image_of_mem _ t))).filter_mono (le_refl _))
 have w' : Tendsto innerBall.chart (𝓝[interior p] x) (𝓝[g.body] (innerBall.chart x)) :=
   ((innerBall.chart.continuousAt (innerBall.disk_subset_source
           t.2)).continuousWithinAt.tendsto_nhdsWithin Q)
 let := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_interior p t)
 obtain ⟨y, m, E, G⟩ :=
   Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin
       (inter_mem ((locally_constant_insertionValue p s _ z x t).filter_mono
           (nhdsWithin_mono x (t := p.body) (s := interior p) inter_subset_left))
         (w'.eventually w)))
 obtain ⟨B, q, l⟩ :=
   FramedBall.exists_ball_at (usable_open p) ((mem_interior_iff p).1 m).2
     ((mem_interior_iff p).1 m).1
 refine E.symm.trans ((Eq.trans (b := (insertLabel p q z).evaluation) ?_ ?_).trans
     (show BoundaryValue.insertionValue g s _ z (innerBall.chart y) = _ from G))
 · exact l ▸ BoundaryValue.insertionValue_eq_evaluation p s _ z q
 · let R := insertLabel p q z; rw [←l]
   refine Eq.trans ?_ ((j.inner_insertionValue q z s (R := DotNaturality.cylinder R) rfl rfl).symm)
   exact (evaluation_cylinder K s R.degree R.label).symm

lemma insertionValue_eq_dot (x : ThreeSphere) (i : x ∈ K.sheet.support) :
    BoundaryValue.insertionValue p s _ z x.val = (DotInsertion.dot s h z).onTotal K x p.evaluation := by
 obtain ⟨g, G⟩ := Substitution.exists_expansion innerBall (DotNaturality.cylinder p) p [] [] rfl
 have k := insertionValue_inner s p z G _ (rim_mem_body p i)
 let V := DotNaturality.cylinder p
 erw [Filling.evaluation, DotAction.onTotal_includeLabel (dot ..), includeLabel_dot _ _ _ _ _ _ i,
     insertionValue_eq_at_radius K s _ _ x i z (-1) (by norm_num [radialInterval])]
 exact k.trans ((G.outer_insertionValue s (DotInsertion.radial_mem_body K p.degree p.label x (-1)
         (by norm_num [radialInterval]) i) z).symm)

lemma insertionValue_substitute {j} (x : ThreeSphere) {L} {B : EmbeddedBall ℬ}
    (v : x ∈ L.sheet.support) (a : H.Label L j) (q : DiskReading.Filling H K)
    (t : p.ReplaceLabel q B a ((DotInsertion.dot s h z).dot L x j a)) :
    BoundaryValue.insertionValue p s _ z (B.chart x.val) = q.evaluation := by
 let r := DotInsertion.cylinder L j a
 obtain ⟨g, G⟩ :=
   Substitution.exists_expansion B p r t.l t.r
     (by rw [t.small, show r.toIndexed.parent B = _ from parent_cylinder _ s h j a])
 obtain ⟨D, w, i⟩ := exists_midBall L j a x v
 have d0 : B.chart x.val ∈ p.body :=
   boundary_mem_body p ⟨B, L, j, a⟩ (t.small.symm ▸ List.mem_append.mpr
       (Or.inr (List.mem_cons_self))) v
 have k :=
   G.inner_insertionValue w z s (q := (show q.holes =
         t.l++_ from (by rw [t.large, DotInsertion.compare_ball_insertions L s h j a x v z w i])))
     t.sheet.symm
 rw [i] at k; rw [G.outer_insertionValue s d0 z]
 refine Eq.trans ?_ k

 let S (u : ℝ) := B.chart (RadialCoordinates.radial (u, x))
 have l : S '' radialInterval ⊆ g.body := by
   rintro _ ⟨y, j, rfl⟩; exact G.image_body_subset (mem_image_of_mem B.chart (DotInsertion.radial_mem_body L _ a x y j v))
 let f : IsPreconnected (S '' radialInterval) := isPreconnected_Icc.image _ (ContinuousOn.comp B.chart.continuousOn (show Continuous (fun y : ℝ => RadialCoordinates.radial (y, x)) from (by simp only [RadialCoordinates.radial_apply]; fun_prop)).continuousOn (fun y (d : y ∈ radialInterval) => B.disk_subset_source (radial_mem_closedDisk.mpr d.2)))
 rw [show x.val = RadialCoordinates.radial (0, x) by simp]
 exact BoundaryValue.insertionValue_constant g s _ z l f (mem_image_of_mem S
     (show 0 ∈ radialInterval by norm_num [radialInterval])) (mem_image_of_mem S
     (show midDepth ∈ radialInterval by norm_num [radialInterval, midDepth]))

theorem dot_compatible : (DotInsertion.dot s h z).SlideLaws := by
 constructor
 · intro L P i t x r y p; exact dot_constant L s h x (i r) z P i t r p
 intro K p; refine ⟨BoundaryValue.insertionValue p s _ z, fun U u v x r y p' => BoundaryValue.insertionValue_constant p s _ z u v r p', fun x i => insertionValue_eq_dot s h p z x i, ?_⟩
 intro L q B x r j a p'; exact insertionValue_substitute s h p z x r a q p'

end DotNaturality

end

end OAI.Geometry.Skein.DiskLabels
