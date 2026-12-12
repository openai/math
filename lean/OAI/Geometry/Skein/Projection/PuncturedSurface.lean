import OAI.Geometry.Skein.Projection.BallEvaluation

/-!
Retract the conical ends to compare the full surface with its truncation outside the input balls.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set _root_.Topology OAI.Topology.AlexanderSpanier ContinuousMap
open scoped Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma pullback_leftInverse [CompactSpace X] (e : X ≃ₕ Y) (i : ℕ) :
    Function.LeftInverse ((pullback (R := ℚ) _ e.continuous).onH i)
        ((pullback (R := ℚ) _ e.symm.continuous).onH i) := by
 intro v
 rw [OAI.Topology.AlexanderSpanier.pullback_comp]
 obtain ⟨h⟩ := e.left_inv
 exact (DFunLike.congr_fun (pullback_eq_of_homotopy h i) v).trans (pullback_id _ _)

def cohomologyEquiv [CompactSpace X][CompactSpace Y] (e : X ≃ₕ Y) (i : ℕ) :=
 LinearEquiv.ofBijective _ ⟨(pullback_leftInverse e i).injective,
     (pullback_leftInverse e.symm i).surjective⟩

lemma count_of_homotopyEquiv {s : Set X} {k : Set Y}
    (e : s ≃ₕ k){n a} (h : EulerBound s n a)(r : IsCompact k) : EulerBound k n a := by
 have := isCompact_iff_compactSpace.mp h.compact
 have := isCompact_iff_compactSpace.mp r
 exact ⟨r, ⟨Complex.FiniteCohomology.of_equiv (fun i => (cohomologyEquiv e i).symm)
       h.finiteBelow.finiteCohomology, fun i j =>
   @Function.Injective.subsingleton _ _ _ (cohomologyEquiv e i).symm.injective (h.finiteBelow.2 i j)⟩,
    (Complex.euler_equiv (cohomologyEquiv e)).symm.trans h.euler_eq⟩

open scoped unitInterval

structure PartialDeformation {X : Type} where
 s : Set X
 f : I×X→X

variable {T K : Set X}

structure ValidDeformation (T K : Set X) (c : PartialDeformation (X := X)) : Prop where
 closed : IsClosed c.s
 cont : ContinuousOn c.f (univ ×ˢ (T∩c.s))
 initial_eq (x)(m : x ∈ T)(l : x ∈ c.s) : c.f (0, x) = x
 fixed (p : I×X)(m : p.2 ∈ T)(l : p.2 ∈ c.s)(s : p.2 ∈ K) : c.f p = p.2
 mapsTo (p : I×X)(m : p.2 ∈ T)(l : p.2 ∈ c.s) : c.f p ∈ T
 endpoint_mem (x)(m : x ∈ T)(l : x ∈ c.s) : c.f (1, x) ∈ K

def deformationDomain (T K:Set X)(l:List (PartialDeformation (X:=X))) : Set (I×T):={p | p.2.val∈K ∨ ∃c∈l,p.2.val∈PartialDeformation.s c}

def applyDeformations (T : Set X) (l : List (PartialDeformation (X := X))) (p : I×T) : X :=
 match l with
 | [] =>p.2.val
 | c::l=> if p.2.val∈c.s then c.f (p.1,p.2) else applyDeformations T l p

lemma deformation_eqOn {l : List (PartialDeformation (X := X))}
    (u : IsClosed K)
    (q : l.Pairwise fun c d => ∀x ∈ T, x ∈ c.s→x ∉ d.s)
    (r : ∀c ∈ l, ValidDeformation T K c) :
   IsClosed (deformationDomain T K l) ∧ ContinuousOn (applyDeformations T l)
     (deformationDomain T K l) ∧
   (∀p : I×T, applyDeformations T l p ∈ T) ∧
   (∀p : I×T, p.2.val ∈ K→ applyDeformations T l p = p.2.val) ∧
   (∀x : T, applyDeformations T l (0, x) = x.val) ∧
   (∀x : T, (1, x) ∈ deformationDomain T K l→applyDeformations T l (1, x) ∈ K) := by
 have a : Continuous fun p : I×T => p.2.val := continuous_subtype_val.comp continuous_snd
 induction l with
 | nil=>
   have :deformationDomain T K []=(fun p:I×T=>p.2.val) ⁻¹' K:= Set.ext fun _=>by simp [deformationDomain]
   rw[this]
   exact ⟨u.preimage a, a.continuousOn, fun p => p.2.prop, fun _ _ => rfl, fun _ => rfl,
       fun _ => id⟩
 | cons c l ih=>
   obtain ⟨e, g, w, d, f, h⟩ :=
     ih (List.pairwise_cons.mp q).2 (fun _ i => r _ (List.mem_cons_of_mem _ i))
   let m := r c (List.mem_cons_self)
   let j := (fun p : I×T => p.2.val) ⁻¹' c.s
   have y : IsClosed j := m.closed.preimage a
   have p₁(z:I×T)(n:z∈j):applyDeformations T (c::l) z=c.f (z.1,z.2):=by rw[applyDeformations, ite_eq_left (show z.2.val∈c.s from n)]
   have p₂(z : I×T)(n : z ∈ deformationDomain T K l) :
       applyDeformations T (c::l) z = applyDeformations T l z := by
      rw [applyDeformations]
      split_ifs with i
      · rcases n with n|⟨b,w,t⟩
        · exact (m.fixed (z.1, z.2) z.2.prop i n).trans (d z n).symm
        exact ((List.pairwise_cons.mp q).1 b w _ z.2.prop i t).elim
      rfl

   rw [show deformationDomain T K (c::l) = deformationDomain T K l ∪ j by ext p; simp [deformationDomain, j]; rw [@or_comm (p.2.val ∈ c.s), ←or_assoc]]
   refine ⟨ e.union y, (g.congr (fun z h => p₂ z h)).union_of_isClosed
      ((m.cont.comp ((continuous_fst.prodMk a).continuousOn) (s := j)
        (fun z h => ⟨trivial, z.2.prop, h⟩)).congr (fun z h => p₁ z h)) e y, ?_, ?_, ?_, ?_⟩
   · intro z; rw[applyDeformations];split_ifs with i
     · exact m.mapsTo _ z.2.prop i
     exact w z
   · exact fun z n => (p₂ z (.inl n)).trans (d z n)
   · intro z; rw[applyDeformations];split_ifs with i
     · exact m.initial_eq _ z.prop i
     exact f z
   · intro z hz; rcases hz with k|k
     · rw[p₂ _ k]; exact h _ k
     rw[p₁ _ k]; exact m.endpoint_mem _ z.prop k

lemma homotopy_of_deformations {l : List (PartialDeformation (X := X))}
    (u : IsClosed K)
    (q : l.Pairwise fun c d => ∀x ∈ T, x ∈ c.s→x ∉ d.s)
    (r : ∀c ∈ l, ValidDeformation T K c)
    (w : ∀x ∈ T, x ∈ K ∨ ∃c ∈ l, x ∈ PartialDeformation.s c) :
    Nonempty (T ≃ₕ ↥(T∩K)) := by
 obtain ⟨_, e, m, i, b, g⟩ := deformation_eqOn u q r
 have a : Continuous (applyDeformations T l) :=
   continuous_iff_continuousAt.mpr fun x => (e _ (w _ x.2.prop)).continuousAt
    (Filter.mem_of_superset Filter.univ_mem (fun y _ => w _ y.2.prop))
 have t(x : T) : applyDeformations T l (1, x) ∈ T∩K := ⟨m _, g x (w _ x.prop)⟩
 refine ⟨⟨⟨fun x => ⟨_, t x⟩, (a.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
        ContinuousMap.inclusion inter_subset_left, .symm ⟨⟨⟨fun z => ⟨_, m z⟩, a.subtype_mk _⟩,
           fun _ => Subtype.ext (b _), fun _ => rfl⟩⟩, ?_⟩⟩
 refine (?_ : ∀ {x y : C(↥(T∩K),↥(T∩K))}, x = y→x.Homotopic y)
   (ContinuousMap.ext fun x => Subtype.ext (i (1, _) x.prop.2))
 rintro _ _ rfl
 exact .refl _

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open scoped unitInterval

abbrev conjugateDilation (F : AmbientHomeomorph) (k : ℝ) (x : SpaceTime) := F (k • F.symm x)

def radialCut(F : AmbientHomeomorph) (g : SpaceTime→ℝ) (a : ℝ) (L : Set SpaceTime) :
    PartialDeformation (X := SpaceTime) :=
 ⟨L, fun p => conjugateDilation F (AffineMap.lineMap (g p.2) a (↑p.1 : ℝ)/g p.2) p.2⟩

lemma radial_cut
 {T K L : Set SpaceTime} {g : SpaceTime→ℝ}{F : AmbientHomeomorph}{a : ℝ}
 (i : 0 < a)
 (z : IsClosed L)
 (c : Continuous g)
 (m : ∀x ∈ T, x ∈ L→ 0 < g x)
 (w : ∀x ∈ T, x ∈ L→x ∈ K → g x = a)
 (map : ∀x ∈ T, x ∈ L→∀k : ℝ, 0 < k→ k*g x ∈ uIcc (g x) a →
       conjugateDilation F k x ∈ T ∧ (k*g x = a→ conjugateDilation F k x ∈ K)) :
 ValidDeformation T K (radialCut F g a L) := by
 have h (x)(d : x ∈ T)(l : x ∈ L)(t : I) :=
     let u := m x d l
     let f :=
       show AffineMap.lineMap (g x) a t.val ∈ uIcc (g x) a from segment_eq_uIcc
         (g x) a ▸ lineMap_mem_segment ℝ (g x) a t.prop
     map x d l (AffineMap.lineMap (g x) a t.val/g x) (div_pos
         ((lt_min u i).trans_le f.1) u) ((div_mul_cancel₀ _ u.ne').symm ▸ f)
 refine ⟨z, fun p t => ?_, ?_, ?_, fun p d l => (h p.2 d l p.1).1, fun x d l => (h x d l 1).2
     (by simp [(m x d l).ne'])⟩
 · apply ContinuousAt.continuousWithinAt
   unfold radialCut conjugateDilation; dsimp
   rw[show (fun z : I×SpaceTime => F _) =
       (fun z => F (((z.1.val*(a-g z.2)+g z.2)/g z.2) • F.symm z.2)) from
      funext fun _=>by rw [AffineMap.lineMap_apply_ring']]
   fun_prop (disch := exact (m _ t.2.1 t.2.2).ne')
 · intros x d l
   simp [radialCut, conjugateDilation, (m x d l).ne']
 intros p d l k
 have := w _ d l k
 simp [radialCut, conjugateDilation, this, i.ne']

namespace LinkFamily
open GenericLink ContinuousMap
variable {n : ℕ} {C : LinkFamily n} {N : GenericLink} {W : FramedSurface}

def truncatedCone (M : GenericLink) (y : Space) (a : ℝ) : Set SpaceTime :=
    (fun z : ℝ×Space => (z.1, z.1 • z.2+y)) '' (Icc 0 a ×ˢ M.curve.support)

variable {M : GenericLink} {a : ℝ} {x : SpaceTime} {y : Space}

lemma closed_truncatedCone (M : GenericLink) (y : Space) (a : ℝ) : IsClosed (truncatedCone M y a) :=
   ((isCompact_Icc.prod M.regular.1).image (by fun_prop)).isClosed

lemma time_le (h : x ∈ truncatedCone M y a) : x.1 ≤ a := by obtain ⟨_, ⟨u, _⟩, rfl⟩ := h; exact u.2

lemma mem_cone (h : x ∈ truncatedCone M y a) (e : 0 < x.1) : x ∈ (M.Cone y).support := by
 obtain ⟨z, ⟨u, ms⟩, rfl⟩ := h
 refine ⟨?_, e⟩
 exact (Projection.support_movingLink (s := id) (t := z.1) (ne_of_gt e)).mpr ⟨_, ms, rfl⟩

def vertexTranslation (y : Space) : AmbientHomeomorph := Homeomorph.addRight (GenericLink.vertex y)

lemma conjugate_dilation(y : Space) (k : ℝ) (x : SpaceTime) :
    conjugateDilation (vertexTranslation y) k x = zoom y y k x := by
 rw [zoom, vertexTranslation, conjugateDilation]
 rw[show (Homeomorph.addRight (GenericLink.vertex y)).symm x = x - GenericLink.vertex y from by
     exact (Homeomorph.symm_apply_eq _).mpr (sub_add_cancel ..).symm]
 rfl

lemma PositiveConicalMovie.truncation_homotopyEquiv (k : C.PositiveConicalMovie N W) :
   ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, Nonempty (W.support ≃ₕ W.slab a b) := by
 obtain ⟨s, h⟩ := eventually_atTop.mp k.toConicalMovie.conicalIsotopy.agrees_atTop
 filter_upwards [eventually_Ioc (k.agrees_near_zero.filter_mono nhdsWithin_le_nhds)
    , eventually_Ioc (C.locally_disjoint_projections.filter_mono nhdsWithin_le_nhds), self_mem_nhdsWithin] with a e sep pa
 filter_upwards [eventually_gt_atTop a, eventually_ge_atTop s] with b ab b'
 change 0 < a at pa
 let A := radialCut (vertexTranslation 0) Prod.fst b {x | b≤x.1}
 let f :=
   fun i => radialCut (vertexTranslation (C.centers i)) Prod.fst a (truncatedCone (C.links i)
       (C.centers i) a)
 let K:Set SpaceTime:={x|x.1∈Icc a b}
 rw [show W.slab a b = W.support∩K from Set.ext fun _ => and_comm]
 have seat(i)(x)(p : x ∈ ((C.links i).Cone (C.centers i)).support) :
     x.2.1 ∈ C.ProjectedSupport i x.1 := by
      obtain ⟨_, v, m, j⟩ := shell p
      exact ⟨v, m, (show x.1*v.1+(C.centers i).1 = (x.1•v+C.centers i).1 from rfl).trans
          (congrArg Prod.fst j.symm)⟩
 apply homotopy_of_deformations (l := A::List.ofFn f) (isClosed_Icc.preimage continuous_fst)
 · rw[List.pairwise_cons]
   refine ⟨?_, List.pairwise_ofFn.mpr fun i j d x m l z =>
     disjoint_left.mp (sep x.1 ⟨k.positive x m, time_le l⟩ d.ne)
       (seat _ x (mem_cone l (k.positive x m))) (seat _ x (mem_cone z (k.positive x m)))⟩
   simp only [List.mem_ofFn]
   rintro _ ⟨i, rfl⟩ x _ m t
   exact (not_le.mpr ab) (m.trans (time_le t))
 · simp only [List.mem_cons, List.mem_ofFn]
   have w(x : SpaceTime)(u : b ≤ x.1) := (show W.AgreeAt (N.Cone 0) x from h _ (b'.trans u) 0 x.2).1
   have q(x : SpaceTime)(v : x.1 ∈ Ioc 0 a) := (show W.AgreeAt C.cones x from (e x.1 v x.2)).1
   rintro _ (rfl|⟨i,rfl⟩)
   · apply radial_cut (pa.trans ab) (isClosed_le continuous_const continuous_fst) continuous_fst
       (fun _ m _ => k.positive _ m) (fun _ _ t v => le_antisymm v.2 t)
     intro x m z p l t
     rw[uIcc_of_ge (show b ≤ _ from z)] at t
     rw[conjugate_dilation]
     exact ⟨(w _ (by rw [time_zoom];exact t.1)).mpr
           ((scale l _ 0 0 x).1.mpr ((w _ z).mp m)),
         fun j=>show _∈Icc _ _ from by rw[time_zoom,j];exact right_mem_Icc.mpr ab.le⟩
   apply radial_cut pa (closed_truncatedCone ..) continuous_fst (fun _ m _ => k.positive _ m)
         (fun _ _ l v => le_antisymm (time_le l) v.1)
   intro x m z p l t
   rw[uIcc_of_le (time_le z)] at t
   rw[conjugate_dilation]
   exact ⟨(q _ (by rw[time_zoom]; exact ⟨(k.positive x m).trans_le t.1, t.2⟩)).mpr
          ((FramedSurface.mem_support_sum ..).mpr ⟨_, Finset.mem_univ _, (scale l _ _ _ x).1.mpr
            (mem_cone z (k.positive x m))⟩),
        fun j=> show _∈Icc _ _ from by rw [time_zoom,j]; exact left_mem_Icc.mpr ab.le⟩

 intro x m
 by_cases u : b ≤ x.1
 · exact Or.inr ⟨A, List.mem_cons_self, u⟩
 by_cases j : a ≤ x.1
 · exact Or.inl ⟨j, le_of_not_ge u⟩
 obtain ⟨i, _, v⟩ : ∃i ∈ Finset.univ, x ∈ ((C.links i).Cone (C.centers i)).support :=
     (FramedSurface.mem_support_sum ..).mp ((show W.AgreeAt C.cones x from
       e _ ⟨k.positive x m, le_of_not_ge j⟩ x.2).1.mp m)
 obtain ⟨r, g, d, t⟩ := shell v
 exact Or.inr ⟨f i, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨_, rfl⟩),
      (x.1, g), ⟨⟨r.le, le_of_not_ge j⟩, d⟩, Prod.ext rfl t.symm⟩

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

open ContinuousMap

lemma SurfaceMap.punctured_homotopyEquiv
    {B : ParametrizedCone}{l : List Projection.EmbeddedBall}{W : FramedSurface}
    (u : BallPresentation l B W)(e : ∀x : SpaceTime, 1 ≤ euclideanRadius x→ W.AgreeAt B.surface x)
    (s : ∀g ∈ l, ∀x ∈ EmbeddedBall.closedBall g, euclideanRadius x < 1) :
    Nonempty (W.support ≃ₕ (W.support ∩ {x| euclideanRadius x≤1∧∀g∈l,x∉EmbeddedBall.interior g}:Set SpaceTime)):=by

 let A:= radialCut 1 euclideanRadius 1 {x|1≤euclideanRadius x}
 let f(g : Projection.EmbeddedBall) := radialCut g.chart g.radius 1 g.closedBall
 apply homotopy_of_deformations (l := A::l.map f)
 · exact (isClosed_le euclideanRadius.continuous continuous_const).inter (by
      change IsClosed {x|∀g∈l,x∉EmbeddedBall.interior g}
      rw [show {x|∀g∈l,x∉EmbeddedBall.interior g}=(⋃g∈l,EmbeddedBall.interior g)ᶜ by simp [Set.ext_iff]]
      exact (isOpen_biUnion fun g _ => isOpen_lt (EmbeddedBall.continuous_radius _) continuous_const).isClosed_compl)
 · rw [List.pairwise_cons, List.pairwise_map]
   exact ⟨by rintro _ y;obtain ⟨g,m,rfl⟩:=List.mem_map.mp y;
             exact fun x _ k j => not_lt.mpr k (s g m _ j), u.disjoint.imp (fun i x _ h => disjoint_left.mp i h)⟩

 · simp only[List.mem_cons, List.mem_map]
   rintro _ (rfl|⟨g,t,rfl⟩)
   · apply radial_cut zero_lt_one (isClosed_le continuous_const euclideanRadius.continuous)
         euclideanRadius.continuous (fun _ _ h => zero_lt_one.trans_le h)
         (fun _ _ i v => le_antisymm v.1 i)
     intro x m p k i r
     rw[uIcc_of_ge (show _ ≤ euclideanRadius x from p)] at r
     change _ ∈ _ ∧ (_→k • x ∈ _)
     exact ⟨(e (k • x) (by rw[euclideanRadius.smul_of_nonneg i.le];exact r.1)).1.mpr
        ((B.regularCone.scale_invariant k i x).1.mpr ((e x p).1.mp m)), fun h =>
            have a : euclideanRadius (k • x) = 1 := (euclideanRadius.smul_of_nonneg i.le _).trans h
            ⟨a.le, fun g t l => not_lt.mpr a.ge (s g t _
               (le_of_lt (show g.radius _ < _ from l)))⟩⟩

   apply radial_cut zero_lt_one (isClosed_le g.continuous_radius continuous_const)
     g.continuous_radius ?_
       (fun _ _ m i => le_antisymm m (le_of_not_gt (i.2 g t)))
   · have : Std.Symm (fun g h : Projection.EmbeddedBall => g = h ∨ g.Disjoint h) :=
       ⟨fun _ _ e => e.imp Eq.symm (fun j => Disjoint.symm j)⟩
     let := this
     intro x m p k i r
     rw[uIcc_of_le (show g.radius x ≤ _ from p)] at r
     have y:euclideanRadius (k • g.chart.symm x)≤1:=by rw [euclideanRadius.smul_of_nonneg i.le]; exact r.2
     have z := (u.inputCones g t _ p).self_of_nhds.mem.mp (g.chart.apply_symm_apply x |>.symm ▸ m)
     have q(y)(b : g.radius y = 1) : ∀h ∈ l, y ∉ EmbeddedBall.interior h := by
       intro h n j
       have h' : g = h ∨ g.Disjoint h :=
         List.Pairwise.forall_of_forall (R := fun g h : Projection.EmbeddedBall => g = h ∨
             g.Disjoint h)
          (fun _ _ => Or.inl rfl) (u.disjoint.imp (fun j => Or.inr j)) t n
       have : h.radius y < 1 := j
       rcases h' with rfl|e
       · exact not_lt.mpr b.ge this
       exact disjoint_left.mp e b.le this.le

     exact ⟨(u.inputCones g t _ y).self_of_nhds.mem.mpr
         ((g.cone.regularCone.scale_invariant _ i _).1.mpr z),
         fun a => by
           have v : g.radius (conjugateDilation g.chart k x) = 1 := by
             rw [conjugateDilation, EmbeddedBall.radius_chart, euclideanRadius.smul_of_nonneg i.le]
             exact a
           exact ⟨(s g t _ v.le).le, q _ v⟩⟩
   intro x m p
   exact euclideanRadius.pos (fun y => g.cone.regularCone.avoidsOrigin
       (y ▸ (u.inputCones g t _ p).self_of_nhds.mem.mp
         (g.chart.apply_symm_apply x |>.symm ▸ m)))
 · intro x m
   by_cases a : euclideanRadius x ≤ 1
   swap
   · exact Or.inr ⟨A, List.mem_cons_self, le_of_not_ge a⟩
   by_cases b : ∃g ∈ l, x ∈ EmbeddedBall.interior g
   · obtain ⟨g, w, t⟩ := b
     exact Or.inr ⟨f g, List.mem_cons_of_mem _ (List.mem_map_of_mem w),
         le_of_lt (show g.radius x < 1 from t)⟩
   exact Or.inl ⟨a, fun _ i j => b ⟨_, i, j⟩⟩

namespace BallEvaluation
open OAI.Topology.AlexanderSpanier

def puncturedSheet(l : List InputBall) (S : FramedSheet) :=
  S.support ∩ (InputBall.interiors l)ᶜ ∩ closedDisk 4

theorem RepresentsMap.eulerCount {l : List InputBall} {d : ConePresentation} {S : FramedSheet}
    {i : ClosedMap}
  (v : ValidSheet d l S)(h : RepresentsMap d l S i) : EulerBound (puncturedSheet l S) 3 (-i.q) := by

 have c : IsCompact (puncturedSheet l S) :=
     (isCompact_closedBall (0 : AmbientSpace) 1) |>.of_isClosed_subset (by
         rw [← isOpen_compl_iff]
         apply isOpen_iff_mem_nhds.mpr
         intro y n
         by_cases p : y ∈ closedDisk 4
         swap
         · exact mem_of_superset (Metric.isClosed_closedBall.isOpen_compl.mem_nhds p) fun _ h m => h
             m.2
         by_cases j : y ∈ InputBall.interiors l
         · exact mem_of_superset
            ((isOpen_biUnion fun x (_ : x ∈ l) => x.port.inside_open).mem_nhds (by exact j)) (fun _ e z => z.1.2 e)
         exact mem_of_superset (v.avoidsCenter y (fun a => n ⟨⟨a, j⟩, p⟩) j) (fun _ h m => h m.1.1))
         inter_subset_right

 obtain ⟨k, w, r, Z, F, p, y, z⟩ := h
 have eq :=
   (SurfaceMap.punctured_homotopyEquiv (v.ballPresentation w).1
       (fun x o => ((v.ballPresentation w).2.tops _ o).self_of_nhds) (by
    intro g j x m
    obtain ⟨_, n, f⟩ := forall₂_exists_left w g j
    exact (mem_disk_iff x).mp ((v.interior_ _ n) ((f.1.mem_closedBall x).mpr m))))
 rw [show ((coordinateSurface S).support ∩ {x|_ ∧ _})=euclideanEquiv ⁻¹' puncturedSheet l S from ?_] at eq
 · obtain ⟨_, _, _, _, d⟩ := p.exists_orderedFamily
   obtain ⟨a, h⟩ := (d.truncation_homotopyEquiv.and z).mono (fun _ s => s.1.and s.2)|>.exists
   obtain ⟨_, e, j⟩ := h.exists
   exact count_of_homotopyEquiv (e.some.symm.trans
       (((F.sets (Set.ext fun x => (y.pull x).mem.symm)).toHomotopyEquiv.trans
         eq.some).trans (euclideanEquiv.toHomeomorph.sets rfl).toHomotopyEquiv))
      j.degree c

 refine Set.ext fun x => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, ?_⟩, (mem_closedDisk_iff x).mpr b⟩,
   fun ⟨⟨a, b⟩, c⟩ => ⟨a, (mem_closedDisk_iff x).mp c, ?_⟩⟩
 · intro q;obtain ⟨t, m, n⟩ := InputBall.mem_interiors.mp q
   obtain ⟨g, h, v⟩ := forall₂_exists_right w t m
   exact c g h ((v.1.mem_interior x).mp n)
 intro g h z
 obtain ⟨t, m, v⟩ := forall₂_exists_left w g h
 exact b (InputBall.mem_interiors.mpr ⟨_, m, (v.1.mem_interior x).mpr z⟩)

end BallEvaluation

open OAI.Topology.AlexanderSpanier

lemma SurfaceMap.eulerCount {N : ConeChart} {l : List ConeChart} {W : FramedSurface} {p : ClosedMap}
    (h : SurfaceMap l N W p) :
    ∃A : Set SpaceTime, Nonempty (↥W.support ≃ₕ ↥A) ∧ EulerBound A 3 (-p.q) := by
 obtain ⟨u, Z, F, j, e, w⟩ := h
 obtain ⟨_, _, _, _, d⟩ := j.exists_orderedFamily
 obtain ⟨a, h⟩ := (d.truncation_homotopyEquiv.and w).mono (fun _ s => s.1.and s.2)|>.exists
 obtain ⟨_, r, z⟩ := h.exists
 exact ⟨_, ⟨(F.sets (Set.ext fun x => (e.pull x).mem.symm)).toHomotopyEquiv.symm.trans r.some⟩,
     z.degree⟩

lemma ReparametrizationMap.quantumDegree_eq_zero {B Y} {p : ClosedMap}
    (h : ReparametrizationMap B Y p) :
    p.q = 0 := by
 obtain ⟨_, a, t⟩ := (identity_surfaceMap Y).eulerCount
 obtain ⟨_, b, u⟩ := h.2.eulerCount
 exact neg_inj.mp <| (count_of_homotopyEquiv (b.some.symm.trans a.some) u t.compact).euler_eq.symm.trans t.euler_eq

end

end OAI.Geometry.Skein.Projection
