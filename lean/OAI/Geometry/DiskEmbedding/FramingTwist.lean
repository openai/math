import OAI.Geometry.DiskEmbedding.TorusMarkings

/-!
A twist supported on one side of a framed meridian extends across the exterior of the
corresponding solid torus.
-/

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication SquareParam

open scoped CircleHomeo

variable {ι : Type} [Finite ι]

namespace TorusFamily
variable (C : TorusFamily ι) (i : ι)

def exterior := solidTorus \ openSolidImage (C.e i)

omit [Finite ι] in
lemma compact_exterior : IsCompact (C.exterior i) := compact_solidTorus.inter_right
    ((C.interior_solidImage i) ▸ isOpen_interior.isClosed_compl)

omit [Finite ι] in
lemma complement_subset_exterior : C.complement ⊆ C.exterior i :=
  sdiff_subset_sdiff_right (subset_iUnion (fun j => openSolidImage (C.e j)) i)

omit [Finite ι] in
lemma other_mapsTo_exterior {j} (n : j ≠ i) : MapsTo (C.e j) solidTorus (C.exterior i) := by
 intro x u;refine ⟨interior_subset (C.mapsTo j u), ?_⟩
 rintro ⟨y, d, r⟩
 exact n (C.index_unique j u ⟨y, interior_subset d, r⟩)

omit [Finite ι] in
lemma mem_exterior_iff {x : TorusChart} (u : x ∈ solidTorus) :
    C.e i x ∈ C.exterior i ↔ x ∈ boundaryTorus := by
 constructor
 · intro h; rw[←diff_interior];exact ⟨u, fun t => h.2 ⟨_, t, rfl⟩⟩
 intro h; exact C.complement_subset_exterior i (C.maps_boundary i h)

end TorusFamily

namespace FramedMeridian
variable {C : TorusFamily ι} {i : ι} (h : FramedMeridian (C.e i))

private def halfCylinder : Set OAI.Topology.Cell.Space3 := closedBall 0 (1/2) ×ˢ closedBall 0 1

private lemma compact_halfCylinder : IsCompact halfCylinder :=
  (isCompact_closedBall ..).prod (isCompact_closedBall ..)

private lemma mem_halfCylinder (x): x∈halfCylinder ↔ ‖x.1‖ ≤1/2 ∧ |x.2|≤1:=by simp [halfCylinder,Real.norm_eq_abs]

private lemma halfCylinder_subset : halfCylinder ⊆ Topology.Cell.unitBox OAI.Topology.Cell.Space3 :=
  fun _ u => mem_closedBall_zero_iff.mpr
  (max_le (le_trans ((mem_halfCylinder _).mp u).1 (by norm_num)) ((mem_halfCylinder _).mp u).2)

private def innerTube := h.tube '' halfCylinder

private def exterior := C.exterior i \ h.tube '' ball 0 1

omit [Finite ι] in
private lemma compact_exterior : IsCompact h.exterior := (C.compact_exterior i).inter_right
 (Topology.InvarianceOfDomain.ManifoldPoint.isOpen_image
     (Topology.InvarianceOfDomain.ManifoldPoint.of_finrank
       (by simp [Topology.Cell.Space3, Topology.Cell.Plane, finrank_prod])) torusChart_manifoldPoint
     h.cont h.inj ball_subset_closedBall isOpen_ball).isClosed_compl

private def collarRadius (s : ℝ) := (s+3)/4

omit [Finite ι] in
private lemma in_collar (t : Topology.Cell.Plane) (y : Topology.Cell.SquareCircle) (u : ‖t‖ ≤ 1) :
    let z : OAI.Topology.Cell.Space3 := (collarRadius t.1•circleVec y, t.2)
    collarRadius t.1 ∈ Icc ((1 : ℝ)/2) 1 ∧ ‖z.1‖ = collarRadius t.1 ∧ z ∈
      Topology.Cell.unitBox Topology.Cell.Space3 ∧
      h.tube z = C.e i (t, y) := by
  intro z
  have d:|t.1|≤1 ∧ |t.2|≤1:=max_le_iff.mp u
  have a : collarRadius t.1 ∈ Icc ((1 : ℝ)/2) 1 := by
    rcases abs_le.mp d.1 with ⟨l, r⟩; unfold collarRadius; constructor<;>linarith
  have m : ‖z.1‖ = collarRadius t.1 := by
    dsimp only [z];rw [norm_smul_of_nonneg (by linarith[a.1]), norm_circleVec, mul_one]
  refine ⟨a, m, mem_closedBall_zero_iff.mpr (max_le (m.trans_le a.2) d.2), ?_⟩
  exact (h.collar_eq a d.2 y).trans (congrArg _ (Prod.ext
    (Prod.ext (by dsimp only [leftCollarPoint,collarRadius];ring) rfl) rfl))

omit [Finite ι] in
private lemma innerTube_meets_left {t : Topology.Cell.Plane} {y : Topology.Cell.SquareCircle}
    (d : ‖t‖ ≤ 1)
    (m : C.e i (t, y) ∈ h.innerTube) : t.1 = -1 := by
 obtain ⟨_, p, q⟩ := m
 obtain ⟨w, v, b, g⟩ := h.in_collar t y d
 obtain rfl := h.inj b (halfCylinder_subset p) (g.trans q.symm)
 have := v.symm.trans_le ((mem_halfCylinder _).mp p).1
 unfold collarRadius at *; linarith [w.1]

omit [Finite ι] in
private lemma innerTube_subset : h.innerTube ⊆ C.exterior i := by
 rintro a ⟨x, u, e⟩
 refine ⟨e ▸ interior_subset (h.mapsTo (halfCylinder_subset u)), ?_⟩
 rintro ⟨⟨t, y⟩, b, rfl⟩

 let d := (mem_solidTorus _).mp (interior_subset b)
 have g := h.innerTube_meets_left d ⟨x, u, e⟩
 have l : (t, y) ∈ boundaryTorus :=
   (mem_boundaryTorus _).mpr (d.antisymm (le_max_of_le_left (by simp [show t.1 = -1 from g])))
 rw [← diff_interior] at l; exact l.2 b

omit [Finite ι] in
private lemma innerTube_union_exterior : h.innerTube ∪ h.exterior = C.exterior i := by
 apply Subset.antisymm (union_subset h.innerTube_subset sdiff_subset)
 intro x d
 by_cases m : x ∈ h.tube '' ball 0 1
 swap; · exact Or.inr ⟨d, m⟩
 obtain ⟨⟨y, s⟩, v, rfl⟩ := m
 have e:‖y‖<1 ∧ |s|<1:=max_lt_iff.mp (mem_ball_zero_iff.mp v)
 refine Or.inl ⟨_, (mem_halfCylinder _).mpr ⟨?_, e.2.le⟩, rfl⟩
 dsimp; by_contra! k
 let a : Topology.Cell.SquareCircle :=
   squareSphereHomeo.symm (Topology.Cell.RadialHomeomorphism.dir (show y ≠ 0 from norm_pos_iff.mp
         ((by norm_num : 0 < (1 : ℝ)/2).trans k)))
 let t := leftCollarPoint ‖y‖ s
 have l : ‖t‖ < 1 := max_lt (abs_lt.mpr (by dsimp only [t, leftCollarPoint];constructor<;>linarith [e.1])) e.2
 have m : C.e i (t, a) = h.tube (y, s) := by
   calc
    _ = h.tube (‖y‖•circleVec a, s) := (h.collar_eq ⟨k.le, e.1.le⟩ e.2.le a).symm
    _ = h.tube (y, s) := (congrArg _ (Prod.ext (Topology.Cell.RadialHomeomorphism.norm_smul_dir (norm_pos_iff.mp ((by norm_num : 0 < (1 : ℝ)/2).trans k))).symm rfl))
 exact l.ne ((mem_boundaryTorus _).mp ((C.mem_exterior_iff i ((mem_solidTorus _).mpr l.le)).mp
       (m.symm ▸ d)))

/-- The family is the identity off the relative interior of the left edge. -/
def SupportedOnLeft (ξ : Topology.Cell.SquareCircle→CircleHomeo) : Prop :=
   ∀u, ((circleVec u).1= -1 ∧ |(circleVec u).2|<1 → False) → ξ u=Homeomorph.refl _

private def atLeft (ξ : Topology.Cell.SquareCircle→CircleHomeo) (s : ℝ) : CircleHomeo :=
  ξ (param (leftTime s))

variable (ξ : Topology.Cell.SquareCircle→CircleHomeo)

private def cylinderTwist (c : Continuous ξ) : Topology.Cell.Space3≃ₜTopology.Cell.Space3 where
    toFun t := (radialExtension (atLeft ξ t.2) t.1, t.2)
    invFun t := ((radialExtension (atLeft ξ t.2)).symm t.1, t.2)
    left_inv z := Prod.ext ((radialExtension _).symm_apply_apply z.1) rfl
    right_inv z := Prod.ext ((radialExtension _).apply_symm_apply z.1) rfl
    continuous_toFun:=by unfold atLeft leftTime;fun_prop
    continuous_invFun:=by simp_rw [radialExtension_symm];unfold atLeft leftTime;fun_prop

variable (c : Continuous ξ)

private lemma mem_halfCylinder_twist {x} :
    cylinderTwist ξ c x ∈ halfCylinder ↔ x ∈ halfCylinder := by
 simp only [mem_halfCylinder]
 exact and_congr (iff_of_eq
     (by rw [show ‖(cylinderTwist ξ c x).1‖ = ‖x.1‖ from norm_radialExtension ..])) Iff.rfl

private lemma twist_mapsTo :
    MapsTo (cylinderTwist ξ c) halfCylinder (Topology.Cell.unitBox Topology.Cell.Space3) :=
      fun _ u =>
 halfCylinder_subset ((mem_halfCylinder_twist ξ c).mpr u)

private lemma twist_image : (cylinderTwist ξ c) '' halfCylinder = halfCylinder := by
 apply (cylinderTwist ξ c).surjective.preimage_injective
 rw[preimage_image_eq _ (cylinderTwist ξ c).injective]
 exact Set.ext fun _ => (mem_halfCylinder_twist ξ c).symm

private def twistGraph : Topology.CompactGraph h.innerTube h.innerTube :=
  Topology.CompactGraph.ofImages compact_halfCylinder h.tube
    (h.tube ∘ cylinderTwist ξ c)
    (h.cont.mono halfCylinder_subset)
    (h.cont.comp (cylinderTwist ξ c).continuous.continuousOn (twist_mapsTo ξ c))
    rfl (by rw[image_comp, twist_image];rfl)
    (fun _ d _ k => (h.inj.eq_iff (halfCylinder_subset d) (halfCylinder_subset k)).trans
     (cylinderTwist ξ c).injective.eq_iff.symm |>.trans
      (h.inj.eq_iff (twist_mapsTo ξ c d) (twist_mapsTo ξ c k)).symm)

variable {ξ}

omit [Finite ι] in
private lemma twistGraph_fixed (ℓ : SupportedOnLeft ξ) {x : TorusChart} (u : x ∈ h.exterior)
    (d : x ∈ h.innerTube) :
   (h.twistGraph ξ c).rel x x := by
 obtain ⟨v, a, rfl⟩ := d
 have w:|v.2| ≤ 1:= ((mem_halfCylinder _).mp a).2
 have b : atLeft ξ v.2 = Homeomorph.refl _ := by
   apply ℓ
   rintro ⟨-, i⟩; rw[(param_left (abs_le.mp w)).2] at i
   exact u.2 ⟨_, mem_ball_zero_iff.mpr
     (max_lt (((mem_halfCylinder _).mp a).1.trans_lt (by norm_num)) i),rfl⟩
 exact ⟨_, a, rfl, congrArg _ (show cylinderTwist ξ c v = v from Prod.ext
     (show radialExtension _ _=_ by rw[b,radialExtension_refl]) rfl)⟩

include h c in
omit [Finite ι] in

theorem twist (ℓ : SupportedOnLeft ξ) :
   ∃ p : Topology.CompactGraph (C.exterior i) (C.exterior i),
     (∀x ∈ boundaryTorus, p.rel x x) ∧ ∀u v : Topology.Cell.SquareCircle,
       p.rel (C.e i (circleVec u, v)) (C.e i (circleVec u, ξ u v)) := by
 let f := h.twistGraph ξ c
 refine ⟨(f.paste (Topology.CompactGraph.refl h.compact_exterior) ?a).cast
     h.innerTube_union_exterior h.innerTube_union_exterior, ?_, ?_⟩
 case a =>
   intro x y z t b e; obtain ⟨m, rfl⟩ := Topology.CompactGraph.refl_rel.mp e
   constructor <;> rintro rfl
   · exact f.right_unique b (h.twistGraph_fixed c ℓ m (f.mem_dom b))
   exact f.left_unique b (h.twistGraph_fixed c ℓ m (f.mem_ran b))
 · intro x t
   have n : x ∈ C.exterior i := C.complement_subset_exterior i (C.boundary_subset_complement t)
   rcases h.innerTube_union_exterior.symm.le n with a|a
   · rw[←diff_interior] at t; obtain ⟨z, u, rfl⟩ := a
     exact (t.2 (h.mapsTo (halfCylinder_subset u))).elim
   exact Or.inr (Topology.CompactGraph.refl_rel.mpr ⟨a, rfl⟩)
 intro u v
 by_cases e : (circleVec u).1 = -1
 · refine Or.inl ?_
   let r := (circleVec u).2
   have a: |r|≤1:= le_trans (le_max_right _ _) (norm_circleVec u).le
   have eq : leftCollarPoint (1/2) r = circleVec u := Prod.ext (e ▸ (by unfold leftCollarPoint;norm_num)) rfl
   have k (y) : h.tube ((1/2 : ℝ)•circleVec y, r) = C.e i (circleVec u, y) :=
       (h.collar_eq (by norm_num) a y).trans (congrArg _ (Prod.ext eq rfl))

   refine ⟨_, (mem_halfCylinder _).mpr ⟨(show ‖(1/2 : ℝ)•circleVec v‖ ≤ _ by simp [norm_smul]), a⟩,
       k v, ?_⟩

   change h.tube (radialExtension (atLeft ξ r) _, r) = _
   rw [radialExtension_ray _ _ _ (by norm_num)]
   rw [atLeft, circleVec_injective ((param_left (abs_le.mp a)).2.trans (show (-1, r) =
           circleVec u from Prod.ext e.symm rfl))]
   exact k _
 rw[ℓ u (fun d => e d.1)]
 refine Or.inr (Topology.CompactGraph.refl_rel.mpr ⟨?_, rfl⟩)
 have n :=
   C.complement_subset_exterior i (C.maps_boundary i ((mem_boundaryTorus (circleVec u, v)).mpr
         (norm_circleVec _)))
 exact (h.innerTube_union_exterior.symm.le n).resolve_left fun j => e
   (h.innerTube_meets_left (norm_circleVec u).le j)

end FramedMeridian

end

end OAI.Geometry.DiskEmbedding

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication SquareParam
open scoped CircleHomeo

/-- Extend a null-homotopic family of circle homeomorphisms from the square boundary to the
plane. -/
theorem extend_nullhomotopic_family {k : Topology.Cell.SquareCircle→unitInterval→CircleHomeo}
   (c : Continuous (uncurry k)) {z : CircleHomeo} (u : ∀x, k x 0 = z) :
   ∃f : Topology.Cell.Plane→CircleHomeo, Continuous f ∧ ∀x : Topology.Cell.SquareCircle,
     f (circleVec x) = k x 1 := by
 classical
 let f (x : Topology.Cell.Plane) := if h : x = 0 then z else
    k (squareSphereHomeo.symm (Topology.Cell.RadialHomeomorphism.dir h)) ⟨clamp ‖x‖, clamp_mem _⟩
 refine ⟨f, continuous_iff_continuousAt.mpr fun x => ?_, ?_⟩
 · rcases eq_or_ne x 0 with rfl|n
   · have e : f 0 = z := dite_eq_left rfl
     rw [ContinuousAt, e]
     intro T m

     let g (p : Topology.Cell.Plane) : unitInterval := ⟨clamp ‖p‖, clamp_mem _⟩
     have w : g 0 = 0 := Subtype.ext (by simp[g])
     change ∀ᶠ x in 𝓝 0, f x ∈ T
     filter_upwards [OAI.Topology.Compactness.eventually_forall_of_prod_nhds
         (isCompact_univ (X := Topology.Cell.SquareCircle)) (q := fun x y => k y (g x) ∈ T)
         (y := 0) fun y _ =>
       show ∀ᶠ p : Topology.Cell.Plane×Topology.Cell.SquareCircle in 𝓝 (0, y), k p.2 (g p.1) ∈
         T from
       (c.comp (continuous_snd.prodMk (by fun_prop))).tendsto (0,y) (show T∈𝓝 (k y (g 0)) by rwa[w,u])] with x h
     unfold f;split_ifs
     · exact mem_of_mem_nhds m
     exact h _ trivial
   let U: Set OAI.Topology.Cell.Plane:={p|p≠0}
   apply ContinuousOn.continuousAt (s := U) _
     ((isOpen_ne_fun continuous_id continuous_const).mem_nhds n)
   rw[continuousOn_iff_continuous_domRestrict]
   have d :
       Continuous fun p : U => Topology.Cell.RadialHomeomorphism.dir (show p.val ≠
           0 from p.prop) := by
     unfold Topology.Cell.RadialHomeomorphism.dir;exact Continuous.subtype_mk
       (by fun_prop (disch := intros t;exact norm_ne_zero_iff.mpr t.prop)) _
   exact (c.comp ((squareSphereHomeo.symm.continuous.comp d).prodMk
      (Continuous.subtype_mk (continuous_clamp.comp continuous_subtype_val.norm) _))).congr fun p =>
      Eq.symm (dite_eq_right p.prop)
 intro x; unfold f; split_ifs with n
 · have := norm_circleVec x; simp [n] at this
 rw[Topology.Cell.RadialHomeomorphism.dir_smul n (squareSphereHomeo x) _ zero_le_one
     (one_smul ℝ _).symm, squareSphereHomeo.symm_apply_apply]
 congr 1
 exact Subtype.ext (by simp [clamp_right le_rfl])

theorem exists_extendible_twist (ψ : Topology.Cell.SquareCircle→CircleHomeo) (b : Continuous ψ) :
    ∃ξ : Topology.Cell.SquareCircle→CircleHomeo, Continuous ξ ∧ FramedMeridian.SupportedOnLeft ξ ∧
      ∃j : Topology.Cell.Plane→CircleHomeo, Continuous j ∧ ∀ x, j (circleVec x) =
        (ψ x).trans (ξ x) := by
 let χ := ψ (param 0)
 let ξ (x) := (ψ (concentrateLeft 0 x)).symm.trans χ
 refine ⟨ξ, by unfold ξ; fun_prop, ?_, ?_⟩
 · intro x n; unfold ξ;rw[Classical.not_not.mp (mt mem_left_edge n)]; exact Homeomorph.symm_trans_self _
 let k (x t) := (ψ (concentrateLeft t x)).trans (ξ x)
 obtain ⟨j, c, e⟩ := extend_nullhomotopic_family (k := k) (by unfold uncurry k ξ; fun_prop)
    (z := χ) (by intro x; ext1;simp[k, ξ])
 exact ⟨j, c, fun x => by rw[e];unfold k;rw[concentrateLeft_one]⟩

variable {ι : Type}[Finite ι]
namespace ChangeOfFraming
/-- The exterior map fixes the outer boundary pointwise and preserves the inner solid torus. -/
structure FixesOuter {C : TorusFamily ι} {i : ι} (p : Topology.CompactGraph (C.exterior i)
      (C.exterior i)) :
    Prop where
  fixes_boundary x : x ∈ boundaryTorus → p.rel x x
  preserves_solid : p.Matches (solidImage (C.e i)) (solidImage (C.e i))

omit [Finite ι] in
theorem matches_inner {C : TorusFamily ι} {i : ι} (p : Topology.CompactGraph (C.exterior i)
      (C.exterior i)) (ξ : Topology.Cell.SquareCircle→CircleHomeo)
   (k : ∀u v : Topology.Cell.SquareCircle, p.rel (C.e i (circleVec u, v))
       (C.e i (circleVec u, ξ u v))) :
   p.Matches (solidImage (C.e i)) (solidImage (C.e i)) := by
 intro a b n
 constructor
 · rintro ⟨x, d, rfl⟩
   let s : Topology.Cell.SquareCircle := squareSphereHomeo.symm ⟨x.1, mem_sphere_zero_iff_norm.mpr
     ((mem_boundaryTorus _).mp ((C.mem_exterior_iff _ d).mp (p.mem_dom n)))⟩
   exact ⟨(circleVec s, ξ s x.2), (mem_solidTorus _).mpr (norm_circleVec _).le,
       p.right_unique (k s x.2) n⟩
 rintro ⟨x, d, rfl⟩
 let s : Topology.Cell.SquareCircle := squareSphereHomeo.symm ⟨x.1, mem_sphere_zero_iff_norm.mpr
     ((mem_boundaryTorus _).mp ((C.mem_exterior_iff _ d).mp (p.mem_ran n)))⟩
 refine ⟨_, (show (circleVec s, (ξ s).symm x.2) ∈ solidTorus from (mem_solidTorus _).mpr
       (norm_circleVec _).le), ?_⟩
 have v := k s ((ξ s).symm x.2)
 rw [(ξ _).apply_symm_apply] at v
 exact p.left_unique v n

open scoped Classical
variable {C : TorusFamily ι} {i : ι}
variable (p : Topology.CompactGraph (C.exterior i) (C.exterior i)) (a : TorusChart ≃ₜ TorusChart)

private def transport (j : ι) : TorusChart→TorusChart :=
  if j = i then C.e i ∘ a else p.ambientFun ∘ C.e j

variable (b : a '' solidTorus = solidTorus) (r : FixesOuter p)

include b r in
omit [Finite ι] in
lemma exists_family : ∃D : TorusFamily ι, D.e = transport p a := by
 have w := mapsTo_iff_image_subset.mpr b.le
 have avoid (j : ι)(n : j ≠ i) :
     Disjoint ((transport p a j) '' solidTorus) (solidImage (transport p a i)) := by
   rw [transport, ite_eq_right n, solidImage, transport, ite_eq_left rfl, image_comp, image_comp, b]
   rw [disjoint_left]
   rintro _ ⟨x, k, rfl⟩ t
   obtain ⟨v, d, rfl⟩ := k
   exact n (C.index_unique j d ((r.preserves_solid (p.rel_ambientFun
           (C.other_mapsTo_exterior _ n d))).mpr t))
 refine ⟨⟨transport p a, ?_, ?_, ?_, ?_⟩, rfl⟩
 · intro j x u
   rw[transport];split_ifs with e
   · exact C.mapsTo i (w u)
   let z := p.rel_ambientFun (C.other_mapsTo_exterior _ e u)
   by_contra n
   have f : p.ambientFun (C.e j x) ∈ boundaryTorus := diff_interior ▸ ⟨(p.mem_ran z).1, n⟩
   apply n; rw[comp_apply, ←p.left_unique z (r.fixes_boundary _ f)]
   exact C.mapsTo j u

 · intro j;rw[transport];split_ifs with e
   · exact (C.inj i).comp a.injective.injOn w
   exact p.injOn.comp (C.inj _) (C.other_mapsTo_exterior _ e)
 · intro j;rw[transport];split_ifs with e
   · exact (C.cont i).comp a.continuous.continuousOn w
   exact p.continuousOn.comp (C.cont _) (C.other_mapsTo_exterior _ e)
 intro j k n
 rcases eq_or_ne j i with rfl|l
 · exact (avoid k (Ne.symm n)).symm
 rcases eq_or_ne k i with rfl|m
 · exact avoid j n
 rw[onFun, transport, ite_eq_right l, transport, ite_eq_right m]
 rw [disjoint_left]
 rintro _ ⟨x, u, rfl⟩ ⟨y, v, e⟩
 exact n (C.index_point_unique j u v (p.injOn (C.other_mapsTo_exterior _ l u)
       (C.other_mapsTo_exterior _ m v) e.symm)).1

variable {D : TorusFamily ι}

include b in
omit [Finite ι] in
private lemma matches_complement {p : Topology.CompactGraph (C.exterior i) (C.exterior i)}
    (w : D.e = transport p a) :
   D.complement ⊆ C.exterior i ∧ p.Matches C.complement D.complement := by
 have row : openSolidImage (D.e i) = openSolidImage (C.e i) := by
    rw[w, transport, ite_eq_left rfl, openSolidImage, image_comp, a.image_interior, b]
    rfl
 have rest (j)(k : j ≠ i) : p.Matches (openSolidImage (C.e j)) (openSolidImage (D.e j)) := by
   rw[w, transport, ite_eq_right k, openSolidImage, openSolidImage, image_comp]
   exact p.matches_image (by rintro _ ⟨x, u, rfl⟩; exact C.other_mapsTo_exterior i k (interior_subset u))
 refine ⟨sdiff_subset_sdiff_right (row ▸ subset_iUnion (fun j => openSolidImage (D.e j)) i), ?_⟩
 intro x y u
 constructor
 · intro c;refine ⟨(p.mem_ran u).1, fun v => ?_⟩
   obtain ⟨j, l⟩ := mem_iUnion.mp v
   rcases eq_or_ne j i with rfl|m
   · exact (p.mem_ran u).2 (row ▸ l)
   exact c.2 (mem_iUnion.mpr ⟨_, (rest j m u).mpr l⟩)
 intro d
 refine ⟨(p.mem_dom u).1, fun v => ?_⟩
 obtain ⟨j, l⟩ := mem_iUnion.mp v
 rcases eq_or_ne j i with rfl|m
 · exact (p.mem_dom u).2 l
 exact d.2 (mem_iUnion.mpr ⟨_, (rest j m u).mp l⟩)

end ChangeOfFraming

variable {X : Type}[TopologicalSpace X] {C : TorusFamily ι} {m : TorusCoordinates ι}
  {L L' : MarkedBoundary ι X}

omit [Finite ι] in
theorem RealizesCoordinates.twist
 (d : RealizesCoordinates L C m)
 (i : ι)
 (h : FramedMeridian (C.e i))
 (v : Topology.Cell.SquareCircle→CircleHomeo)(c : Continuous v)
 (lip : L'.carrier = L.carrier) (root : L'.outer = L.outer)
 (next : ∀j, j ≠ i→L'.inner j = L.inner j)
 (one : ∀x y, L'.inner i x y = L.inner i x (v x y)) :
 ∃C' m', RealizesCoordinates L' C' m' ∧ m'.outerMeridian = m.outerMeridian ∧ m'.outerLongitude =
   m.outerLongitude := by
 classical
 let ψ (u) := (v ((m.innerMeridian i).symm u)).trans (m.innerLongitude i)
 obtain ⟨ξ, a, g, j, r, b⟩ := exists_extendible_twist ψ (by unfold ψ;fun_prop)
 let t : FiberHomeo := ⟨Homeomorph.refl _, j, r⟩
 have w : t.toHomeo '' solidTorus = solidTorus := t.image_layer (fun _ => Iff.rfl)
 obtain ⟨p, y, o⟩ := h.twist a g
 obtain ⟨D, e⟩ :=
   ChangeOfFraming.exists_family p t.toHomeo w ⟨y, ChangeOfFraming.matches_inner p ξ o⟩
 obtain ⟨k, z⟩ := ChangeOfFraming.matches_complement t.toHomeo w e
 let f := p.restrict (C.complement_subset_exterior i) k z C.compact_complement.isClosed
 obtain ⟨b0, u, l⟩ := d.exists_graph
 refine ⟨D, {m with innerLongitude := fun n => if n = i then Homeomorph.refl _ else m.innerLongitude n},
    ⟨(f.symm.trans b0).cast rfl lip.symm, ?_, ?_⟩, rfl, rfl⟩

 · intro s t
   have h1 := u s t
   rw [← root] at h1
   exact ⟨_, ⟨y _ ((mem_boundaryTorus _).mpr (norm_circleVec _)), b0.mem_dom h1⟩, h1⟩
 intro n x Y
 rcases eq_or_ne n i with g|g
 · subst n
   have h1 := l i x (v x Y)
   rw [←one] at h1
   refine ⟨_, ⟨?_, b0.mem_dom h1⟩, h1⟩
   dsimp
   rw[ite_eq_left rfl, e, ChangeOfFraming.transport, ite_eq_left rfl]
   change p.rel _ (C.e i (circleVec ((m.innerMeridian i) x), j _ Y))
   rw[b];unfold ψ;rw[(m.innerMeridian i).symm_apply_apply]
   exact o _ _
 have h1 := l n x Y
 rw [← next n g] at h1
 refine ⟨_, ⟨?_, b0.mem_dom h1⟩, h1⟩
 dsimp
 rw [ite_eq_right g, e, ChangeOfFraming.transport, ite_eq_right g]
 exact p.rel_ambientFun (C.complement_subset_exterior i (b0.mem_dom h1))

end

end OAI.Geometry.DiskEmbedding
