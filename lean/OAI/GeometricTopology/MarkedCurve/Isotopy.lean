module

public import OAI.GeometricTopology.TorusReplacement.BoundaryTwist

namespace OAI

@[expose] public section

/-! Relative changes of the marking along one embedded curve. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology
open TorusSubdivision SquareCircle
open scoped CircleHomeomorphism

/-- Extend a nullhomotoped CircleHomeomorphism to the plane. -/
theorem extend_nullhomotopic_family {k : SquareBoundary → unitInterval → CircleHomeomorphism}
   (c : Continuous (uncurry k)) {z : CircleHomeomorphism} (u :∀ x, k x 0 = z) :
   ∃ f : Plane → CircleHomeomorphism, Continuous f ∧ ∀ x : SquareBoundary, f (circlePoint x) = k x 1 := by
 classical
 let f (x : Plane) := if h : x = 0 then z else
    k (boundaryEquivSphere.symm (RadialCoordinates.direction h)) ⟨clamp ‖x‖, clamp_mem _⟩
 refine ⟨f, continuous_iff_continuousAt.mpr fun x =>?_,?_⟩
 · rcases eq_or_ne x 0 with rfl|n
   · have e : f 0 = z := dite_eq_left rfl
     rw [ContinuousAt, e]
     intro T m

     let g (p : Plane) : unitInterval := ⟨clamp ‖p‖, clamp_mem _⟩
     have w : g 0 = 0 := Subtype.ext (by simp[g])
     change ∀ᶠ x in 𝓝 0, f x∈T
     filter_upwards [(isCompact_univ (X := SquareBoundary)).eventually_uniform_on_compact (q := fun x y => k y (g x) ∈ T) (y := 0) fun y _ =>
       show ∀ᶠ p:Plane×SquareBoundary in 𝓝 (0,y), k p.2 (g p.1)∈T from
       (c.comp (continuous_snd.prodMk (by fun_prop))).tendsto (0, y) (show T ∈ 𝓝 (k y (g 0)) by rwa[w, u])] with x h
     unfold f; split_ifs
     · exact mem_of_mem_nhds m
     exact h _ trivial
   let U : Set Plane := {p|p ≠ 0}
   apply ContinuousOn.continuousAt (s := U) _ ((isOpen_ne_fun continuous_id continuous_const).mem_nhds n)
   rw[continuousOn_iff_continuous_domRestrict]
   have d : Continuous fun p : U => RadialCoordinates.direction (show p.val ≠ 0 from p.prop) := by
     unfold RadialCoordinates.direction; exact Continuous.subtype_mk
       (by fun_prop (disch := intros t; exact norm_ne_zero_iff.mpr t.prop)) _
   exact (c.comp ((boundaryEquivSphere.symm.continuous.comp d).prodMk
      (Continuous.subtype_mk (c_clamp.comp continuous_subtype_val.norm) _))).congr fun p =>
      Eq.symm (dite_eq_right p.prop)
 intro x; unfold f; split_ifs with n
 · have := norm_ring x; simp [n] at this
 rw[RadialCoordinates.direction_smul n (boundaryEquivSphere x) _ zero_le_one (one_smul ℝ _).symm, boundaryEquivSphere.symm_apply_apply]
 congr 1
 exact Subtype.ext (by simp [clamp_right le_rfl])

/-- Choose rotation of exterior and plug extension together to handle an arbitrary varying mark. -/
theorem exists_extendible_twist (ψ : SquareBoundary → CircleHomeomorphism) (b : Continuous ψ) :
    ∃ ξ : SquareBoundary → CircleHomeomorphism, Continuous ξ ∧ CoreParametrization.SupportedOnLeftEdge ξ ∧
      ∃ j : Plane → CircleHomeomorphism, Continuous j ∧ ∀ x, j (circlePoint x) = (ψ x).trans (ξ x) := by
 let χ := ψ (squarePath 0)
 let ξ (x) := (ψ (reparametrize 0 x)).symm.trans χ
 refine ⟨ξ, by unfold ξ; fun_prop, ?_,?_⟩
 · intro x n; unfold ξ; rw[Classical.not_not.mp (mt reparametrize_left n)]; exact Homeomorph.symm_trans_self _
 let k (x t) := (ψ (reparametrize t x)).trans (ξ x)
 obtain ⟨j, c, e⟩ := extend_nullhomotopic_family (k := k) (by unfold uncurry k ξ; fun_prop)
    (z := χ) (by intro x; ext1; simp[k, ξ])
 exact ⟨j, c, fun x => by rw[e]; unfold k; rw[reparametrize_one]⟩

variable {ι : Type}[Finite ι]
namespace MarkedCurve
/-- Exterior invariants. -/
structure PreservesTorus {C : TorusReplacement ι} {i : ι}
    (p : CompactGraph (C.singleComplement i) (C.singleComplement i)) : Prop where
  foot x : x ∈ boundaryTorus → p.rel x x
  matches_solidImage_self : p.Matches (solidImage (C.e i)) (solidImage (C.e i))

-- Matches torso automatic
omit [Finite ι] in
theorem matches_solidImage {C : TorusReplacement ι} {i : ι}
    (p : CompactGraph (C.singleComplement i) (C.singleComplement i))
    (ξ : SquareBoundary → CircleHomeomorphism)
   (k :∀ u v : SquareBoundary, p.rel (C.e i (circlePoint u, v)) (C.e i (circlePoint u, ξ u v))) :
   p.Matches (solidImage (C.e i)) (solidImage (C.e i)) := by
 intro a b n
 constructor
 · rintro ⟨x, d, rfl⟩
   let s : SquareBoundary := boundaryEquivSphere.symm ⟨x.1, mem_sphere_zero_iff_norm.mpr
     ((mem_boundaryTorus _).mp ((C.mem_singleComplement_iff _ d).mp (p.mem_source n)))⟩
   exact ⟨(circlePoint s, ξ s x.2), (mem_solid _).mpr (norm_ring _).le, p.unique_right (k s x.2) n⟩
 rintro ⟨x, d, rfl⟩
 let s : SquareBoundary := boundaryEquivSphere.symm ⟨x.1, mem_sphere_zero_iff_norm.mpr
     ((mem_boundaryTorus _).mp ((C.mem_singleComplement_iff _ d).mp (p.mem_target n)))⟩
 refine ⟨_, (show (circlePoint s, (ξ s).symm x.2) ∈ solid from (mem_solid _).mpr (norm_ring _).le),?_⟩
 have v := k s ((ξ s).symm x.2)
 rw [(ξ _).apply_symm_apply] at v
 exact p.unique_left v n

open scoped Classical
variable {C : TorusReplacement ι} {i : ι}
variable (p:CompactGraph (C.singleComplement i) (C.singleComplement i))(a: OpenSolidTorus ≃ₜ OpenSolidTorus)
def push (j : ι) : OpenSolidTorus → OpenSolidTorus :=
  if j = i then C.e i ∘ a else p.extension ∘ C.e j
variable (b : a '' solid = solid) (r : PreservesTorus p)

include b r in
omit [Finite ι] in
lemma exists_pushed_replacement : ∃ D : TorusReplacement ι, D.e = push p a := by
 have w := mapsTo_iff_image_subset.mpr b.le
 have avoid (j : ι) (n : j ≠ i) : Disjoint ((push p a j) '' solid) (solidImage (push p a i)) := by
   rw [push, ite_eq_right n, solidImage, push, ite_eq_left rfl, image_comp, image_comp, b]
   rw [disjoint_left]
   rintro _ ⟨x, k, rfl⟩ t
   obtain ⟨v, d, rfl⟩ := k
   exact n (C.index_eq_of_common_point j d ((r.matches_solidImage_self (p.graph_extension (C.mapsTo_singleComplement _ n d))).mpr t))
 refine ⟨⟨push p a, ?_,?_,?_,?_⟩, rfl⟩
 · intro j x u
   rw[push]; split_ifs with e
   · exact C.mapsTo_interior i (w u)
   let z := p.graph_extension (C.mapsTo_singleComplement _ e u)
   by_contra n
   have f : p.extension (C.e j x) ∈ boundaryTorus := boundaryTorus_ring ▸ ⟨(p.mem_target z).1, n⟩
   apply n; rw[comp_apply,←p.unique_left z (r.foot _ f)]
   exact C.mapsTo_interior j u

 · intro j; rw[push]; split_ifs with e
   · exact (C.inj i).comp a.injective.injOn w
   exact p.run_inj.comp (C.inj _) (C.mapsTo_singleComplement _ e)
 · intro j; rw[push]; split_ifs with e
   · exact (C.cont i).comp a.continuous.continuousOn w
   exact p.run_cont.comp (C.cont _) (C.mapsTo_singleComplement _ e)
 intro j k n
 rcases eq_or_ne j i with rfl|l
 · exact (avoid k (Ne.symm n)).symm
 rcases eq_or_ne k i with rfl|m
 · exact avoid j n
 rw[onFun,push,ite_eq_right l,push,ite_eq_right m] -- beta
 rw [disjoint_left]
 rintro _ ⟨x, u, rfl⟩ ⟨y, v, e⟩
 exact n (C.jointly_injective j u v (p.run_inj (C.mapsTo_singleComplement _ l u) (C.mapsTo_singleComplement _ m v) e.symm)).1

variable {D : TorusReplacement ι}

include b in
omit [Finite ι] in
lemma matches_drilledTorus {p : CompactGraph (C.singleComplement i) (C.singleComplement i)}
    (w : D.e = push p a) :
   D.drilledTorus ⊆ C.singleComplement i ∧ p.Matches C.drilledTorus D.drilledTorus := by
 have row : interiorImage (D.e i) = interiorImage (C.e i) := by
    rw[w, push, ite_eq_left rfl, interiorImage, image_comp, a.image_interior, b]
    rfl
 have rest (j) (k : j ≠ i) : p.Matches (interiorImage (C.e j)) (interiorImage (D.e j)) := by
   rw[w, push, ite_eq_right k, interiorImage, interiorImage, image_comp]
   exact p.run_matches (by rintro _ ⟨x, u, rfl⟩; exact C.mapsTo_singleComplement i k (interior_subset u))
 refine ⟨sdiff_subset_sdiff_right (row ▸ subset_iUnion (fun j => interiorImage (D.e j)) i),?_⟩
 intro x y u
 constructor
 · intro c; refine ⟨(p.mem_target u).1, fun v =>?_⟩
   obtain ⟨j, l⟩ := mem_iUnion.mp v
   rcases eq_or_ne j i with rfl|m
   · exact (p.mem_target u).2 (row ▸ l)
   exact c.2 (mem_iUnion.mpr ⟨_, (rest j m u).mpr l⟩)
 intro d
 refine ⟨(p.mem_source u).1, fun v =>?_⟩
 obtain ⟨j, l⟩ := mem_iUnion.mp v
 rcases eq_or_ne j i with rfl|m
 · exact (p.mem_source u).2 l
 exact d.2 (mem_iUnion.mpr ⟨_, (rest j m u).mp l⟩)

end MarkedCurve

variable {X : Type}[TopologicalSpace X] {C : TorusReplacement ι} {m : BoundaryMarkings ι} {L L': AttachingMaps ι X}

omit [Finite ι] in
theorem MarkedReplacement.change_boundary_marking
 (d : MarkedReplacement L C m)
 (i : ι)
 (h : CoreParametrization (C.e i))
 (v : SquareBoundary → CircleHomeomorphism) (c : Continuous v)
 (lip:L'.boundarySet=L.boundarySet) (root:L'.outerMap=L.outerMap)
 (next:∀j, j≠i→L'.innerMaps j=L.innerMaps j)
 (one:∀x y,L'.innerMaps i x y=L.innerMaps i x (v x y)) :
 ∃ C' m', MarkedReplacement L' C' m' ∧ m'.outerMeridian = m.outerMeridian ∧ m'.outerLongitude = m.outerLongitude := by
 classical
 let ψ (u) := (v ((m.innerMeridian i).symm u)).trans (m.innerLongitude i)
 obtain ⟨ξ, a, g, j, r, b⟩ := exists_extendible_twist ψ (by unfold ψ; fun_prop)
 let t : FiberedHomeomorphism := ⟨Homeomorph.refl _, j, r⟩
 have w : t.totalHomeomorph '' solid = solid := t.image_prod (fun _ => Iff.rfl)
 obtain ⟨p, y, o⟩ := h.exists_boundary_twist a g
 obtain ⟨D, e⟩ := MarkedCurve.exists_pushed_replacement p t.totalHomeomorph w ⟨y, MarkedCurve.matches_solidImage p ξ o⟩
 obtain ⟨k, z⟩ := MarkedCurve.matches_drilledTorus t.totalHomeomorph w e
 let f := p.restrict (C.drilledTorus_outer i) k z C.drilledTorus_compact.isClosed
 obtain ⟨b0, u, l⟩ := d.exists_marked_correspondence
 refine ⟨D, {m with innerLongitude := fun n => if n = i then Homeomorph.refl _ else m.innerLongitude n},
    ⟨(f.symm.trans b0).cast rfl lip.symm,?_,?_⟩, rfl, rfl⟩

 · intro s t
   have h1 := u s t
   rw [← root] at h1
   exact ⟨_, ⟨y _ ((mem_boundaryTorus _).mpr (norm_ring _)), b0.mem_source h1⟩, h1⟩
 intro n x Y
 rcases eq_or_ne n i with g|g
 · subst n
   have h1 := l i x (v x Y)
   rw [←one] at h1
   refine ⟨_, ⟨?_, b0.mem_source h1⟩, h1⟩
   dsimp
   rw[ite_eq_left rfl, e, MarkedCurve.push, ite_eq_left rfl]
   change p.rel _ (C.e i (circlePoint ((m.innerMeridian i) x), j _ Y))
   rw[b]; unfold ψ; rw[(m.innerMeridian i).symm_apply_apply]
   exact o _ _
 have h1 := l n x Y
 rw [← next n g] at h1
 refine ⟨_, ⟨?_, b0.mem_source h1⟩, h1⟩
 dsimp
 rw [ite_eq_right g, e, MarkedCurve.push, ite_eq_right g]
 exact p.graph_extension (C.drilledTorus_outer i (b0.mem_source h1))

end GeometricTopology

end

end

end OAI
