module

public import OAI.DifferentialTopology.Handles.Inversion

/-! The closed oriented surface obtained by gluing punctured tori to a punctured sphere. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace HandleSites

structure GluedSurface (C : HandleSites) where
 carrier : Type
 [topology : TopologicalSpace carrier]
 [smoothRetract : SmoothRetract carrier]
 [compact : CompactSpace carrier]
 orientation : Orientation carrier ℂ
 sphereInclusion : modelSphere → carrier
 torusInclusion : ScaledDisk → twoTorus → carrier
 sphereChart : DiffeoOn sphereInclusion C.sphereChartSource
 torusCharts : ∀ p ∈ C.sites, DiffeoOn (torusInclusion p) torusChartSource
 disjointTori : C.sites.PairwiseDisjoint (fun p => torusInclusion p '' torusChartSource)
 gluing : ∀ ⦃p v topology⦄, p ∈ C.sites → v ∈ C.sphereChartSource → topology ∈ torusChartSource →
          (sphereInclusion v = torusInclusion p topology ↔ SeamRelation p v topology)
 covers : ∀ z, z ∈ sphereInclusion '' C.sphereChartSource ∨ ∃ p ∈ C.sites, z ∈ torusInclusion p '' torusChartSource

variable (C : HandleSites)
lemma exists_gluedSurface_empty : Nonempty (GluedSurface empty) := by
 have e : empty.sphereChartSource = univ := by simp[sphereChartSource, remainingSphere, remainingPlane]
 exact ⟨{ carrier := modelSphere
          orientation := modelOrientation
          sphereInclusion := id
          torusInclusion := fun _ _ => splitSphere.pole
          sphereChart := ⟨fun _ _ => LocalDiffeoAt.id _, injOn_id _⟩
          torusCharts := by simp
          disjointTori := by simp
          gluing := by simp
          covers := fun z =>.inl ⟨z, e.symm ▸ mem_univ z, rfl⟩ }⟩

section indexed

abbrev seamGluing (v : modelSphere) (t : C.sites × twoTorus) := SeamRelation t.1.val v t.2
lemma gluing_conditions : OrientedGluing.Overlap C.sphereChartSource
    (univ ×ˢ torusChartSource) C.seamGluing where
 uniqueRight := by
   rintro _ ⟨p, x⟩ ⟨q, y⟩ _ _ _ ⟨a, i, e, d⟩ ⟨b, j, f, l⟩
   have n := splitSphere.stereographic_inj (e.trans f.symm)
   have g := Subtype.ext (C.doubleDisk_eq p.prop q.prop (ScaledDisk.parametrize_mem_doubleDisk _ i.2) (n.symm ▸ ScaledDisk.parametrize_mem_doubleDisk _ j.2))
   subst q
   obtain rfl := ScaledDisk.injective_parametrize _ n
   exact Prod.ext rfl (d.symm.trans l)
 uniqueLeft := by
   rintro _ _ _ _ _ _ ⟨x, i, e, d⟩ ⟨y, j, f, g⟩
   have n := diffeoOn_diskInTorus.injOn (closedDisk_mem.mpr (inversion_mem_closedSeamAnnulus i).2) (closedDisk_mem.mpr (inversion_mem_closedSeamAnnulus j).2)
         (d.trans g.symm)
   have w := congrArg sphereInversion n
   rw[inversion_inversion, inversion_inversion] at w
   exact e.symm.trans (w.symm ▸ f)

lemma sphere_source_covered (v : modelSphere) (h : v ∈ C.sphereChartSource) :
  v ∈ C.puncturedSphere ∨ ∃ y ∈ (univ ×ˢ puncturedTorus), C.seamGluing v y := by
 rcases C.mem_puncturedSphere_or_seam v h with m|⟨p, i, x, g, d, rfl⟩
 · exact .inl m
 have w : x ∈ closedSeamAnnulus := ⟨g.le, d.le.trans one_le_two⟩
 have d' : 1 ≤‖sphereInversion x‖ := by
   rw[norm_inversion]
   exact (one_le_inv₀ (norm_pos_iff.mpr (closedSeamAnnulus_ne w))).mpr d.le
 exact .inr ⟨(⟨p, i⟩, _), ⟨trivial, (puncturedTorus_diskInTorus (inversion_mem_closedSeamAnnulus w).2).mpr d'⟩,
      x, w, rfl, rfl⟩

lemma torus_source_covered (y : C.sites × twoTorus) (m : y ∈ univ ×ˢ torusChartSource) :
  y ∈ univ ×ˢ puncturedTorus ∨ ∃ x ∈ C.puncturedSphere, C.seamGluing x y := by
 rcases puncturedTorus_compactOpenNhds y.2 m.2 with h|⟨z, t, v, g⟩
 · exact .inl ⟨trivial, h⟩
 have w : z ∈ closedSeamAnnulus := ⟨t.le, v.le.trans one_le_two⟩
 refine .inr ⟨_, C.puncturedSphere_stereographic.mpr ((C.mem_puncturedPlane_iff_of_disk y.1.prop (inversion_mem_closedSeamAnnulus w).2).mpr ?_),
    _, inversion_mem_closedSeamAnnulus w, rfl, (congrArg diskInTorus (inversion_inversion z)).trans g.symm⟩
 rw[norm_inversion]
 exact (one_le_inv₀ (norm_pos_iff.mpr (closedSeamAnnulus_ne w))).mpr v.le

variable [TopologicalSpace C.sites][DiscreteTopology C.sites][SmoothRetract C.sites]

lemma exists_oriented_gluing_rule : ∃ b : Orientation
    (C.sites×twoTorus) ℂ, OrientedGluing.LocalRule modelOrientation b
    C.sphereChartSource (univ ×ˢ torusChartSource) C.seamGluing := by
 let a :∀ u : C.sites×twoTorus, LocalDiffeoAt Prod.snd u := fun _ => (inverseGerms_prod_discrete _ _).flip.localDiffeoAt
 let b := torusOrientation.pull Prod.snd a
 refine ⟨b,?_,?_⟩
 · rintro v ⟨p, h⟩ i w u
   obtain ⟨f, g, m, t, r⟩ := (C.oriented_gluing_rule p.prop).transition i w.2 u
   refine ⟨(fun z => (p, z)) ∘ f, g.join (inverseGerms_prod_discrete p _).localDiffeoAt,?_, Prod.ext rfl t, r⟩
   have e := (inverseGerms_prod_discrete p (f v)).orientationSign_eq_inv (b := torusOrientation) (c := b)
   rw [orientationSign_join _ torusOrientation _ g (inverseGerms_prod_discrete p _).localDiffeoAt, e, m, one_mul]
   exact orientationSign_pull torusOrientation _ a _
 rintro v ⟨p, h⟩ i w u
 have d:∀ᶠz in 𝓝 (v,h),¬SeamRelation p.val z.1 z.2:=(C.oriented_gluing_rule p.prop).separated i w.2 u
 have n : Tendsto (fun z : modelSphere × C.sites × twoTorus => (z.1, z.2.2)) (𝓝 (v, p, h)) (𝓝 (v, h)) := by
   exact continuousAt_fst.prodMk (continuous_snd.continuousAt.comp continuousAt_snd)
 have r : Tendsto (fun z : modelSphere × C.sites × twoTorus => z.2.1) (𝓝 (v, p, h)) (𝓝 p) :=
   continuousAt_fst.comp continuousAt_snd
 filter_upwards [n.eventually d,r.eventually (show ∀ᶠq in 𝓝 p,q=p by simp)]
 rintro ⟨_, _, _⟩ a e
 cases e
 exact a

lemma exists_gluedSurface_nonempty [Nonempty C.sites] : Nonempty (GluedSurface C) := by
 have := splitSphere.pole_ne
 classical
 obtain ⟨_, f⟩ := exists_oriented_gluing_rule C
 obtain ⟨H, h, k, g, b, s, t, w, a, d⟩ := OrientedGluing.exists_oriented_gluing
       ⟨_, C.remainingSphere_pole _⟩ C.open_sphereChartSource (isOpen_univ.prod open_torusChartSource) C.puncturedSphere_subset_chart (prod_mono
        (Subset.refl (univ : Set C.sites)) puncturedTorus_subset_chart) C.isCompact_puncturedSphere
        (isCompact_univ.prod isCompact_puncturedTorus) f C.gluing_conditions C.sphere_source_covered C.torus_source_covered
 let q (p : ScaledDisk) (x : twoTorus) := if m : p ∈ C.sites then t (⟨p, m⟩, x) else s splitSphere.pole
 refine ⟨{
     carrier := H
     topology := h
     smoothRetract := g
     compact := k
     orientation := b
     sphereInclusion := s
     torusInclusion := q
     sphereChart := a
     torusCharts :=?_
     disjointTori :=?_
     gluing :=?_
     covers :=?_}⟩
 · intro p i
   simp only [q, dite_eq_left i]
   exact ⟨fun x j => (inverseGerms_prod_discrete (⟨p, i⟩ : C.sites) x).localDiffeoAt.join (d.localDiffeoAt _ ⟨trivial, j⟩),
          fun x j y k e => congrArg Prod.snd <| d.injOn (x₁ := (⟨p, i⟩, x)) (x₂ := (⟨p, i⟩, y)) ⟨trivial, j⟩ ⟨trivial, k⟩ e⟩

 · intro p i r j n
   rw [Function.onFun, disjoint_left]
   rintro _ ⟨x, u, rfl⟩ ⟨y, v, e⟩
   unfold q at e

   rw [dite_eq_left i, dite_eq_left j] at e
   exact n (congrArg (fun z : C.sites×twoTorus => z.1.val) <| d.injOn ⟨trivial, u⟩ ⟨trivial, v⟩ e.symm)
 · intro p x y i u v
   simp only [q, dite_eq_left i]
   exact w.overlaps (y := (⟨p, i⟩, y)) u ⟨trivial, v⟩
 intro z
 rcases w.cover (mem_univ z) with r|⟨⟨p, y⟩, j, rfl⟩
 · exact .inl r
 exact .inr ⟨_, p.prop, _, j.2, dite_eq_left p.prop⟩
end indexed

instance : Nonempty (GluedSurface C) := by
 by_cases h : C.sites.Nonempty
 · have := h.to_subtype
   let : TopologicalSpace C.sites :=⊥
   have : DiscreteTopology C.sites := ⟨rfl⟩
   let := discreteRetract C.sites
   exact C.exists_gluedSurface_nonempty
 rw[show C = empty from HandleSites.ext (not_nonempty_iff_eq_empty.mp h)]
 exact exists_gluedSurface_empty

def realization := Classical.choice (inferInstance : Nonempty (GluedSurface C))

def ambientSurface : Type := C.realization.carrier

instance : TopologicalSpace C.ambientSurface := C.realization.topology
instance : SmoothRetract C.ambientSurface := C.realization.smoothRetract
instance : CompactSpace C.ambientSurface := C.realization.compact
instance : Nonempty C.ambientSurface := ⟨C.realization.sphereInclusion splitSphere.pole⟩

def orientation : Orientation C.ambientSurface ℂ := C.realization.orientation

lemma surface_dimension : HasDimension C.ambientSurface 2 :=
   Complex.finrank_real_complex ▸ C.orientation.height

def sphereInclusion : modelSphere → C.ambientSurface := C.realization.sphereInclusion
def torusInclusion : ScaledDisk → twoTorus → C.ambientSurface := C.realization.torusInclusion

lemma diffeoOn_sphereInclusion : DiffeoOn C.sphereInclusion C.sphereChartSource :=
    C.realization.sphereChart
lemma diffeoOn_torusInclusion {p : ScaledDisk} (m : p ∈ C.sites) : DiffeoOn
    (C.torusInclusion p) torusChartSource := C.realization.torusCharts p m

lemma pairwiseDisjoint_torus_images : C.sites.PairwiseDisjoint
    (fun p => C.torusInclusion p '' torusChartSource) := C.realization.disjointTori

lemma sphere_eq_torus_iff {p v t} (m : p ∈ C.sites) (u : v ∈ C.sphereChartSource)
    (j : t ∈ torusChartSource) :
     C.sphereInclusion v = C.torusInclusion p t ↔ SeamRelation p v t := C.realization.gluing m u j

lemma charts_cover (z : C.ambientSurface) :
    z ∈ C.sphereInclusion '' C.sphereChartSource ∨ ∃ p ∈ C.sites, z ∈ C.torusInclusion p '' torusChartSource := C.realization.covers z

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
