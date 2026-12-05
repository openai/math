module

public import OAI.DifferentialTopology.Handles.ParallelCopies

/-! Height translations produce disjoint copies of compact meridian supports. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace CollaredTower
variable {V D R W T U : Set complexTwoSpace} {q : HeightTranslation} {P : circleMap}
variable {t : CollaredTower V} {d : t.TerminalFamily}

/-- A collar with an attaching region admitting disjoint translates. -/
structure CompactSupport (t : CollaredTower V) (d : t.TerminalFamily)
  (T D : Set complexTwoSpace) (P : circleMap) (q : HeightTranslation) : Prop where
  compact : IsCompact T
  dimensionBound : CountablyParametrized 2 T
  inessentialNeighborhood : HasInessentialNeighborhood V T
  subsetCollar : T ⊆ t.collar.support
  boundaryHomotopy : t.BoundaryHomotopy T P
  translatesNear : q.TranslatesNear T T
  adapted : q.AdaptedCircle t.collar.boundary
  closedObstacle : IsClosed D
  disjoint : Disjoint D (t.cappedSupport d)
  covers : t.collar.support ⊆ T ∪ D

def DisjointCopies (t : CollaredTower V) (W R T D : Set complexTwoSpace) (P : circleMap)
    (q : HeightTranslation) : Prop :=
 ∀ {J : Type}[Finite J], ∀ {A : Set ℝ}, A ∈ 𝓝 0 →
   ∃ (β : J×Bool → ℝ) (x : J → complexTwoSpace) (L : J → Set complexTwoSpace),
    t.DisjointSupports W T P (fun i => q.shift (β i)) x L ∧
    Injective β ∧ (∀ i, β i ∈ A ∧ β i ≠ 0 ∧ Disjoint (q.shift (β i) '' T) t.collar.support) ∧
    (∀ j, x j ∈ R ∧ L j ⊆ D ∧ Disjoint (L j) t.collar.support)

lemma CompactSupport.exists_open_inessential_neighborhood
   (p : t.CompactSupport d T D P q)
   (s : t.AdmissibleCaps d)
   (e : IsOpen (V\W))
   (z : Disjoint W (t.singletonFamily.cappedSupport d)) :
   ∃ N ⊆ V\W, IsOpen N ∧ t.cappedSupport d ∪ T ⊆ N ∧ InessentialIn V N := by
 have h : t.collar.boundary.support ⊆ T := t.collar.boundary.image_eq_range_circle.symm ▸ range_subset_iff.mpr (fun i => p.boundaryHomotopy.swap.maps (mem_univ i))
 have b : t.cappedSupport d ∩ T = t.collar.boundary.support :=
   Subset.antisymm ((inter_subset_inter Subset.rfl p.subsetCollar).trans s.inter_collar_eq.le)
     (subset_inter (inlet_subset_sheetUnion.trans (t.tower.attachingCircles_in.trans support_subset_cappedSupport)) h)
 have y : t.cappedSupport d ∪ T ⊆ t.singletonFamily.cappedSupport d := union_subset cappedSupport_subset
   (((p.subsetCollar.trans t.collarAgreement).trans t.singletonFamily_w.ge).trans subset_union_left)
 obtain ⟨_, g, k, r, _, v⟩ :=
   (HasInessentialNeighborhood.union s.compact p.compact (b.symm ▸ FramedCircle.isPreconnected_image _) s.inessentialNeighborhood p.inessentialNeighborhood).local e
    (y.trans (subset_sdiff.mpr ⟨s.terminals.support_subset_ambient, z.symm⟩))
 exact ⟨_, g, k, r, v⟩

/-- Prepare an open range of disjoint shifts. -/
lemma CompactSupport.disjoint_translates
   (p : t.CompactSupport d T D P q)
   (s : t.AdmissibleCaps d)
   {N : Set complexTwoSpace}
   (o : IsOpen N) (i : t.cappedSupport d ∪ T ⊆ N) :
    ∃ A ∈ 𝓝 (0 : ℝ),∃ r : HeightTranslation, r.GlobalTranslation ∧
      (∀ a ∈ A,
        EqOn (r.shift a) (q.shift a) T ∧
        r.shift a '' (t.cappedSupport d ∪ T) ⊆ N ∧
        Disjoint (r.shift a '' t.cappedSupport d) D) ∧
      (∀ a ∈ A,∀ b ∈ A, a ≠ b →
       Disjoint (t.translatedSupport T (r.shift a)) (r.shift b '' (t.cappedSupport d ∪ T)) ∧
       Disjoint (r.shift a '' t.cappedCircles d) (r.shift b '' (t.tower.support ∪ T))) := by
 obtain ⟨r, h, k, c⟩ := s.extend_adapted_translation p.compact p.subsetCollar p.translatesNear p.adapted
 have f : ∀ᶠu in 𝓝 (0:ℝ),∀x∈T,r.shift u x=q.shift u x:= p.compact.eventually_uniform_on_compact fun x m=>(c x m).2
 have m : ∀ᶠu in 𝓝 (0:ℝ),∀x∈t.cappedSupport d∪T,r.shift u x∈N :=
    (s.compact.union p.compact).eventually_uniform_on_compact fun x n => h.tendsto_push x (o.mem_nhds (i n))
 have j : ∀ᶠu in 𝓝 (0:ℝ),∀x∈t.cappedSupport d,r.shift u x∉D:=
     s.compact.eventually_uniform_on_compact fun x n => h.tendsto_push x (p.closedObstacle.compl_mem_nhds (disjoint_right.mp p.disjoint n))
 have l := s.separate p.compact k h; rw[show (0 : ℝ×ℝ) = (0, 0) from rfl, nhds_prod_eq] at l
 obtain ⟨B, e, J, o, z⟩ := mem_prod_iff.mp l
 refine ⟨_, inter_mem ((f.and m).and j) (inter_mem e o), _, h,?_,?_⟩
 · rintro a ⟨⟨⟨m, n⟩, g⟩, _⟩
   exact ⟨fun _ => m _, image_subset_iff.mpr n, disjoint_left.mpr (by rintro _ ⟨x, v, rfl⟩; exact g x v)⟩
 rintro x ⟨-, u,-⟩ y ⟨-,-, v⟩; exact @z (x, y) ⟨u, v⟩

lemma DisjointSupports.congr
   {J : Type} {f g : J×Bool → ambientSelfMap} {x : J → complexTwoSpace} {L : J → Set complexTwoSpace}
   (a : t.DisjointSupports W T P f x L) (e :∀ i, EqOn (g i) (f i) T) (u : t.BoundaryHomotopy T P) :
   t.DisjointSupports W T P g x L := by
 have c i : g i ∘ P = f i ∘ P := funext fun j => e i (u.maps (mem_univ j))
 exact ⟨fun j =>
     (show (fun u => g (j, u) ∘ P) = (fun u => f (j, u) ∘ P) from funext fun _ => c _).symm ▸ a.neighborhoods _,
    a.disjoint, fun j k => by rw[c, (e _).image_eq, a.allowedOverlaps],
    fun j k n b => (e _).image_eq.symm ▸ a.avoidsOthers j k n b⟩

lemma CompactSupport.exists_injective_supports
   (p : t.CompactSupport d T D P q)
   (l : t.DisjointCopies W R T D P q)
   (s : t.AdmissibleCaps d)
   (e : IsOpen (V\W))
   (z : Disjoint W (t.singletonFamily.cappedSupport d))
   {J : Type}[Finite J] :
    ∃ x : J → complexTwoSpace, (∀ j, x j ∈ R) ∧ Injective x ∧ HasDisjointSupports V W (admissibleObstacles t W) (range x) := by
 obtain ⟨N, v, o, i, h⟩ := p.exists_open_inessential_neighborhood s e z
 obtain ⟨A, m, r, c, g, f⟩ := p.disjoint_translates s o i
 obtain ⟨β, x, L, b, a, j, w⟩ := l (J := J) m
 let y k := r.shift (β k)
 have C := fun k => (g _ (j k).1)
 have F k := f _ (j k).1 0 (mem_of_mem_nhds m) (j k).2.1
 simp only [c.step_zero, image_id] at F
 have ap (i) : Disjoint (y i '' T) t.collar.support := (C i).1.image_eq.symm ▸ (j i).2.2
 have E : t.tower.attachingCircles ∪ T ⊆ t.cappedSupport d ∪ T := union_subset_union (t.tower.attachingCircles_in.trans support_subset_cappedSupport) Subset.rfl
 have da (i) : Disjoint (y i '' t.cappedCircles d) t.collar.support := by
    exact (disjoint_union_right.mpr ⟨(F i).2.mono_right subset_union_right,
      (C i).2.2.mono_left (image_mono cappedCircles_in)⟩).mono_right p.covers
 have diskCylinder : t.singletonFamily.cappedSupport d ⊆ t.collar.support ∪ t.cappedSupport d := by
    rw [TowerFamily.cappedSupport, t.singletonFamily_w, support, union_assoc]
    exact Subset.rfl
 refine ⟨_, fun _ => (w _).1,
   (b.congr (g := y) (fun k => (C k).1) p.boundaryHomotopy).exists_injective_supports p.boundaryHomotopy p.compact p.dimensionBound s z
      (subset_union_left.trans i) o v h (fun _ => c.smooth_step _) ?_ ?_ ?_ ?_ ?_ ?_⟩
 · intro i
   refine subset_sdiff.mpr ⟨(image_mono E).trans (C i).2.1,
     (disjoint_union_right.mpr ⟨?_, (F i).1.mono_right subset_union_left⟩).mono_right diskCylinder⟩
   rw[translatedSupport, image_union]
   exact disjoint_union_left.mpr ⟨(da i).mono_left (image_mono subset_union_left), ap _⟩
 · intro i; exact subset_sdiff.mpr
    ⟨(image_mono (cappedCircles_in.trans subset_union_left)).trans (C _).2.1,
      disjoint_union_right.mpr ⟨da i, (F i).2.mono_right subset_union_left⟩⟩
 · intro i k h
   exact (f _ (j i).1 _ (j k).1 (fun e => h (a e))).1.mono_right (image_mono E)
 · intro i k h
   exact (f _ (j i).1 _ (j k).1 (fun e => h (a e))).2.mono_right
     (image_mono (union_subset_union t.tower.attachingCircles_in Subset.rfl))
 · intro k i
   exact (C i).2.2.symm.mono (w k).2.1 (image_mono cappedCircles_in)
 intro k
 exact (disjoint_union_right.mpr ⟨(w k).2.2, p.disjoint.mono_left (w k).2.1⟩).mono_right diskCylinder

lemma CompactSupport.finiteDisjointSupports
   (p : t.CompactSupport d T D P q)
   (l : t.DisjointCopies W R T D P q)
   (s : t.AdmissibleCaps d)
   (e : IsOpen (V\W))
   (z : Disjoint W (t.singletonFamily.cappedSupport d))
   (o : IsOpen V) (v : W ⊆ V)
   (r : RegularSheetGerm W R) (c : IsPreconnected R) :
   HasFiniteDisjointSupports V W (admissibleObstacles t W) R := by
 intro X a b
 have : Finite X := a.to_subtype
 obtain ⟨u, i, h, f⟩ := p.exists_injective_supports l s e z (J := X)
 have d := admissibleObstacles.supportConditions (t := t) o v e
 obtain ⟨y, j, k⟩ := exists_distinct_representatives (s := (univ : Set X)) finite_univ
    (P := fun _ => R)
    (fun m _ => r.infinite ⟨_, i m⟩) ((finite_range u).union a)
 have g : HasDisjointSupports V W (admissibleObstacles t W) (y '' univ ∪ ∅) := by
   refine HasDisjointSupports.image_union (x := u) (P := fun _ => R) d finite_univ
     (fun i' x => ⟨r.1, c, i _, (k _ x).1⟩)
     h.injOn j (disjoint_right.mpr ?_) finite_empty (disjoint_empty _) (disjoint_empty _) ?_
   · rintro _ ⟨z, t, rfl⟩
     rw[image_univ]
     exact (not_or.mp (k _ t).2).1
   simpa
 rw[← (show (Subtype.val : X → complexTwoSpace) '' univ ∪ ∅= X by simp)]
 exact HasDisjointSupports.image_union (P := fun _ => R) d finite_univ (fun i' w => ⟨r.1, c, (k _ w).1, b i'.prop⟩)
    j Subtype.val_injective.injOn (disjoint_left.mpr (by
      rintro _ ⟨_, w, rfl⟩ ⟨u, _, e⟩; exact (not_or.mp (k _ w).2).2 (e ▸ u.prop)))
    finite_empty (disjoint_empty _) (disjoint_empty _) g

end CollaredTower
end DifferentialTopology.Handles

end

end

end OAI
