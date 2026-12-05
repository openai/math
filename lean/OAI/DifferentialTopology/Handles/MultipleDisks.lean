module

public import OAI.DifferentialTopology.Handles.CompactObstacles

/-! Moving meridian supports past finitely many obstacles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- A relatively open subset of the regular locus. -/
def RegularSheetGerm (W P : Set complexTwoSpace) : Prop := P ⊆ regularLocus W ∧ AgreeNear P P W

variable {V W U P N : Set complexTwoSpace} {x : complexTwoSpace}

lemma exists_inessential_neighborhood (v : V ∈ 𝓝 x) :∃ N ∈ 𝓝 x, HasInessentialNeighborhood V N := by
 obtain ⟨r, q, y⟩ := Metric.mem_nhds_iff.mp v
 exact ⟨_, ball_mem_nhds _ q, _, isOpen_ball, Subset.rfl, y,
    InessentialIn.restrict (convex_inessentialIn (convex_ball _ _)) y .rfl⟩

/--
A small inessential patch of the regular sheet remains path connected after removing any finite
subset.
-/
lemma RegularSheetPoint.pathConnected_diff_finite (a : RegularSheetPoint W x) (v : V ∈ 𝓝 x)
    (n : N ∈ 𝓝 x) :
   ∃ P, RegularSheetGerm W P ∧ x ∈ P ∧ P ⊆ N ∧ HasInessentialNeighborhood V P ∧
    ∀ F : Set complexTwoSpace, F.Finite → IsPathConnected (P\F) := by
 obtain ⟨f, ⟨z, t⟩, rfl, A, e, d⟩ := a
 cases show t = 0 from e
 obtain ⟨K, k, b⟩ := exists_inessential_neighborhood v
 obtain ⟨L, l, h⟩ := A.toImmersionAt.inj
 obtain ⟨r, p, h'⟩ := Metric.mem_nhds_iff.mp (A.near.and ((eventually_eventually_nhds.mpr d).and
    (inter_mem l (A.smoothAt.continuousAt.eventually (p := fun x => x ∈ K ∩ N) (inter_mem k n)))))
 let D := ball z r
 have sub (u : ℂ) : (u, 0) ∈ ball (z, (0 : ℂ)) r ↔ u ∈ D := by simp [D, Prod.dist_eq]
 have m : MapsTo (diskMap f) D (K ∩ N) := fun u i => (h' ((sub _).mpr i)).2.2.2

 let P := diskMap f '' D
 have reg : P ⊆ regularLocus W := by
   rintro _ ⟨y, q, rfl⟩
   have a := h' ((sub _).mpr q)
   exact ⟨_, _, rfl, a.1, rfl, a.2.1⟩
 refine ⟨P, ⟨reg,?_⟩, ⟨_, mem_ball_self p, rfl⟩,
    (image_subset_iff.mpr m).trans inter_subset_right,
    b.smaller ((image_subset_iff.mpr m).trans inter_subset_left),?_⟩
 · rintro _ ⟨y, q, rfl⟩
   have w := (sub _).mpr q
   filter_upwards [(h' w).1.image_mem_nhds (isOpen_ball.mem_nhds w)]
   rintro _ ⟨⟨u, v⟩, l, rfl⟩
   refine ⟨fun t =>?_, fun t => regularLocus_sub (reg t)⟩
   cases show v = 0 from (h' l).2.1.self_of_nhds.mp t
   exact ⟨_, (sub _).mp l, rfl⟩
 intro F a
 let T := D ∩ diskMap f ⁻¹' F
 have q : T.Finite := (a.subset (image_subset_iff.mpr fun _ (m : _ ∈ T) => m.2)).of_finite_image
    (fun _ y _ z e => Prod.mk.inj (h (h' ((sub _).mpr y.1)).2.2.1 (h' ((sub _).mpr z.1)).2.2.1 e) |>.1)
 unfold P; rw[←image_sdiff_preimage, show D\diskMap f ⁻¹' F = D\T by unfold T; grind]
 exact (q.countable.countablyParametrized.isPathConnected_complement (t := 0) localDim_complex (by decide) isOpen_ball
    ((convex_ball _ _).isConnected ⟨_, mem_ball_self p⟩)).image'
    (fun y t => ((immersionAt_column y).smoothAt.thenComp (h' ((sub _).mpr t.1)).1.smoothAt).continuousAt.continuousWithinAt)

lemma HasMeridianSupportIn.propagate_on_sheet
    (p : IsOpen (V\W))
    (o : IsOpen U)
    (d : IsPathConnected P)
    (r : P ⊆ regularLocus W) (c : P ⊆ U) (w : HasInessentialNeighborhood V P)
    (m : x ∈ P) (t : HasMeridianSupportIn V W U x) :
   ∀ y ∈ P, HasMeridianSupportIn V W U y := by
 intro y n
 obtain ⟨f, g⟩ := d.joinedIn x m y n
 have b := range_subset_iff.mpr g
 exact t.propagate_pathConnected o p (b.trans c) (b.trans r)
    (isCompact_range f.continuous) (w.smaller b)
    (isPreconnected_range f.continuous)
    ⟨_, f.source⟩ _ ⟨_, f.target⟩

lemma RegularSheetGerm.frequently_outside_finite
    {F : Set complexTwoSpace} (l : F.Finite)
    (p : RegularSheetGerm W P) (m : x ∈ P) :
    ∃ᶠy in 𝓝 x,y∈P\F:=
   ((RegularSheetPoint.frequently_regular_outside (p.1 m) l.countable.countablyParametrized).and_eventually (p.2 _ m)).mono
      fun _ h => ⟨h.2.mp (regularLocus_sub h.1.1), h.1.2⟩

lemma HasMeridianSupportIn.propagate_connected
    (v : IsOpen V) (p : IsOpen (V\W)) (s : W ⊆ V)
    (o : IsOpen U)
    {F : Set complexTwoSpace} (l : F.Finite)
    (u : regularLocus W\F ⊆ U)
    (b : IsPreconnected P)
    (r : P ⊆ regularLocus W)
    (m : x ∈ P\F)
    (t : HasMeridianSupportIn V W U x) :
    ∀ y ∈ P\F, HasMeridianSupportIn V W U y := by
 let I x:= ∃ᶠy in 𝓝 x,y∈regularLocus W\F ∧ HasMeridianSupportIn V W U y
 have clause {N : Set complexTwoSpace} (a : RegularSheetGerm W N) (w : HasInessentialNeighborhood V N) (j : IsPathConnected (N\F))
      (z) (g : z ∈ N) : I z ↔ ∀ y ∈ N\F, HasMeridianSupportIn V W U y := by
   refine ⟨?_, fun h => (a.frequently_outside_finite l g).mono fun _ d => ⟨⟨a.1 d.1, d.2⟩, h _ d⟩⟩
   intro h
   obtain ⟨e, ⟨⟨d, k⟩, h⟩, n⟩ := (h.and_eventually (a.2 _ g)).exists
   exact h.propagate_on_sheet p o j (sdiff_subset.trans a.1)
      ((sdiff_subset_sdiff_left a.1).trans u)
      (w.smaller sdiff_subset) ⟨n.mp (regularLocus_sub d), k⟩
 have patch (z) (d : z ∈ P) :∃ N, RegularSheetGerm W N ∧ z ∈ N ∧ HasInessentialNeighborhood V N ∧ IsPathConnected (N\F) := by
    obtain ⟨_, a, w,-, c, h⟩ := RegularSheetPoint.pathConnected_diff_finite (r d) (v.mem_nhds <| s <| regularLocus_sub (r d)) univ_mem
    exact ⟨_, a, w, c, h _ l⟩
 have g : I x := by
   obtain ⟨_, a, n, c, h⟩ := patch x m.1
   exact (clause a c h _ n).mpr (t.propagate_on_sheet p o h (sdiff_subset.trans a.1)
      ((sdiff_subset_sdiff_left a.1).trans u)
      (c.smaller sdiff_subset) ⟨n, m.2⟩)
 intro y n
 obtain ⟨_, a, i, c, h⟩ := patch y n.1
 refine (clause a c h y i).mp ?_ y ⟨i, n.2⟩
 refine (b.induction₂' (fun x y => I x ↔ I y) ?_
   (fun _ _ _ _ _ _ => Iff.trans) m.1 n.1).mp g
 intro z d
 obtain ⟨_, a, i, c, h⟩ := patch z d
 filter_upwards[self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
       (a.2 _ i)] with _ t b
 have w := (clause a c h z i).trans (clause a c h _ (b.mp (regularLocus_sub (r t)))).symm
 exact ⟨w, w.symm⟩

end DifferentialTopology.Handles
end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

structure DisjointMeridianSupports (V W Y F : Set complexTwoSpace)
    (K : complexTwoSpace → Set complexTwoSpace) : Prop where
 supports :∀ x ∈ F, MeridianSupport V W x (K x)
 disjoint : F.PairwiseDisjoint K
 avoids :∀ x ∈ F, Disjoint (K x) Y

/-- Conditions for choosing disjoint meridian supports from a prescribed family. -/
structure SupportConditions (V W : Set complexTwoSpace) (S : Set (Set complexTwoSpace)) : Prop where
  ambientOpen : IsOpen V
  contained : W ⊆ V
  exteriorOpen : IsOpen (V\W)
  complementsOpen :∀ Y ∈ S, IsOpen (V\Y)
  disjoint :∀ Y ∈ S, Disjoint W Y

def HasDisjointSupports (V W : Set complexTwoSpace) (S : Set (Set complexTwoSpace))
    (F : Set complexTwoSpace) : Prop := ∃ Y ∈ S,∃ K, DisjointMeridianSupports V W Y F K
def HasFiniteDisjointSupports (V W : Set complexTwoSpace) (S : Set (Set complexTwoSpace))
    (P : Set complexTwoSpace) : Prop := ∀ F, F.Finite → F ⊆ P → HasDisjointSupports V W S F

variable {V W Y P A Q R F : Set complexTwoSpace} {K : complexTwoSpace → Set complexTwoSpace} {S : Set (Set complexTwoSpace)}
         {x z : complexTwoSpace}

lemma HasInessentialNeighborhood.subset_ambient (t : HasInessentialNeighborhood V P) :
    P ⊆ V := by obtain ⟨_, _, a, b, _⟩ := t; exact a.trans b

def supportComplement (V Y : Set complexTwoSpace) (K : complexTwoSpace → Set complexTwoSpace)
    (F : Set complexTwoSpace) : Set complexTwoSpace :=
   (V\Y) \ ⋃x ∈ F, K x

namespace DisjointMeridianSupports
lemma sub (a : DisjointMeridianSupports V W Y F K) (t : A ⊆ F) : DisjointMeridianSupports V W Y A K :=
  ⟨fun _ m => a.supports _ (t m), a.disjoint.subset t,
      fun _ m => a.avoids _ (t m)⟩

variable (b : DisjointMeridianSupports V W Y F K)
include b
lemma isOpen_complement (h : SupportConditions V W S) (y : Y ∈ S) (f : F.Finite) :
    IsOpen (supportComplement V Y K F) :=
  (h.complementsOpen _ y).sdiff (f.isCompact_biUnion (fun _ m => (b.supports _ m).compact)).isClosed

lemma segment_disjoint (h : SupportConditions V W S) (y : Y ∈ S) :
   W\F ⊆ supportComplement V Y K F := fun _ m => by
 refine ⟨⟨h.contained m.1, disjoint_left.mp (h.disjoint _ y) m.1⟩,?_⟩
 intro t
 obtain ⟨z, n, k⟩ := mem_iUnion₂.mp t
 exact m.2 (mem_singleton_iff.mp ((b.supports _ n).intersectionSubset ⟨k, m.1⟩) ▸ n)

lemma insert_of_localSupport (y : Y ∈ S)
   (u : HasMeridianSupportIn V W (supportComplement V Y K F) x) :
  HasDisjointSupports V W S (insert x F) := by
 classical
 obtain ⟨H, s, d⟩ := u
 have a : Disjoint H Y := disjoint_left.mpr fun _ h => (s h).1.2
 have p j (m : j ∈ F) : Disjoint H (K j) := disjoint_left.mpr fun _ h q => (s h).2 (mem_iUnion₂.mpr ⟨_, m, q⟩)
 have r j (m : j ∈ F) : j ≠ x := by
    rintro rfl; exact disjoint_left.mp (p _ m) d.containsPoint (b.supports _ m).containsPoint
 let L j := if j = x then H else K j
 have l j (m : j ∈ F) : L j = K j := ite_eq_right (r j m)
 have c : L x = H := ite_eq_left rfl
 refine ⟨_, y, L,?_,?_,?_⟩
 · rintro j (rfl|m)
   · rw[c]; exact d
   rw[l _ m]; exact b.supports _ m
 · rintro j (rfl|m) t (rfl|w) n <;> change Disjoint (L _) (L _)
   · exact (n rfl).elim
   · rw[c, l _ w]; exact p _ w
   · rw[c, l _ m]; exact (p _ m).symm
   rw[l _ m, l _ w]; exact b.disjoint m w n
 rintro j (rfl|m)
 · rw[c]; exact a
 rw[l _ m]; exact b.avoids _ m

lemma insert_along_sheet
   (h : SupportConditions V W S) (y : Y ∈ S) (u : HasMeridianSupportIn V W (supportComplement V Y K F) x) (s : F.Finite)
   (v : IsPreconnected P) (d : P ⊆ regularLocus W)
   (m : x ∈ P)
   (t : z ∈ P\F) :
   HasDisjointSupports V W S (insert z F) := by
 have g : x ∉ F := by
    obtain ⟨L, c, p⟩ := u
    exact fun f => (c p.containsPoint).2 (mem_iUnion₂.mpr ⟨_, f, (b.supports _ f).containsPoint⟩)
 exact b.insert_of_localSupport y (u.propagate_connected h.ambientOpen h.exteriorOpen h.contained (b.isOpen_complement h y s) s
     ((sdiff_subset_sdiff_left regularLocus_sub).trans (b.segment_disjoint h y)) v d ⟨m, g⟩ z t)

lemma subset_complement {E : Set complexTwoSpace}
   (s : E ⊆ F) (w : x ∈ F) (n : x ∉ E) :
    K x ⊆ supportComplement V Y K E := fun _ t => by
 refine ⟨⟨(b.supports x w).inessentialNeighborhood.subset_ambient t, disjoint_left.mp (b.avoids x w) t⟩,?_⟩
 intro m; obtain ⟨j, u, k⟩ := mem_iUnion₂.mp m
 exact disjoint_left.mp (b.disjoint w (s u) (fun h => n (h ▸ u))) t k

end DisjointMeridianSupports
lemma HasDisjointSupports.sub (t : HasDisjointSupports V W S F) (r : A ⊆ F) :
    HasDisjointSupports V W S A := by
  obtain ⟨_, y, K, b⟩ := t; exact ⟨_, y, K, b.sub r⟩

lemma HasDisjointSupports.insert_of_connected
   (k : HasDisjointSupports V W S (insert x F)) (n : x ∉ F)
   (h : SupportConditions V W S) (s : F.Finite)
   (v : IsPreconnected P) (d : P ⊆ regularLocus W)
   (m : x ∈ P)
   (t : z ∈ P\F) :
   HasDisjointSupports V W S (insert z F) := by
 obtain ⟨Y, y, K, w⟩ := k
 have j := mem_insert x F
 exact (w.sub (subset_insert x F)).insert_along_sheet h y ⟨_, w.subset_complement (subset_insert x F)
     j n, w.supports _ j⟩ s v d m t

def ExtendsDisjointSupports (V W : Set complexTwoSpace) (S : Set (Set complexTwoSpace))
    (P F : Set complexTwoSpace) : Prop :=
    ∀ E : Set complexTwoSpace, E.Finite → E ⊆ P → HasDisjointSupports V W S (F ∪ E)

lemma HasFiniteDisjointSupports.union_of_insert
   (p : HasFiniteDisjointSupports V W S P)
   (d :∀ x ∈ Q\P,∀ F : Set complexTwoSpace, F.Finite → F ⊆ P ∪ Q → x ∉ F →
      ExtendsDisjointSupports V W S P F → HasDisjointSupports V W S (insert x F)) :
   HasFiniteDisjointSupports V W S (P ∪ Q) := by
 have h {F : Set complexTwoSpace} (m : F.Finite) (n : F ⊆ Q\P) : ExtendsDisjointSupports V W S P F := by
    induction F, m using Set.Finite.induction_on with
    | empty => simpa [ExtendsDisjointSupports, HasFiniteDisjointSupports] using p
    | @insert i F b m h =>
      intro E l w
      rw[insert_union]
      have e := n (mem_insert i F)
      have t := (subset_insert i F).trans n
      apply d i e _ (m.union l) (union_subset (t.trans sdiff_subset |>.trans subset_union_right)
        (w.trans subset_union_left)) (not_or.mpr ⟨b, fun u => e.2 (w u)⟩)
      intro D f r
      rw[union_assoc]
      exact h t _ (l.union f) (union_subset w r)
 intro F m y
 exact (h (m.sdiff) (show F\P ⊆ Q\P by grind) (F ∩ P) (m.inter_of_left _) inter_subset_right).sub
    (by grind)

lemma HasFiniteDisjointSupports.propagate_connected
    (h : SupportConditions V W S)
    (d : RegularSheetGerm W P) (a : RegularSheetGerm W Q)
    (n : (P ∩ Q).Nonempty)
    (v : IsPreconnected Q)
    (p : HasFiniteDisjointSupports V W S P) :
    HasFiniteDisjointSupports V W S (P ∪ Q) := by
 apply p.union_of_insert
 intro x m F s t f b
 obtain ⟨y, i, j⟩ := n
 obtain ⟨z, ⟨r, u⟩, w⟩ := ((d.frequently_outside_finite s i).and_eventually (a.2 _ j)).exists
 have k : HasDisjointSupports V W S (insert z F) := by
   rw [insert_eq, union_comm]; exact b _ (finite_singleton _) (singleton_subset_iff.mpr r)
 exact k.insert_of_connected u h s v a.1 (w.mp (regularLocus_sub (d.1 r))) ⟨m.1, f⟩

end DifferentialTopology.Handles

end

end

end OAI
