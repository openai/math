import OAI.Geometry.DifferentialTopology.Surgery.MeridianPropagation

/-!
Enlarge fillable patches and choose disjoint regions in which a finite set of meridians bounds
disks.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

structure DisjointMeridianFillings (V W Y F : Set ComplexPlanePair)
    (K : ComplexPlanePair→Set ComplexPlanePair) :
    Prop where
 filling : ∀x ∈ F, MeridianFilling V W x (K x)
 disjoint : F.PairwiseDisjoint K
 avoids : ∀x ∈ F, Disjoint (K x) Y

structure FillingRegions (V W : Set ComplexPlanePair) (S : Set (Set ComplexPlanePair)) : Prop where
  isOpen : IsOpen V
  subset : W ⊆ V
  isOpen_exterior : IsOpen (V\W)
  isOpen_compl : ∀Y ∈ S, IsOpen (V\Y)
  disjoint : ∀Y ∈ S, Disjoint W Y

def SimultaneouslyFillable (V W : Set ComplexPlanePair) (S : Set (Set ComplexPlanePair))
    (F : Set ComplexPlanePair) :
    Prop :=
  ∃Y ∈ S, ∃K, DisjointMeridianFillings V W Y F K

def FinitelyFillable (V W : Set ComplexPlanePair) (S : Set (Set ComplexPlanePair))
    (P : Set ComplexPlanePair) :
    Prop :=
  ∀F, F.Finite→F ⊆ P→SimultaneouslyFillable V W S F

variable {V W Y P A Q R F : Set ComplexPlanePair} {K : ComplexPlanePair→Set ComplexPlanePair}
  {S : Set (Set ComplexPlanePair)}
         {x z : ComplexPlanePair}

lemma KillsNearbyLoops.subset (t : KillsNearbyLoops V P) : P ⊆ V := by
  obtain ⟨_, _, a, b, _⟩ := t;exact a.trans b

def offFillings(V Y : Set ComplexPlanePair) (K : ComplexPlanePair→Set ComplexPlanePair)
    (F : Set ComplexPlanePair) :
    Set ComplexPlanePair :=
   (V\Y) \ ⋃x ∈ F, K x

namespace DisjointMeridianFillings

lemma sub (a : DisjointMeridianFillings V W Y F K) (t : A ⊆ F) :
    DisjointMeridianFillings V W Y A K :=
  ⟨fun _ m => a.filling _ (t m), a.disjoint.subset t,
      fun _ m => a.avoids _ (t m)⟩

variable (b : DisjointMeridianFillings V W Y F K)
include b
lemma isOpen_complement (h : FillingRegions V W S) (y : Y ∈ S) (f : F.Finite) :
    IsOpen (offFillings V Y K F) :=
  (h.isOpen_compl _ y).sdiff (f.isCompact_biUnion (fun _ m => (b.filling _ m).compact)).isClosed

lemma clear (h : FillingRegions V W S) (y : Y ∈ S) :
   W\F ⊆ offFillings V Y K F := fun _ m => by
 refine ⟨⟨h.subset m.1, disjoint_left.mp (h.disjoint _ y) m.1⟩, ?_⟩
 intro t
 obtain ⟨z, n, k⟩ := mem_iUnion₂.mp t
 exact m.2 (mem_singleton_iff.mp ((b.filling _ n).meets ⟨k, m.1⟩) ▸ n)

lemma insert (y : Y ∈ S)
   (u : HasMeridianFilling V W (offFillings V Y K F) x) :
  SimultaneouslyFillable V W S (insert x F) := by
 classical
 obtain ⟨H, s, d⟩ := u
 have a : Disjoint H Y := disjoint_left.mpr fun _ h => (s h).1.2
 have p j (m : j ∈ F) : Disjoint H (K j) :=
   disjoint_left.mpr fun _ h q => (s h).2 (mem_iUnion₂.mpr ⟨_, m, q⟩)
 have r j (m : j ∈ F) : j ≠ x := by
    rintro rfl;exact disjoint_left.mp (p _ m) d.mem (b.filling _ m).mem
 let L j := if j = x then H else K j
 have l j (m : j ∈ F) : L j = K j := ite_eq_right (r j m)
 have c : L x = H := ite_eq_left rfl
 refine ⟨_, y, L, ?_, ?_, ?_⟩
 · rintro j (rfl|m)
   · rw[c];exact d
   rw[l _ m];exact b.filling _ m
 · rintro j (rfl|m) t (rfl|w) n <;> change Disjoint (L _) (L _)
   · exact (n rfl).elim
   · rw[c, l _ w];exact p _ w
   · rw[c, l _ m];exact (p _ m).symm
   rw[l _ m, l _ w];exact b.disjoint m w n
 rintro j (rfl|m)
 · rw[c];exact a
 rw[l _ m];exact b.avoids _ m

lemma insert_off
   (h : FillingRegions V W S)(y : Y ∈ S)(u : HasMeridianFilling V W (offFillings V Y K F) x)
     (s : F.Finite)
   (v : IsPreconnected P)(d : P ⊆ regularSheetLocus W)
   (m : x ∈ P)
   (t : z ∈ P\F) :
   SimultaneouslyFillable V W S (Insert.insert z F) := by
 have g : x ∉ F := by
    obtain ⟨L, c, p⟩ := u
    exact fun f => (c p.mem).2 (mem_iUnion₂.mpr ⟨_, f, (b.filling _ f).mem⟩)
 exact b.insert y (u.propagate_off_finite h.isOpen h.isOpen_exterior h.subset
     (b.isOpen_complement h y s) s
     ((sdiff_subset_sdiff_left regularLocus_subset).trans (b.clear h y)) v d ⟨m, g⟩ z t)

lemma subset_complement {E : Set ComplexPlanePair}
   (s : E ⊆ F)(w : x ∈ F)(n : x ∉ E) :
    K x ⊆ offFillings V Y K E := fun _ t => by
 refine ⟨⟨(b.filling x w).killsNearbyLoops.subset t, disjoint_left.mp (b.avoids x w) t⟩, ?_⟩
 intro m;obtain ⟨j, u, k⟩ := mem_iUnion₂.mp m
 exact disjoint_left.mp (b.disjoint w (s u) (fun h => n (h ▸ u))) t k

end DisjointMeridianFillings

lemma SimultaneouslyFillable.sub (t : SimultaneouslyFillable V W S F) (r : A ⊆ F) :
    SimultaneouslyFillable V W S A := by
  obtain ⟨_, y, K, b⟩ := t; exact ⟨_, y, K, b.sub r⟩

lemma SimultaneouslyFillable.move
   (k : SimultaneouslyFillable V W S (insert x F))(n : x ∉ F)
   (h : FillingRegions V W S)(s : F.Finite)
   (v : IsPreconnected P)(d : P ⊆ regularSheetLocus W)
   (m : x ∈ P)
   (t : z ∈ P\F) :
   SimultaneouslyFillable V W S (insert z F) := by
 obtain ⟨Y, y, K, w⟩ := k
 have j := mem_insert x F
 exact (w.sub (subset_insert x F)).insert_off h y ⟨_, w.subset_complement (subset_insert x F)
     j n, w.filling _ j⟩ s v d m t

def RemainsFillable(V W : Set ComplexPlanePair) (S : Set (Set ComplexPlanePair))
    (P F : Set ComplexPlanePair) :
    Prop :=
    ∀E : Set ComplexPlanePair, E.Finite→E ⊆ P→SimultaneouslyFillable V W S (F∪E)

lemma FinitelyFillable.extend
   (p : FinitelyFillable V W S P)
   (d : ∀x ∈ Q\P, ∀F : Set ComplexPlanePair, F.Finite→F ⊆ P∪Q→x ∉ F→
      RemainsFillable V W S P F→ SimultaneouslyFillable V W S (insert x F)) :
   FinitelyFillable V W S (P∪Q) := by
 have h{F : Set ComplexPlanePair}(m : F.Finite)(n : F ⊆ Q\P) : RemainsFillable V W S P F := by
    induction F, m using Set.Finite.induction_on with
    | empty=>simpa [RemainsFillable,FinitelyFillable] using p
    | @insert i F b m h=>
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
 exact (h (m.sdiff) (show F\P ⊆ Q\P by grind) (F∩P) (m.inter_of_left _) inter_subset_right).sub
    (by grind)

lemma FinitelyFillable.union
    (h : FillingRegions V W S)
    (d : RegularPatch W P)(a : RegularPatch W Q)
    (n : (P∩Q).Nonempty)
    (v : IsPreconnected Q)
    (p : FinitelyFillable V W S P) :
    FinitelyFillable V W S (P∪Q) := by
 apply p.extend
 intro x m F s t f b
 obtain ⟨y, i, j⟩ := n
 obtain ⟨z, ⟨r, u⟩, w⟩ := ((d.frequently_off_finite s i).and_eventually (a.2 _ j)).exists
 have k : SimultaneouslyFillable V W S (insert z F) := by
   rw [insert_eq, union_comm]; exact b _ (finite_singleton _) (singleton_subset_iff.mpr r)
 exact k.move u h s v a.1 (w.mp (regularLocus_subset (d.1 r))) ⟨m.1, f⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {V W P D : Set ComplexPlanePair} {S : Set (Set ComplexPlanePair)}

lemma RegularPatch.union (a : RegularPatch W P) (b : RegularPatch W D) : RegularPatch W (P∪D) :=
  ⟨union_subset a.1 b.1, fun _ m =>
   let e := ((union_subset a.1 b.1).trans regularLocus_subset)
   m.elim (fun t => (a.2 _ t).mono fun _ h => ⟨fun w => Or.inl (h.mp w), fun w => e w⟩)
      (fun t => (b.2 _ t).mono fun _ h => ⟨fun w => Or.inr (h.mp w), fun w => e w⟩)⟩

lemma RegularPatch.many {J : Set (Set ComplexPlanePair)}
    (s : ∀i ∈ J, RegularPatch W i) : RegularPatch W (⋃₀J) := by
 let t := sUnion_subset fun i m => (s i m).1
 refine ⟨t, ?_⟩
 rintro x ⟨j, m, n⟩
 exact ((s _ m).2 _ n).mono fun _ e => ⟨fun w => ⟨_, m, e.mp w⟩, fun w => regularLocus_subset (t w)⟩

def FillablePatch (V W : Set ComplexPlanePair) (S : Set (Set ComplexPlanePair))
    (P : Set ComplexPlanePair) :
    Prop :=
  RegularPatch W P ∧ FinitelyFillable V W S P

lemma exists_maximal_fillablePatch (a : RegularPatch W P)
    (b : FinitelyFillable V W S P) :
   ∃Q, P ⊆ Q ∧ Maximal (FillablePatch V W S) Q := by
 apply zorn_subset_nonempty _ _ _ (show FillablePatch _ _ _ P from ⟨a, b⟩)
 intro c n d h
 refine ⟨_, ⟨RegularPatch.many (fun _ m => (n m).1), ?_⟩, fun _ => subset_sUnion_of_mem⟩
 intro F k p
 have r : ∃u ∈ c, F ⊆ u := by
   induction F, k using Finite.induction_on with
   | empty=> obtain ⟨_,m⟩:=h;exact ⟨_,m,empty_subset _⟩
   | @insert i F _ _ ih=>
     obtain ⟨u, m, w⟩ := ih ((subset_insert _ _).trans p)
     obtain ⟨v, l, y⟩ := p (mem_insert ..)
     obtain ⟨q, t, z, b⟩ := d.directedOn _ m _ l
     exact ⟨_, t, insert_subset (b y) (w.trans z)⟩
 obtain ⟨u, m, w⟩ := r
 exact (n m).2 _ k w

def MaximalFillablePatch (V W : Set ComplexPlanePair) (S : Set (Set ComplexPlanePair))
    (P : Set ComplexPlanePair) :
    Prop :=
     Maximal (FillablePatch V W S) P

lemma MaximalFillablePatch.regularPatch (a : MaximalFillablePatch V W S P) :
    RegularPatch W P := a.1.1

lemma MaximalFillablePatch.fillable (a : MaximalFillablePatch V W S P) :
    FinitelyFillable V W S P := a.1.2

lemma MaximalFillablePatch.contains_compatible
    (a : MaximalFillablePatch V W S P)
    (d : RegularPatch W D)
    (e : FinitelyFillable V W S (P∪D)) : D ⊆ P :=
   subset_union_right.trans (a.2 (show FillablePatch V W S (P∪D) from ⟨a.regularPatch.union d, e⟩)
     subset_union_left)

lemma MaximalFillablePatch.both
   (a : MaximalFillablePatch V W S P)(h : FillingRegions V W S) :
   ∀x ∈ regularSheetLocus W, ∀ᶠy in 𝓝 x, y ∈ regularSheetLocus W→(x ∈ P ↔ y ∈ P) := by
  intro x i
  obtain ⟨D, q, t, -, -, u⟩ :=
    RegularSheetAt.exists_pathConnected_patch i (h.isOpen.mem_nhds (h.subset (regularLocus_subset i))) univ_mem
  have e:IsPreconnected D:=by simpa using (u ∅ finite_empty).isConnected.isPreconnected
  have k (r : (P∩D).Nonempty) : D ⊆ P :=
    a.contains_compatible q (a.fillable.union h a.regularPatch q r e)
  filter_upwards[q.2 _ t] with y z r
  let n := z.mp (regularLocus_subset r)
  exact ⟨fun j => k ⟨_, j, t⟩ n, fun j => k ⟨_, j, n⟩ t⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def firstPlane:Set ComplexPlanePair:={z|z.2=0}

def upperHalfPlane:Set ComplexPlanePair:={z|z.2=0 ∧ 0<z.1.im}

def lowerHalfPlane:Set ComplexPlanePair:={z|z.2=0 ∧ z.1.im<0}

lemma linear_im_fst : IsLinearMap ℝ (fun z : ComplexPlanePair => z.1.im) :=
    ⟨fun _ _ => by simp, fun _ _ => by simp⟩

lemma convex_plane : Convex ℝ firstPlane := by
  intro x (m : x.2 = 0) y (p : y.2 = 0) a b _ _ _
  simp [firstPlane, m, p]

lemma convex_north : Convex ℝ upperHalfPlane :=
  convex_plane.inter (convex_halfSpace_gt linear_im_fst 0)

lemma convex_south : Convex ℝ lowerHalfPlane :=
  convex_plane.inter (convex_halfSpace_lt linear_im_fst 0)

lemma convex_thirdPage : Convex ℝ thirdPage := by
  intro x mx y my a b p q u
  obtain ⟨j, l, i⟩ := mx
  obtain ⟨t, w, h⟩ := my
  refine ⟨by simp [j, t], by simp[l, w], ?_⟩
  simp only [Prod.snd_add, Prod.smul_snd, Complex.add_re, Complex.smul_re, smul_eq_mul]
  rcases p.eq_or_lt with v|v
  · nlinarith
  exact add_pos_of_pos_of_nonneg (mul_pos v i) (mul_nonneg q h.le)

lemma openPlane_eq_union : openPlane = upperHalfPlane ∪ lowerHalfPlane := by
 ext z;simp [openPlane, upperHalfPlane, lowerHalfPlane, ←and_or_left];intro;exact ne_comm

lemma frequently_north : ∃ᶠz in 𝓝 0, z ∈ upperHalfPlane := by
 let L (r : ℝ) : ComplexPlanePair := (complexMk 0 r, 0)
 have c:SmoothAt L 0:=by unfold L;fun_prop
 have e : L 0 = 0 := Prod.ext (by simp[L]) rfl
 rw [←e]
 exact (c.cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).frequently
    ((show ∀ᶠr in 𝓝[>]0, L r ∈ upperHalfPlane from Eventually.mono (show ∀ᶠr in 𝓝[>]0, (0 : ℝ) < r from self_mem_nhdsWithin) (
       fun _ t => ⟨rfl, t⟩)).frequently)

lemma frequently_south : ∃ᶠz in 𝓝 0, z ∈ lowerHalfPlane := by
 simpa [neg_zero] using ((continuous_neg.continuousAt (x := (0 : ComplexPlanePair))).frequently
   (frequently_north.mono fun z w=> (show -z∈lowerHalfPlane from ⟨by simp [w.1],by simp[w.2]⟩)))

variable {W V D P L : Set ComplexPlanePair} {χ : ChartMap}

lemma BranchChart.exists_connected_patch (a : BranchChart W χ) :
    ∃D, RegularPatch W D ∧ IsPreconnected D ∧ (∀ᶠz in 𝓝 0, z ∈ thirdPage→χ z ∈ D) := by
 obtain ⟨r, p, h⟩ :=
   Metric.mem_nhds_iff.mp (a.local_eq.and (a.regularAt.eventually.and a.regularAt_off_axis))
 let B := ball (0 : ComplexPlanePair) r
 let D := χ '' (B∩thirdPage)
 have s : D ⊆ regularSheetLocus W := image_subset_iff.mpr fun _ t => (h t.1).2.2 t.2
 refine ⟨D, ⟨s, ?_⟩,
    ((convex_ball _ _).inter convex_thirdPage).isPreconnected.image _
     (fun _ j => (h j.1).2.1.smoothAt.cont.continuousWithinAt),
    (isOpen_ball.eventually_mem (mem_ball_self p)).mono fun _ m n => mem_image_of_mem _
       (show _ ∈ B∩thirdPage from ⟨m, n⟩)⟩
 rintro _ ⟨x, m, rfl⟩
 have q : x.2 ≠ 0 := fun k => m.2.2.2.ne' (congr_arg Complex.re k)
 filter_upwards[(h m.1).2.1.image_mem_nhds
     (inter_mem (isOpen_ball.mem_nhds m.1) (continuousAt_snd.eventually_ne q))]
 rintro _ ⟨z, ⟨i, t⟩, rfl⟩
 exact ⟨fun u => mem_image_of_mem _ (show z ∈ B∩thirdPage from ⟨i, ((h i).1.mp u).resolve_left t⟩),
     fun j => regularLocus_subset (s j)⟩

structure BranchTransfer (χ : ChartMap) (W L : Set ComplexPlanePair) (x y : ComplexPlanePair) :
    Prop where
 upper_mem : x ∈ L
 lower_mem : y ∈ L
 junction_mem : χ 0 ∈ L
 transfer :
    ∀A, IsOpen A→L ⊆ A→TrivialMeridiansAt A W x→TrivialMeridiansAt A W y→
        ∀ᶠz in 𝓝 0, z ∈ openPlane→ TrivialMeridiansAt A W (χ z)

lemma BranchChart.exists_meridianPair
   (a : BranchChart W χ)
   (g : L∈𝓝 (χ 0))
   (c : ∀ᶠz in 𝓝 0, z ∈ openPlane→χ z ∈ P) :
    ∃K ⊆ L∩W, IsCompact K ∧ ∃x ∈ P, ∃y ∈ P, x ≠ y ∧ BranchTransfer χ W K x y := by
 obtain ⟨N, n, i⟩ := a.regularAt.toImmersionAt.inj
 obtain ⟨r, p, h⟩ := nhds_basis_closedBall.mem_iff.mp
   (a.local_eq.and (a.regularAt.eventually.and (a.first.and (c.and
      (inter_mem n (a.regularAt.smoothAt.cont.eventually (p := fun x => x ∈ L) g))))))
 let B := closedBall (0 : ComplexPlanePair) r
 let K := χ '' (B∩firstPlane)
 have j : firstPlane ⊆ sheets := subset_union_left
 have s : K ⊆ L∩W := image_subset_iff.mpr fun _ t =>
   ⟨(h t.1).2.2.2.2.2, (h t.1).1.mpr (j t.2)⟩
 have d : IsClosed firstPlane := isClosed_eq continuous_snd continuous_const
 have u : ContinuousOn χ B := fun _ t => (h t).2.1.smoothAt.cont.continuousWithinAt
 have e : IsCompact K :=
   ((isCompact_closedBall ..).inter_right d).image_of_continuousOn (u.mono inter_subset_left)
 obtain ⟨x, l, t⟩ :=
   (frequently_north.and_eventually (show ∀ᶠz in 𝓝 0, z ∈ B from closedBall_mem_nhds _ p)).exists
 obtain ⟨y, m, v⟩ :=
   (frequently_south.and_eventually (show ∀ᶠz in 𝓝 0, z ∈ B from closedBall_mem_nhds _ p)).exists
 have w : upperHalfPlane ⊆ openPlane := openPlane_eq_union.symm ▸ subset_union_left
 have f : lowerHalfPlane ⊆ openPlane := openPlane_eq_union.symm ▸ subset_union_right
 have z : openPlane ⊆ firstPlane := fun _ i => i.1
 refine ⟨_, s, e, _, (h t).2.2.2.1 (w l), _, (h v).2.2.2.1 (f m),
    (fun hxy => l.2.not_gt ((i (h t).2.2.2.2.1 (h v).2.2.2.2.1 hxy) ▸ m.2)),
    ⟨_, ⟨t, z (w l)⟩, rfl⟩, ⟨_, ⟨v, z (f m)⟩, rfl⟩, ⟨_, ⟨mem_closedBall_self p.le, rfl⟩, rfl⟩, ?_⟩
 intro A o b g y'
 have seed{R : Set ComplexPlanePair}{y} (q : R ⊆ openPlane)(r : Convex ℝ R)(k : y ∈ B∩R)(h' :
       TrivialMeridiansAt A W (χ y)) :
   ∀z ∈ B∩R, TrivialMeridiansAt A W (χ z) := fun _ u' =>
   h'.propagate o (((convex_closedBall _ _).inter r).isPreconnected.image χ (u.mono inter_subset_left))
    (image_subset_iff.mpr fun _ h1 =>
      ⟨b ⟨_, ⟨h1.1, z (q h1.2)⟩, rfl⟩, (h h1.1).2.2.1 (q h1.2)⟩)
    ⟨_, k, rfl⟩ _ ⟨_, u', rfl⟩
 filter_upwards[closedBall_mem_nhds (0 : ComplexPlanePair) p] with _ u k
 exact Or.elim (openPlane_eq_union ▸ k : _ ∈ upperHalfPlane∪lowerHalfPlane) (fun n => seed w convex_north ⟨t, l⟩ g _
     ⟨u, n⟩)
    (fun n => seed f convex_south ⟨v, m⟩ y' _ ⟨u, n⟩)

variable {x y : ComplexPlanePair} {A K H : Set ComplexPlanePair}

lemma BranchTransfer.frequently_fillable
   (l : BranchTransfer χ W L x y)
   (a : BranchChart W χ)
   (s : IsOpen (V\W))
   (o : IsOpen A)
   (g : MeridianFilling V W x K)(k : K ⊆ A)
   (b : MeridianFilling V W y H)(m : H ⊆ A)(d : Disjoint K H)
   (w : KillsNearbyLoops V L)(r : IsCompact L)(u : L ⊆ A)(v : L ⊆ W) :
    ∃ᶠz in 𝓝 0, z ∈ thirdPage ∧ HasMeridianFilling V W A (χ z) := by
 have h : IsPreconnected ((L∪K)∩H) := by
    rw[union_inter_distrib_right, d.inter_eq, union_empty]
    exact (subsingleton_singleton.anti (fun _ i => b.meets ⟨i.2, v i.1⟩)).isPreconnected
 have t : KillsNearbyLoops V ((L∪K)∪H) :=
    (g.union v r w).union (r.union g.compact) b.compact h b.killsNearbyLoops
 obtain ⟨U, j, i, n, e, q⟩ := t.exists_openNeighborhood o (union_subset (union_subset u k) m)
 have h' := l.transfer U i ((subset_union_left.trans subset_union_left).trans n)
    (g.trivialMeridiansAt i ((subset_union_right.trans subset_union_left).trans n)) (b.trivialMeridiansAt i (subset_union_right.trans n))
 have k':=a.propagates (i.mem_nhds <| n <| Or.inl <| Or.inl l.junction_mem) (isOpen_diff_of_subset s i e) h'
 refine (frequently_thirdPage.and_eventually k').mono ?_
 intro z r
 obtain ⟨_, m, b⟩ := (r.2 r.1).exists_filling e i (isOpen_diff_of_subset s i e) q
 exact ⟨r.1, _, m.trans j, b⟩

variable {S : Set (Set ComplexPlanePair)}

lemma FinitelyFillable.union_sheet
    (g : FillingRegions V W S)
    (a : BranchChart W χ)
    (e : ∀ᶠz in 𝓝 0, z ∈ openPlane→χ z ∈ P)
    (p : FinitelyFillable V W S P)(b : P ⊆ regularSheetLocus W)
    (t : χ 0 ∉ regularSheetLocus W)
    (u : RegularPatch W D)(v : IsPreconnected D)
    (d : ∀ᶠz in 𝓝 0, z ∈ thirdPage→χ z ∈ D) :
    FinitelyFillable V W S (P∪D) := by
 apply p.extend
 intro z r F s i j c
 have h : χ 0 ∉ F := fun y => t ((union_subset b u.1) (i y))
 have h1:χ 0∈W:= a.local_eq.self_of_nhds.mpr <| Or.inl rfl
 obtain ⟨N, n, q⟩ := exists_loop_trivial_nhds (g.isOpen.mem_nhds (g.subset h1))
 obtain ⟨K, l, k, x, w, y, y', m, L⟩ :=
   a.exists_meridianPair (inter_mem n (s.isClosed.isOpen_compl.mem_nhds h)) e
 have b₁ : x ∉ F := (l L.upper_mem).1.2
 have b₂ : y ∉ F := (l L.lower_mem).1.2

 obtain ⟨Y, b, T, p⟩ := c {x, y} (toFinite _) (insert_subset w (singleton_subset_iff.mpr y'))
 have B := p.sub (show F ⊆ F∪{x, y} from subset_union_left)
 let G := offFillings V Y T F
 have e₁ : x ∈ F∪{x, y} := Or.inr (Or.inl rfl)
 have e₂ : y ∈ F∪{x, y} := Or.inr (Or.inr rfl)
 have u₁ : K ⊆ W := l.trans inter_subset_right

 have u₂ : K ⊆ G := fun _ h => B.clear g b ⟨u₁ h, (l h).1.2⟩

 obtain ⟨h, ⟨α, β⟩, γ⟩ := ((L.frequently_fillable a g.isOpen_exterior (B.isOpen_complement g b s)
   (p.filling _ e₁) (p.subset_complement subset_union_left e₁ b₁)
   (p.filling _ e₂) (p.subset_complement subset_union_left e₂ b₂) (p.disjoint e₁ e₂ m)
   (q.mono_source ((l.trans inter_subset_left).trans inter_subset_left))
   k u₂ u₁).and_eventually d).exists
 exact B.insert_off g b β s v u.1 (γ α) ⟨r.1, j⟩

lemma MaximalFillablePatch.propagates (p : MaximalFillablePatch V W S P)
    (g : FillingRegions V W S) :
    PropagatesAcrossBranches W P := by
 have b := p.regularPatch.1
 refine ⟨b, p.both g, ?_⟩
 intro χ a e
 obtain ⟨D, u, v, d⟩ := a.exists_connected_patch
 by_cases t : χ 0 ∈ regularSheetLocus W
 · have q := a.regularAt.smoothAt.cont.eventually (p.both g _ t)
   obtain ⟨x, m, h, j⟩ := (frequently_north.and_eventually (e.and q)).exists
   have y := h (openPlane_eq_union.symm ▸ (show x ∈ upperHalfPlane∪lowerHalfPlane from Or.inl m))
   have r := (j (b y)).mpr y
   exact (frequently_thirdPage.and_eventually (q.and d)).mono
     fun _ h => ⟨h.1, (h.2.1 (u.1 (h.2.2 h.1))).mp r⟩
 have q := p.contains_compatible u (p.fillable.union_sheet g a e b t u v d)
 exact (frequently_thirdPage.and_eventually d).mono fun _ h => ⟨h.1, q (h.2 h.1)⟩

namespace GropeFamily
variable {I : Type} {G : GropeFamily I V}

lemma Propagation.fillable_of_collars (j : Propagation G W)
   (h : FillingRegions V W S)
   (p : FinitelyFillable V W S (⋃i, (G i).collar.openCollar)) :
    FinitelyFillable V W S (regularSheetLocus W) := by
 let Q:=⋃i, (G i).collar.openCollar
 have e : RegularPatch W Q := by
    rw[show Q=⋃₀ range (fun i => (G i).collar.openCollar) from (sUnion_range _).symm]
    refine RegularPatch.many ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨j.collars_regular _, j.area _⟩
 obtain ⟨P, w, n⟩ := exists_maximal_fillablePatch e p
 have d := j.eq_regularLocus (MaximalFillablePatch.propagates n h) (fun i => by
    obtain ⟨_, m⟩ := ((G i).collar.outer 1).exists
    exact ⟨_, w (mem_iUnion.mpr ⟨i, m⟩), m⟩)
 rw[←d]
 exact MaximalFillablePatch.fillable n

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {V W Y : Set ComplexPlanePair} {S : Set (Set ComplexPlanePair)}

lemma SimultaneouslyFillable.replace_family
    {I : Type}{x y : I→ComplexPlanePair}
    {P : I→Set ComplexPlanePair}{F : Set ComplexPlanePair}{R : Set I}
    (h : FillingRegions V W S)(l : R.Finite)
    (d : ∀i ∈ R, P i ⊆ regularSheetLocus W ∧ IsPreconnected (P i) ∧ x i ∈ P i ∧ y i ∈ P i)
    (a : InjOn x R)(b : InjOn y R)
    (s : Disjoint (x '' R) (y '' R))
    (z : F.Finite)(t : Disjoint (x '' R) F)(u : Disjoint (y '' R) F)
    (g : SimultaneouslyFillable V W S (x '' R ∪ F)) :
     SimultaneouslyFillable V W S (y '' R ∪ F) := by
 induction R, l using Set.Finite.induction_on generalizing F with
 | empty=> simpa using g
 | @insert i R n l ih=>
    simp only[image_insert_eq] at *
    let m := subset_insert i R
    have e := mem_insert i R
    have dx : x i ∉ x '' R := by
       rintro ⟨_, w, h⟩;exact n (a (m w) e h ▸ w)
    obtain ⟨k, p, c, f⟩ := d _ e
    have q : x i ∉ F := disjoint_left.mp t (mem_insert ..)
    rw[insert_union] at *
    have du := disjoint_insert_left.mp u
    have w : y i ∉ x '' R := fun r => disjoint_left.mp s
        (mem_insert_of_mem _ r) (mem_insert ..)
    have j := g.move (not_or.mpr ⟨dx, q⟩) h ((l.image x).union z) p k c
       (show y i ∈ _ from ⟨f, not_or.mpr ⟨w, du.1⟩⟩)
    rw[←union_insert] at j ⊢
    refine ih (fun i h => d i (m h)) (a.mono m) (b.mono m)
       (s.mono (subset_insert ..) (subset_insert ..))
       (z.insert _) (disjoint_insert_right.mpr ⟨w, t.mono_left (subset_insert ..)⟩)
       (disjoint_insert_right.mpr ⟨?_, du.2⟩) j
    rintro ⟨_, q, h⟩;exact n (b (m q) e h ▸ q)

lemma choose_distinct_avoiding {I X : Type}[Nonempty X] {P : I→Set X}
    {s : Set I}(f : s.Finite)
    (r : ∀i ∈ s, (P i).Infinite)
    {K : Set X}(k : K.Finite) :
    ∃d : I→X, InjOn d s ∧ ∀i ∈ s, d i ∈ P i\K := by
 classical
 induction s, f using Finite.induction_on with
 | empty=>exact ⟨fun _=>Classical.arbitrary X,injOn_empty _,by simp⟩
 | @insert i s n p ih=>
   obtain ⟨u, e, d⟩ := ih (fun j m => r _ (mem_insert_of_mem _ m))
   have w := r i (mem_insert ..)
   obtain ⟨y, t, m⟩ := ((w.sdiff (k.union (p.image u))).nonempty)
   let v := update u i y
   have g : EqOn v u s := fun j q => update_of_ne (fun a : j = i => n (a ▸ q)) ..
   refine ⟨v, ?_, ?_⟩
   · rw [injOn_insert n]
     refine ⟨e.congr g.symm, ?_⟩
     rw[g.image_eq, show v i = y from update_self ..]
     exact (not_or.mp m).2
   rintro j (rfl|p)
   · exact (show v j = y from update_self ..) ▸ ⟨t, (not_or.mp m).1⟩
   exact g p ▸ d _ p

lemma RegularPatch.infinite {P : Set ComplexPlanePair} (a : RegularPatch W P) (m : P.Nonempty) :
    P.Infinite := fun e =>
   let ⟨_, i⟩ := m
   let ⟨_, h, t⟩ := (a.frequently_off_finite e i).exists
   t h

namespace GropeFamily
variable {I : Type} {G : GropeFamily I V}

lemma Propagation.fillable_of_choices (w : Propagation G W)
   (h : FillingRegions V W S)
   (g : ∀ {J : Type}[Finite J], ∀i : J→I, ∃z : J→ComplexPlanePair,
       Injective z ∧ (∀j, z j ∈ (G (i j)).collar.openCollar) ∧ SimultaneouslyFillable V W S (range z)) :
    FinitelyFillable V W S (regularSheetLocus W) := by
 apply w.fillable_of_collars h
 intro F k l
 have : Finite F := k.to_subtype
 choose i r using (fun x: F=>mem_iUnion.mp <| l x.property)
 obtain ⟨z, u, d, b⟩ := g i
 let X (j : F) : Set ComplexPlanePair := (G (i j)).collar.openCollar
 have m(j : F) : RegularPatch W (X j) := ⟨w.collars_regular _, w.area _⟩
 have e := finite_range z
 obtain ⟨q, kq, p⟩ :=
   choose_distinct_avoiding (s := univ) finite_univ (fun j _ => (m j).infinite ⟨_, r j⟩)
    (e.union k)

 have qd : ∀j, q j ∈ X j := fun j => (p j trivial).1
 have qn : ∀j, q j ∉ range z∪F := fun j => (p j trivial).2

 have f : SimultaneouslyFillable V W S (q '' univ ∪ ∅) := by
   refine SimultaneouslyFillable.replace_family (x := z) (P := X) h finite_univ (fun j _ =>
     ⟨(m j).1, (G (i j)).collar.preconnected, d _, qd _⟩)
     u.injOn kq (disjoint_right.mpr ?_) finite_empty (disjoint_empty _) (disjoint_empty _) ?_
   · rintro _ ⟨x, _, rfl⟩
     rw[image_univ]
     exact (not_or.mp (qn _)).1
   rw[image_univ, union_empty];exact b
 have y: (Subtype.val:F→ComplexPlanePair) '' univ ∪ ∅=F:=by simp
 rw[←y]
 exact SimultaneouslyFillable.replace_family (P := X) h finite_univ
   (fun j _ => ⟨(m j).1, (G _).collar.preconnected, qd j, r j⟩)
    kq Subtype.val_injective.injOn (disjoint_left.mpr (by
      rintro _ ⟨x, _, rfl⟩ ⟨y, _, e⟩; exact (not_or.mp (qn _)).2 (e ▸ y.property)))
    finite_empty (disjoint_empty _) (disjoint_empty _) f

lemma exists_disjoint_fillings
    {J : Type}{x : J→ComplexPlanePair}{K : J→Set ComplexPlanePair}
    (d : ∀j, MeridianFilling V W (x j) (K j))
    (a : Pairwise (_root_.Disjoint on K))
    (t : Y ∈ S)
    (e : ∀j, _root_.Disjoint (K j) Y) :
    Injective x ∧ SimultaneouslyFillable V W S (range x) := by
 have n : Injective x := fun i j w => not_not.mp fun b =>
    disjoint_left.mp (a b) (d i).mem (w ▸ (d j).mem)
 let L := Function.extend x K (fun _=>∅)
 have w(j) : L (x j) = K j := n.extend_apply ..
 refine ⟨n, Y, t, L, ?_, ?_, ?_⟩
 · rintro _ ⟨j, rfl⟩; rw[w j];exact d j
 · rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩ b
   change _root_.Disjoint (L (x j)) _
   rw[w j, w l];exact a (mt (congr_arg x) b)
 rintro _ ⟨j, rfl⟩;rw[w j];exact e j

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery
