module

public import OAI.DifferentialTopology.Handles.MaximalFamily

/-! Propagation of meridian supports near a junction of three sheets. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def horizontalPlane : Set complexTwoSpace := {z|z.2 = 0}
def upperHalfPlane : Set complexTwoSpace := {z|z.2 = 0 ∧ 0<z.1.im}
def lowerHalfPlane : Set complexTwoSpace := {z|z.2 = 0 ∧ z.1.im<0}

lemma linear_im_fst : IsLinearMap ℝ (fun z : complexTwoSpace => z.1.im) :=
    ⟨fun _ _ => by simp, fun _ _ => by simp⟩
lemma horizontalPlane_straight : Convex ℝ horizontalPlane := by
  intro x (m : x.2 = 0) y (p : y.2 = 0) a b _ _ _
  simp [horizontalPlane, m, p]
lemma north_straight : Convex ℝ upperHalfPlane :=
    horizontalPlane_straight.inter (convex_halfSpace_gt linear_im_fst 0)
lemma south_straight : Convex ℝ lowerHalfPlane :=
    horizontalPlane_straight.inter (convex_halfSpace_lt linear_im_fst 0)
lemma third_straight : Convex ℝ transverseHalfPlane := by
  intro x mx y my a b p q u
  obtain ⟨j, l, i⟩ := mx
  obtain ⟨t, w, h⟩ := my
  refine ⟨by simp [j, t], by simp[l, w],?_⟩
  simp only [Prod.snd_add, Prod.smul_snd, Complex.add_re, Complex.smul_re, smul_eq_mul]
  rcases p.eq_or_lt with v|v
  · nlinarith
  exact add_pos_of_pos_of_nonneg (mul_pos v i) (mul_nonneg q h.le)

lemma first_ns : offAxisSheet = upperHalfPlane ∪ lowerHalfPlane := by
 ext z; simp [offAxisSheet, upperHalfPlane, lowerHalfPlane,←and_or_left]; intro; exact ne_comm

lemma frequently_mem_upperSheet:∃ᶠz in 𝓝 0,z∈upperHalfPlane :=by
 let L (r : ℝ) : complexTwoSpace := (toComplex 0 r, 0)
 have c : SmoothAt L 0 := by unfold L; fun_prop
 have e : L 0 = 0 := Prod.ext (by simp[L]) rfl
 rw [←e]
 exact (c.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).frequently
    ((show ∀ᶠr in 𝓝[>]0, L r∈upperHalfPlane from Eventually.mono (show ∀ᶠr in 𝓝[>]0, (0:ℝ)<r from self_mem_nhdsWithin) (
       fun _ t => ⟨rfl, t⟩)).frequently)

lemma frequently_mem_lowerSheet:∃ᶠz in 𝓝 0,z∈lowerHalfPlane :=by
 simpa [neg_zero] using ((continuous_neg.continuousAt (x := (0 : complexTwoSpace))).frequently
   (frequently_mem_upperSheet.mono fun z w => (show -z ∈ lowerHalfPlane from ⟨by simp [w.1], by simp[w.2]⟩)))

variable {W V D P L : Set complexTwoSpace} {χ : ambientSelfMap}

/-- A connected patch of the third sheet near the junction. -/
lemma HasJunctionModel.exists_connected_thirdSheet (a : HasJunctionModel W χ) :
    ∃D,RegularSheetGerm W D ∧ IsPreconnected D ∧ (∀ᶠz in 𝓝 0,z∈transverseHalfPlane→χ z∈D):=by
 obtain ⟨r, p, h⟩ := Metric.mem_nhds_iff.mp (a.modelsJunction.and (a.chart.near.and a.transfer_boundaryModel))
 let B := ball (0 : complexTwoSpace) r
 let D := χ '' (B ∩ transverseHalfPlane)
 have s : D ⊆ regularLocus W := image_subset_iff.mpr fun _ t => (h t.1).2.2 t.2
 refine ⟨D, ⟨s,?_⟩,
    ((convex_ball _ _).inter third_straight).isPreconnected.image _
     (fun _ j => (h j.1).2.1.smoothAt.continuousAt.continuousWithinAt),
    (isOpen_ball.eventually_mem (mem_ball_self p)).mono fun _ m n => mem_image_of_mem _
       (show _ ∈ B ∩ transverseHalfPlane from ⟨m, n⟩)⟩
 rintro _ ⟨x, m, rfl⟩
 have q : x.2 ≠ 0 := fun k => m.2.2.2.ne' (congr_arg Complex.re k)
 filter_upwards[(h m.1).2.1.image_mem_nhds
     (inter_mem (isOpen_ball.mem_nhds m.1) (continuousAt_snd.eventually_ne q))]
 rintro _ ⟨z, ⟨i, t⟩, rfl⟩
 exact ⟨fun u => mem_image_of_mem _ (show z ∈ B ∩ transverseHalfPlane from ⟨i, ((h i).1.mp u).resolve_left t⟩),
     fun j => regularLocus_sub (s j)⟩

structure SheetJunction (χ : ambientSelfMap) (W L : Set complexTwoSpace)
    (x y : complexTwoSpace) : Prop where
 first_mem:x∈L
 second_mem:y∈L
 center_mem:χ 0∈L
 sheets :
    ∀A, IsOpen A→L⊆A→HasTrivialMeridian A W x→HasTrivialMeridian A W y→
        ∀ᶠz in 𝓝 0, z∈offAxisSheet→ HasTrivialMeridian A W (χ z)

/-- Linking two regular points through the junction before extending the meridian supports. -/
lemma HasJunctionModel.exists_link
   (a : HasJunctionModel W χ)
   (g : L ∈ 𝓝 (χ 0))
   (c:∀ᶠz in 𝓝 0, z∈offAxisSheet→χ z∈P):
    ∃ K ⊆ L ∩ W, IsCompact K ∧ ∃ x ∈ P,∃ y ∈ P, x ≠ y ∧ SheetJunction χ W K x y := by
 obtain ⟨N, n, i⟩ := a.chart.toImmersionAt.inj
 obtain ⟨r, p, h⟩ := nhds_basis_closedBall.mem_iff.mp
   (a.modelsJunction.and (a.chart.near.and (a.first.and (c.and
      (inter_mem n (a.chart.smoothAt.continuousAt.eventually (p:=fun x=>x∈L) g))))))
 let B := closedBall (0 : complexTwoSpace) r
 let K := χ '' (B ∩ horizontalPlane)
 have j : horizontalPlane ⊆ junctionModel := subset_union_left
 have s : K ⊆ L ∩ W := image_subset_iff.mpr fun _ t =>
   ⟨(h t.1).2.2.2.2.2, (h t.1).1.mpr (j t.2)⟩
 have d : IsClosed horizontalPlane := isClosed_eq continuous_snd continuous_const
 have u : ContinuousOn χ B := fun _ t => (h t).2.1.smoothAt.continuousAt.continuousWithinAt
 have e : IsCompact K := ((isCompact_closedBall ..).inter_right d).image_of_continuousOn (u.mono inter_subset_left)
 obtain ⟨x,l,t⟩:=(frequently_mem_upperSheet.and_eventually (show ∀ᶠz in 𝓝 0,z∈B from closedBall_mem_nhds _ p)).exists
 obtain ⟨y,m,v⟩:=(frequently_mem_lowerSheet.and_eventually (show ∀ᶠz in 𝓝 0,z∈B from closedBall_mem_nhds _ p)).exists
 have w : upperHalfPlane ⊆ offAxisSheet := first_ns.symm ▸ subset_union_left
 have f : lowerHalfPlane ⊆ offAxisSheet := first_ns.symm ▸ subset_union_right
 have z : offAxisSheet ⊆ horizontalPlane := fun _ i => i.1
 refine ⟨_, s, e, _, (h t).2.2.2.1 (w l), _, (h v).2.2.2.1 (f m),
    (fun hxy => l.2.not_gt ((i (h t).2.2.2.2.1 (h v).2.2.2.2.1 hxy) ▸ m.2)),
    ⟨_, ⟨t, z (w l)⟩, rfl⟩, ⟨_, ⟨v, z (f m)⟩, rfl⟩, ⟨_, ⟨mem_closedBall_self p.le, rfl⟩, rfl⟩,?_⟩
 intro A o b g y'
 have seed {R : Set complexTwoSpace} {y} (q : R ⊆ offAxisSheet) (r : Convex ℝ R) (k : y ∈ B ∩ R) (h': HasTrivialMeridian A W (χ y)) :
   ∀ z ∈ B ∩ R, HasTrivialMeridian A W (χ z) := fun _ u' =>
   h'.propagate_connected o (((convex_closedBall _ _).inter r).isPreconnected.image χ (u.mono inter_subset_left))
    (image_subset_iff.mpr fun _ h1 =>
      ⟨b ⟨_, ⟨h1.1, z (q h1.2)⟩, rfl⟩, (h h1.1).2.2.1 (q h1.2)⟩)
    ⟨_, k, rfl⟩ _ ⟨_, u', rfl⟩
 filter_upwards[closedBall_mem_nhds (0 : complexTwoSpace) p] with _ u k
 exact Or.elim (first_ns ▸ k : _ ∈ upperHalfPlane ∪ lowerHalfPlane) (fun n => seed w north_straight ⟨t, l⟩ g _ ⟨u, n⟩)
    (fun n => seed f south_straight ⟨v, m⟩ y' _ ⟨u, n⟩)

variable {x y : complexTwoSpace} {A K H : Set complexTwoSpace}

lemma SheetJunction.frequently_supported_thirdSheet
   (l : SheetJunction χ W L x y)
   (a : HasJunctionModel W χ)
   (s : IsOpen (V\W))
   (o : IsOpen A)
   (g : MeridianSupport V W x K) (k : K ⊆ A)
   (b : MeridianSupport V W y H) (m : H ⊆ A) (d : Disjoint K H)
   (w : HasInessentialNeighborhood V L) (r : IsCompact L) (u : L ⊆ A) (v : L ⊆ W) :
    ∃ᶠz in 𝓝 0, z∈transverseHalfPlane ∧ HasMeridianSupportIn V W A (χ z):=by
 have h : IsPreconnected ((L ∪ K) ∩ H) := by
    rw[union_inter_distrib_right, d.inter_eq, union_empty]
    exact (subsingleton_singleton.anti (fun _ i => b.intersectionSubset ⟨i.2, v i.1⟩)).isPreconnected
 have t : HasInessentialNeighborhood V ((L ∪ K) ∪ H) :=
    (g.union_inessential v r w).union (r.union g.compact) b.compact h b.inessentialNeighborhood
 obtain ⟨U, j, i, n, e, q⟩ := t.local o (union_subset (union_subset u k) m)
 have h' := l.sheets U i ((subset_union_left.trans subset_union_left).trans n)
    (g.trivialMeridian i ((subset_union_right.trans subset_union_left).trans n)) (b.trivialMeridian i (subset_union_right.trans n))
 have k' := a.pass (i.mem_nhds <| n <| Or.inl <| Or.inl l.center_mem) (small_proper s i e) h'
 refine (frequently_mem_thirdSheet.and_eventually k').mono ?_
 intro z r
 obtain ⟨_, m, b⟩ := (r.2 r.1).exists_meridianSupport e i (small_proper s i e) q
 exact ⟨r.1, _, m.trans j, b⟩

variable {S : Set (Set complexTwoSpace)}

lemma HasFiniteDisjointSupports.extend_support_thirdSheet
    (g : SupportConditions V W S)
    (a : HasJunctionModel W χ)
    (e:∀ᶠz in 𝓝 0,z∈offAxisSheet→χ z∈P)
    (p : HasFiniteDisjointSupports V W S P) (b : P ⊆ regularLocus W)
    (t : χ 0 ∉ regularLocus W)
    (u : RegularSheetGerm W D) (v : IsPreconnected D)
    (d:∀ᶠz in 𝓝 0,z∈transverseHalfPlane→χ z∈D):
    HasFiniteDisjointSupports V W S (P ∪ D) := by
 apply p.union_of_insert
 intro z r F s i j c
 have h : χ 0 ∉ F := fun y => t ((union_subset b u.1) (i y))
 have h1 : χ 0 ∈ W := a.modelsJunction.self_of_nhds.mpr <| Or.inl rfl
 obtain ⟨N, n, q⟩ := exists_inessential_neighborhood (g.ambientOpen.mem_nhds (g.contained h1))
 obtain ⟨K, l, k, x, w, y, y', m, L⟩ := a.exists_link (inter_mem n (s.isClosed.isOpen_compl.mem_nhds h)) e
 have b₁ : x ∉ F := (l L.first_mem).1.2
 have b₂ : y ∉ F := (l L.second_mem).1.2

 obtain ⟨Y, b, T, p⟩ := c {x, y} (toFinite _) (insert_subset w (singleton_subset_iff.mpr y'))
 have B := p.sub (show F ⊆ F ∪ {x, y} from subset_union_left)
 let G := supportComplement V Y T F
 have e₁ : x ∈ F ∪ {x, y} := Or.inr (Or.inl rfl)
 have e₂ : y ∈ F ∪ {x, y} := Or.inr (Or.inr rfl)
 have u₁ : K ⊆ W := l.trans inter_subset_right

 have u₂ : K ⊆ G := fun _ h => B.segment_disjoint g b ⟨u₁ h, (l h).1.2⟩

 obtain ⟨h, ⟨α, β⟩, γ⟩ := ((L.frequently_supported_thirdSheet a g.exteriorOpen (B.isOpen_complement g b s)
   (p.supports _ e₁) (p.subset_complement subset_union_left e₁ b₁)
   (p.supports _ e₂) (p.subset_complement subset_union_left e₂ b₂) (p.disjoint e₁ e₂ m)
   (q.smaller ((l.trans inter_subset_left).trans inter_subset_left))
   k u₂ u₁).and_eventually d).exists
 exact B.insert_along_sheet g b β s v u.1 (γ α) ⟨r.1, j⟩

lemma MaximalMeridianSupport.propagates (p : MaximalMeridianSupport V W S P)
    (g : SupportConditions V W S) :
    PropagatesOnSheets W P := by
 have b := p.regularSheetGerm.1
 refine ⟨b, p.locally_constant_on_regularLocus g,?_⟩
 intro χ a e
 obtain ⟨D, u, v, d⟩ := a.exists_connected_thirdSheet
 by_cases t : χ 0 ∈ regularLocus W
 · have q := a.chart.smoothAt.continuousAt.eventually (p.locally_constant_on_regularLocus g _ t)
   obtain ⟨x, m, h, j⟩ := (frequently_mem_upperSheet.and_eventually (e.and q)).exists
   have y := h (first_ns.symm ▸ (show x ∈ upperHalfPlane ∪ lowerHalfPlane from Or.inl m))
   have r := (j (b y)).mpr y
   exact (frequently_mem_thirdSheet.and_eventually (q.and d)).mono
     fun _ h => ⟨h.1, (h.2.1 (u.1 (h.2.2 h.1))).mp r⟩
 have q := p.subset_of_enlargeable u (p.hasFiniteDisjointSupports.extend_support_thirdSheet g a e b t u v d)
 exact (frequently_mem_thirdSheet.and_eventually d).mono fun _ h => ⟨h.1, q (h.2 h.1)⟩

namespace TowerFamily
variable {I : Type} {G : TowerFamily I V}
lemma CapCondition.regularLocus_hasFiniteDisjointSupports (j : CapCondition G W)
   (h : SupportConditions V W S)
   (p : HasFiniteDisjointSupports V W S (⋃i, (G i).collar.interiorSupport)) :
    HasFiniteDisjointSupports V W S (Handles.regularLocus W) := by
 let Q :=⋃i, (G i).collar.interiorSupport
 have e : RegularSheetGerm W Q := by
    rw[show Q =⋃₀ range (fun i => (G i).collar.interiorSupport) from (sUnion_range _).symm]
    refine RegularSheetGerm.sUnion ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨j.collar_subset_regularLocus _, j.area _⟩
 obtain ⟨P, w, n⟩ := exists_maximal_meridian_support e p
 have d := j.reach (MaximalMeridianSupport.propagates n h) (fun i => by
    obtain ⟨_, m⟩ := ((G i).collar.outer 1).exists
    exact ⟨_, w (mem_iUnion.mpr ⟨i, m⟩), m⟩)
 rw[←d]
 exact MaximalMeridianSupport.hasFiniteDisjointSupports n

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
