module

public import OAI.DifferentialTopology.Handles.NormalCrossings
public import OAI.DifferentialTopology.Handles.AlgebraicIntersections
public import OAI.DifferentialTopology.Handles.AdditiveContour
public import OAI.DifferentialTopology.Handles.TransverseSquare
public import OAI.DifferentialTopology.Handles.TwoSheetMove

/-! Reducing an abelian holonomy to an abelian target. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

def IsPathTransport.holonomySubgroup (h : IsPathTransport U H) {x : X} (o : x ∈ U) : Subgroup G where
 carrier := transportValues U H x x
 one_mem' := h.one_mem o
 mul_mem' := h.chain
 inv_mem' := h.inv_mem

lemma exists_transport_values {x : X} (w : IsPathConnected U) (o : x ∈ U) :
  ∃ p : X → G,∀ y ∈ U, p y ∈ transportValues U H x y := by
  have q (y : X) :∃ g : G, y ∈ U → g ∈ transportValues U H x y := by
    by_cases n : y ∈ U
    · obtain ⟨r, v⟩ := w.joinedIn _ o _ n
      exact ⟨_, fun _ => ⟨_, ⟨r.continuous, v⟩, r.source, r.target, rfl⟩⟩
    exact ⟨1, fun z => (n z).elim⟩
  choose p n using q
  exact ⟨p, n⟩

def conjugateTransport (H : (timeParameter → X) → G) (p : X → G) (f : timeParameter → X) :=
    p (f 0)*H f* (p (f 1))⁻¹
variable {p : X → G}

lemma IsPathTransport.gauge_transform (h : IsPathTransport U H) : IsPathTransport U
    (conjugateTransport H p) := by
 constructor
 · simp only [conjugateTransport]
   intro x i
   rw[h.const x i, mul_one, mul_inv_cancel]
 intro f j
 unfold conjugateTransport
 dsimp

 simp only[mul_assoc, inv_mul_cancel_left]
 rw [←mul_assoc (H _), h.squareLaw j, mul_assoc]

variable {S : Subgroup G}

lemma IsPathTransport.exists_subgroup_transport (h : IsPathTransport U H)
  (m :∀ {f}, ContinuousInto f U → H f ∈ S) :
  ∃ J : (timeParameter → X) → S, IsPathTransport U J ∧ ∀ {f}, ContinuousInto f U → (J f : G) = H f := by
  classical
  let J (f) : S := if t : H f ∈ S then ⟨H f, t⟩ else 1
  have n {f} (i : ContinuousInto f U) : (J f : G) = H f := by simp [J, m i]
  refine ⟨J, ⟨?_,?_⟩, fun i => n i⟩
  · exact fun _ i => Subtype.ext ((n (.const i)).trans (h.const _ i))
  intro p q
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul]
  convert h.squareLaw q using 1

  all_goals
    congr 1 <;> apply n
    <;> exact ⟨q.continuous.comp (by fun_prop), fun _ => q.mapsInto _⟩

lemma AbelianHolonomy.exists_abelian_transport (a : IsPathConnected U)
  (h : IsPathTransport U H) (w : AbelianHolonomy U H) :
 ∃ D : Type, ∃ _ : CommGroup D, ∃ J : (timeParameter → X) → D,
   IsPathTransport U J ∧ ∀ {f}, ContinuousInto f U → f 0 = f 1 → (J f = 1 ↔ H f = 1) := by
 obtain ⟨x, i⟩ := a.nonempty
 let S := h.holonomySubgroup i
 let : CommGroup S := { (inferInstance : Group S) with
     mul_comm := fun n m => Subtype.ext ((w.commute n.2 m.2).eq)}
 obtain ⟨q, j⟩ := exists_transport_values (H := H) a i
 obtain ⟨J, k, p⟩ := (h.gauge_transform (p := q)).exists_subgroup_transport (S := S) (fun {_} l =>
     h.chain (h.chain (j _ (l.mapsInto _)) l.leads) (h.inv_mem (j _ (l.mapsInto _))))
 refine ⟨S, inferInstance, J, k,?_⟩
 intro f l e
 rw[Subtype.ext_iff, p l]
 simp [conjugateTransport, e]

end DifferentialTopology.Handles

end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type} [DecidableEq I] {l p : FramedTwoSpheres I M} {D : I → M → twoSphere}
 {q : twoSphere → M} {j : I} {G : Type}
section
variable [Fintype I] [CommGroup G] {H : (timeParameter → M) → G}

lemma prod_zpow_eq_zpow_sum {T : Type} (a : G) (A : T → ℤ) (K : Finset T) :
    ∏ x ∈ K, a^(A x) = a^(∑ x ∈ K, A x) := by
 classical
 induction K using Finset.induction_on with
 | empty => simp
 | insert _ _ d h => simp [Finset.prod_insert d, Finset.sum_insert d, h, zpow_add]

omit [CompactSpace M] in
lemma ParallelSphere.meridian_degree_relation
    (f : AlgebraicallyDual l p D) (s : ParallelSphere l p j q)
    (h : IsPathTransport (CommonExterior l p) H)
    {g : I → G}
    (a :∀ i x, x ∈ puncturedCore l p i → LocalMeridianValue (stereographicCoords ∘ D i) H x (g i)) :
    ∏ i, g i ^ degree (D i ∘ q) = 1 := by
 classical
 let u := CommonExterior l p
 let k := q ∘ sphereParam
 choose Z r using fun i => s.exists_meridian_test f.dualExteriors_of_algebraicallyDual (f.normalCollapse i)
 let A := Finset.univ.biUnion Z
 have m (z) : z ∈ A ↔ k z ∉ u := by
    have eq : k z ∉ u ↔ ∃ i, k z ∈ puncturedCore l p i := Iff.trans (and_iff_right (s.inExterior (sphereParam z))).symm
      ((Set.mem_sdiff (k z)).symm.trans ((iff_of_eq (congr_arg (fun B => k z ∈ B)
        (puncturedCore_union l p))).trans mem_iUnion))
    simp only [eq, A, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact exists_congr fun i => ((r i).mapsToExterior z).symm

 have e (i t) (u : t ∈ Z i) :
     ∀ᶠr in 𝓝[>] (0:ℝ), H (k ∘ localSquareLoop t r)= g i ^ (detSign (differential ((stereographicCoords ∘ D i) ∘ k) t):ℤ):=
    a i _ (((r i).mapsToExterior t).mpr u) rfl ((inverseGerms_sphereParam t).smoothAt.thenComp (s.smoothAt _))
      ((r i).regularAtPreimages _ u)
 choose! n b using show ∀t∈A,∃l,∀ᶠr in 𝓝[>] (0:ℝ), H (k ∘ localSquareLoop t r)=l from fun t w=>
    let ⟨_, _, m⟩ := Finset.mem_biUnion.mp w
    ⟨_, e _ _ m⟩

 have d : Set.univ.PairwiseDisjoint Z := by
    intro i _ j _ h
    exact Finset.disjoint_left.mpr fun t u v =>
       let ⟨_, m⟩ := (((r i).mapsToExterior t).mpr u).1
       let ⟨_, q⟩ := (((r j).mapsToExterior t).mpr v).1
       h (f.leftAdmissible.coreIndex_eq (m.trans q.symm))
 rw [← prod_meridian_eq_one h ((continuousOn_univ.mp s.homotopic.swap.cont).comp continuous_sphereParam)
    m ((s.smoothAt south).continuousAt.tendsto.comp tendsto_sphereParam_south)
    (f.dualExteriors_of_algebraicallyDual.isOpen_commonExterior.mem_nhds ⟨s.poleOutside, s.inExterior _⟩) b, Finset.prod_biUnion (by simpa using d)]
 refine Finset.prod_congr rfl fun i _ =>?_
 rw [(r i).degree_eq,←prod_zpow_eq_zpow_sum]
 exact Finset.prod_congr rfl fun t u =>
     ((e i t u).and (b _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, u⟩))).exists.elim
       fun _ z => z.1.symm.trans z.2

omit [CompactSpace M] in
lemma AlgebraicallyDual.exists_point_of_trivial_holonomy (f : AlgebraicallyDual l p D)
   (h : IsPathTransport (CommonExterior l p) H)
   (j : I) :
   ∃ x ∈ puncturedCore l p j, LocallyTrivialHolonomy (CommonExterior l p) H x := by
 choose g r using fun i => exists_common_value (f.dualExteriors_of_algebraicallyDual.isConnected_puncturedCore i).isPreconnected
    (fun _ x => f.dualExteriors_of_algebraicallyDual.normalCollapse_definingSubmersion (f.normalCollapse i) x) f.dimension h
 obtain ⟨q, s⟩ := f.dualExteriors_of_algebraicallyDual.exists_parallelSphere j
 have m := s.meridian_degree_relation f h r
 have e (i) : degree (D i ∘ q) = if i = j then 1 else 0 := by
    have t := congr_fun (f.basisMatrix j) i
    rwa[degree_homotopicOn (s.homotopic.swap.join (f.normalCollapse i).continuous.continuousOn (mapsTo_univ _ univ)),
      ←degreeHom_sphereClass (f.normalCollapse i).continuous (continuousOn_univ.mp (f.rightAdmissible.core_embeddingOn j).cont)]
 rw[Finset.prod_eq_single j (fun i _ v => by simp [e i, v]) (by simp), e, ite_eq_left rfl, zpow_one] at m
 exact (f.dualExteriors_of_algebraicallyDual.isConnected_puncturedCore j).nonempty.elim fun x v =>
    ⟨x, v, LocalMeridianValue.locallyTrivialHolonomy (f.dualExteriors_of_algebraicallyDual.normalCollapse_definingSubmersion (f.normalCollapse _) v) (f.dimension x) h (m ▸ r j x v)⟩

end

variable [Finite I] [Group G] {H : (timeParameter → M) → G} {P : Set M}
omit [CompactSpace M] in
lemma AlgebraicallyDual.trivial_holonomy_commonExterior [Nonempty M] (f : AlgebraicallyDual l p D)
   (a : SphereExtensionProperty M 1) (b : SphereExtensionProperty ↥(openExterior l) 2) (c : SphereExtensionProperty ↥(openExterior p) 2)
   (cl : IsClosed P)
   (s : (coreImages l ∩ P).Finite) (w : (coreImages p ∩ P).Finite)
   (h : IsPathTransport (CommonExterior l p) H)
   (tone : PatchCommutation (CommonExterior l p) (openExterior p\P) (openExterior l\P) H) :
   TrivialHolonomyOn H (CommonExterior l p) := by
 have ab : AbelianHolonomy (CommonExterior l p) H := by
   have j : CoveredByPatches (CommonExterior l p) (openExterior l) (openExterior l\P) := by
      simpa only [CommonExterior, inter_comm (openExterior p)] using f.dualExteriors_of_algebraicallyDual.swap.coveredByPatches w cl
   constructor
   rintro x _ _ ⟨_, m, e, d, rfl⟩ ⟨_, n, l, r, rfl⟩
   exact tone.commute_of_patch_relations h (f.dualExteriors_of_algebraicallyDual.coveredByPatches s cl) j m n (e.trans d.symm)
      (l.trans r.symm) (e.trans l.symm)
      (InessentialIn.trivialTransport (inessential_iff_fill.mpr c) (m.mono inter_subset_right) (d.trans e.symm))
      (InessentialIn.trivialTransport (inessential_iff_fill.mpr b) (n.mono inter_subset_left) (r.trans l.symm))
 obtain ⟨_, _, J, t, z⟩ := ab.exists_abelian_transport (f.dualExteriors_of_algebraicallyDual.isPathConnected_commonExterior a) h
 let := Fintype.ofFinite I
 exact fun _ m u => (z m u).mp (f.dualExteriors_of_algebraicallyDual.inessential c t (f.exists_point_of_trivial_holonomy t) m u)

end DifferentialTopology.Handles
end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type}[Finite I][DecidableEq I] {l p : FramedTwoSpheres I M} {D : I → M → twoSphere} {P : Set M} {T : Set (timeParameter → M)}

omit [CompactSpace M] in
lemma AlgebraicallyDual.exists_simply_connected_exterior
   (a : AlgebraicallyDual l p D) (m : FingerDomain (CommonExterior l p) univ (openExterior p\P) (openExterior l\P) P T) :
   ∃e:M≃ₜM,IsAmbientIsotopyEnd e Pᶜ ∧
      AlgebraicallyDual l (mapAttachingFamily e p) D ∧ AllTransportsTrivialOn (CommonExterior l (mapAttachingFamily e p)) T := by
 obtain ⟨_, _, o, _, n⟩ := m.exists_finite_finger_moves
 have k : TwoSheetExterior (coreImages l) (coreImages p) (CommonExterior l p) (openExterior p\P) (openExterior l\P) :=
   ⟨by simp[CommonExterior, openExterior],
    disjoint_left.mpr (fun _ h t => h.1 t),
    disjoint_left.mpr (fun _ h t => h.1 t), a.leftAdmissible.isCompact_coreImages.isClosed,
    a.rightAdmissible.isCompact_coreImages.isClosed⟩
 obtain ⟨e, s, r, g⟩ := n.exists_simultaneous_displacement k
 have suf : (coreImages l ∪ e '' coreImages p)ᶜ = CommonExterior l (mapAttachingFamily e p) := by
    rw[CommonExterior,←openExterior_cast, compl_union, openExterior, openExterior, e.image_compl]
 refine ⟨e, s.weaken (fun _ h => (n.neighborhoods_subset h).2),
       ⟨a.transport_isotopy s, a.dimension,
       fun i j x y => n.transverse_after_displacement s r (subset_iUnion (coreSphere l · |> range) i)
         (subset_iUnion (coreSphere p · |> range) j)
          ((a.leftAdmissible.core_embeddingOn i).immersionAt x trivial)
          ((a.rightAdmissible.core_embeddingOn j).immersionAt y trivial)
          (height_euclideanSphere 3 x) (height_euclideanSphere 3 y) (a.transverse i j x y)⟩,
       suf ▸ n.implications _ g⟩

theorem finger_move_principle : FingerMovePrinciple := by
 intro M _ _ _ _ I _ _ _ l p D a e r d
 have w := a.dualExteriors_of_algebraicallyDual
 choose x y using fun i => (w.isConnected_puncturedCore i).nonempty
 choose S t q b using fun i =>
    (w.normalCollapse_definingSubmersion (a.normalCollapse i) (y i)).exists_transverse_square (a.dimension _) (a.rightAdmissible.isOpen_openExterior.mem_nhds (y i).2)

 let P :=⋃i, S i
 have bp : P ⊆ openExterior p := iUnion_subset b
 have c : IsClosed P := isClosed_iUnion_of_finite fun i => (q i).compact.isClosed
 have L : (coreImages l ∩ P).Finite := (finite_range x).subset (by
   intro z m
   obtain ⟨i, s⟩ := mem_iUnion.mp m.2
   exact ⟨i, (show z = x i from of_not_not
     fun u => ((q i).puncturedSubset ⟨s, u⟩).1 m.1).symm⟩)
 have K : (coreImages p ∩ P).Finite := finite_empty.subset fun z n => ((bp n.2) n.1).elim

 have g : FingerDomain (CommonExterior l p) univ (openExterior p\P) (openExterior l\P) P (range t) := by
    refine ⟨w.dimension, w.isOpen_commonExterior, isOpen_univ, subset_univ _, c,
      fun _ h => ⟨trivial, h.2⟩,
      fun _ h => ⟨trivial, h.2⟩,
      by simpa [CommonExterior, openExterior, sdiff_eq, compl_inter] using a.leftAdmissible.parametrizedDimension.union a.rightAdmissible.parametrizedDimension,
      countablyParametrized_iUnion fun i => (q i).dimensionBound,
      ?_, finite_range _,
      ?_⟩

    · rintro _ _ H h J _ ⟨i, rfl⟩
      exact a.trivial_holonomy_commonExterior e r d c L K h J ((q i).continuousInto.mono inter_subset_left)
         (q i).loop.symm
    rintro _ ⟨i, rfl⟩
    exact (q i).continuousInto.mono (inter_subset_inter_right _ (subset_iUnion _ _))

 obtain ⟨h, j, u, v⟩ := a.exists_simply_connected_exterior g
 let p₁ := mapAttachingFamily h p
 have d₁ : SphereExtensionProperty ↥(openExterior p₁) 2 := by
    unfold p₁
    rw[←openExterior_cast]
    exact d.of_homeomorph (h.image _)
 have r₁ : P ⊆ openExterior p₁ := by
    unfold p₁
    rw[←openExterior_cast]
    exact fun z n => ⟨z, bp n, j.fixed_outside _ (fun m => m n)⟩
 refine ⟨_, j.weaken (subset_univ _), u, inessential_iff_fill.mp ?_⟩
 intro G _ H n
 refine u.dualExteriors_of_algebraicallyDual.inessential d₁ n fun i =>?_
 have r₂ : S i ⊆ openExterior p₁ := (subset_iUnion S i).trans r₁
 have y': x i ∈ puncturedCore l p₁ i := ⟨(y i).1, r₂ (q i).containsCenter⟩
 exact ⟨x i, y', (q i).transportRelation (CommonExterior l p₁)
   (fun _ m => ⟨((q i).puncturedSubset m).1, r₂ m.1⟩)
   (u.dualExteriors_of_algebraicallyDual.normalCollapse_definingSubmersion (a.normalCollapse i) y') n (v H n (t i) (mem_range_self _))⟩

end DifferentialTopology.Handles

end

end

end OAI
