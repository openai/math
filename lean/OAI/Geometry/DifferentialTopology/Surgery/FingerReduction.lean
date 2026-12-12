import OAI.Geometry.DifferentialTopology.Surgery.FingerIsotopy
import OAI.Geometry.DifferentialTopology.Surgery.SphereRecognition

/-!
Finger moves produce a transverse pair of attaching families with simply connected common exterior.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type} [DecidableEq I] {l p : SphereFrames I M} {D : I→M→Sphere₂}
 {q : Sphere₂→M} {j : I} {G : Type}
section
variable [Fintype I] [CommGroup G] {H : (Time→M)→G}

lemma prod_zpow {T : Type} (a : G) (A : T→ℤ) (K : Finset T) :
    ∏ x ∈ K, a^(A x) = a^(∑ x ∈ K, A x) := by
 classical
 induction K using Finset.induction_on with
 | empty => simp
 | insert _ _ d h=>simp [Finset.prod_insert d,Finset.sum_insert d,h,zpow_add]

omit [CompactSpace M] in
lemma TransverseParallelSphere.prod_zpow_eq_one
    (f : TransverseDualPair l p D) (s : TransverseParallelSphere l p j q)
    (h : PathCharacter (CommonExterior l p) H)
    {g : I→G}
    (a : ∀i x, x ∈ exposedCore l p i→ SignedMeridians (planeCoord ∘ D i) H x (g i)) :
    ∏ i, g i ^ degree (D i ∘ q) = 1 := by
 classical
 let u := CommonExterior l p
 let k := q ∘ sphereParam
 choose Z r using fun i => s.parallelSphere f.sphereSheets (f.thomMap i)
 let A := Finset.univ.biUnion Z
 have m(z) : z ∈ A ↔ k z ∉ u := by
    have eq : k z ∉ u ↔ ∃i, k z ∈ exposedCore l p i :=
      Iff.trans (and_iff_right (s.subset (sphereParam z))).symm
      ((Set.mem_sdiff (k z)).symm.trans ((iff_of_eq (congr_arg (fun B => k z ∈ B)
        (exposedCore_union l p))).trans mem_iUnion))
    simp only [eq, A, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact exists_congr fun i => ((r i).fiber_eq z).symm

 have e (i t) (u : t ∈ Z i) :
     ∀ᶠr in 𝓝[>] (0 : ℝ), H (k ∘ squareLoop t r) = g i ^ (detSign (ambientDeriv ((planeCoord ∘ D i) ∘ k) t) : ℤ) :=
    a i _ (((r i).fiber_eq t).mpr u) rfl ((smoothInverseAt_sphereParam t).smoothAt.compWith (s.smoothAt _))
      ((r i).regular _ u)
 choose! n b using show ∀t ∈ A, ∃l, ∀ᶠr in 𝓝[>] (0 : ℝ), H (k ∘ squareLoop t r) = l from fun t w =>
    let ⟨_, _, m⟩ := Finset.mem_biUnion.mp w
    ⟨_, e _ _ m⟩

 have d : Set.univ.PairwiseDisjoint Z := by
    intro i _ j _ h
    exact Finset.disjoint_left.mpr fun t u v =>
       let ⟨_, m⟩ := (((r i).fiber_eq t).mpr u).1
       let ⟨_, q⟩ := (((r j).fiber_eq t).mpr v).1
       h (f.left.coreMap_apart (m.trans q.symm))
 rw [← prod_meridians_eq_one h ((continuousOn_univ.mp s.homotopicOn.swap.cont).comp
       continuous_sphereParam)
    m ((s.smoothAt south).cont.tendsto.comp tendsto_sphereParam_infty)
    (f.sphereSheets.isOpen_exterior.mem_nhds ⟨s.avoids_south,s.subset _⟩) b, Finset.prod_biUnion (by simpa using d)]
 refine Finset.prod_congr rfl fun i _ => ?_
 rw [(r i).degree_eq_sum, ←prod_zpow]
 exact Finset.prod_congr rfl fun t u =>
     ((e i t u).and (b _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, u⟩))).exists.elim
       fun _ z => z.1.symm.trans z.2

omit [CompactSpace M] in
lemma TransverseDualPair.locally_trivial_at_core (f : TransverseDualPair l p D)
   (h : PathCharacter (CommonExterior l p) H)
   (j : I) :
   ∃x ∈ exposedCore l p j, LocallyTrivial (CommonExterior l p) H x := by
 choose g r using fun i => meridians_constant (f.sphereSheets.isConnected_exposedCore i).isPreconnected
    (fun _ x => f.sphereSheets.normalCoordinate (f.thomMap i) x) f.dim h
 obtain ⟨q, s⟩ := f.sphereSheets.exists_transverseParallelSphere j
 have m := s.prod_zpow_eq_one f h r
 have e(i) : degree (D i ∘ q) = if i = j then 1 else 0 := by
    have t := congr_fun (f.matrix_eq j) i
    rwa[degree_homotopicOn (s.homotopicOn.swap.compWith (f.thomMap i).continuous.continuousOn
          (mapsTo_univ _ univ)),
      ←intersection_eq_degree (f.thomMap i).continuous (continuousOn_univ.mp (f.right.core_injectiveImmersionOn j).cont)]
 rw[Finset.prod_eq_single j (fun i _ v => by simp [e i, v]) (by simp), e, ite_eq_left rfl,
     zpow_one] at m
 exact (f.sphereSheets.isConnected_exposedCore j).nonempty.elim fun x v =>
    ⟨x, v, SignedMeridians.locallyTrivial (f.sphereSheets.normalCoordinate (f.thomMap _) v) (f.dim x) h (m ▸ r j x v)⟩

end

variable [Finite I] [Group G] {H : (Time→M)→G} {P : Set M}

omit [CompactSpace M] in
lemma TransverseDualPair.trivialOnLoops [Nonempty M] (f : TransverseDualPair l p D)
   (a : ExtendsSpheres M 1)(b : ExtendsSpheres ↥(coreExterior l) 2)(c :
       ExtendsSpheres ↥(coreExterior p) 2)
   (cl : IsClosed P)
   (s : (cores l∩P).Finite)(w : (cores p∩P).Finite)
   (h : PathCharacter (CommonExterior l p) H)
   (tone : CommutesAcrossWalls (CommonExterior l p) (coreExterior p\P) (coreExterior l\P) H) :
   TrivialOnLoops H (CommonExterior l p) := by
 have ab : AbelianTransport (CommonExterior l p) H := by
   have j : CoveredComplement (CommonExterior l p) (coreExterior l) (coreExterior l\P) := by
      simpa only [CommonExterior, inter_comm
          (coreExterior p)] using f.sphereSheets.swap.coveredComplement w cl
   constructor
   rintro x _ _ ⟨_, m, e, d, rfl⟩ ⟨_, n, l, r, rfl⟩
   exact tone.commute h (f.sphereSheets.coveredComplement s cl) j m n (e.trans d.symm)
      (l.trans r.symm) (e.trans l.symm)
      (KillsLoops.trivialTransport (killsLoops_iff_fill.mpr c) (m.mono inter_subset_right) (d.trans e.symm))
      (KillsLoops.trivialTransport (killsLoops_iff_fill.mpr b) (n.mono inter_subset_left) (r.trans l.symm))
 obtain ⟨_, _, J, t, z⟩ := ab.exists_abelian_transport (f.sphereSheets.isPathConnected_exterior a) h
 let := Fintype.ofFinite I
 exact fun _ m u => (z m u).mp (f.sphereSheets.trivialOnLoops c t (f.locally_trivial_at_core t) m u)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type}[Finite I][DecidableEq I] {l p : SphereFrames I M} {D : I→M→Sphere₂} {P : Set M}
  {T : Set (Time→M)}

omit [CompactSpace M] in
lemma TransverseDualPair.move_by_fingers
   (a : TransverseDualPair l p D)(m : FingerData (CommonExterior l p) univ (coreExterior p\P)
       (coreExterior l\P) P T) :
   ∃e : M≃ₜM, AmbientIsotopic e Pᶜ ∧
      TransverseDualPair l (castAttachingMaps e p) D ∧ KillsPaths
        (CommonExterior l (castAttachingMaps e p)) T := by
 obtain ⟨_, _, o, _, n⟩ := m.exists_fingerIsotopy
 have k :
     ComplementPair (cores l) (cores p) (CommonExterior l p) (coreExterior p\P)
       (coreExterior l\P) :=
   ⟨by simp[CommonExterior,coreExterior],
    disjoint_left.mpr (fun _ h t => h.1 t),
    disjoint_left.mpr (fun _ h t => h.1 t), a.left.isCompact_cores.isClosed,
    a.right.isCompact_cores.isClosed⟩
 obtain ⟨e, s, r, g⟩ := n.exists_isotopy k
 have suf : (cores l ∪ e '' cores p)ᶜ = CommonExterior l (castAttachingMaps e p) := by
    rw[CommonExterior, ←coreExterior_cast, compl_union, coreExterior, coreExterior, e.image_compl]
 refine ⟨e, s.weaken (fun _ h => (n.windows_subset h).2),
       ⟨a.isotopy s, a.dim,
       fun i j x y => n.transverse s r (subset_iUnion (coreMap l · |> range) i)
         (subset_iUnion (coreMap p · |> range) j)
          ((a.left.core_injectiveImmersionOn i).immersionAt x trivial)
          ((a.right.core_injectiveImmersionOn j).immersionAt y trivial)
          (hasDimension_sphere 3 x) (hasDimension_sphere 3 y) (a.transverse i j x y)⟩,
       suf ▸ n.killsPaths _ g⟩

theorem finger_reduction : FingerReduction := by
 intro M _ _ _ _ I _ _ _ l p D a e r d
 have w := a.sphereSheets
 choose x y using fun i => (w.isConnected_exposedCore i).nonempty
 choose S t q b using fun i =>
    (w.normalCoordinate (a.thomMap i) (y i)).protectedMeridian (a.dim _) (a.right.isOpen_coreExterior.mem_nhds (y i).2)

 let P:=⋃i, S i
 have bp : P ⊆ coreExterior p := iUnion_subset b
 have c : IsClosed P := isClosed_iUnion_of_finite fun i => (q i).compact.isClosed
 have L : (cores l∩P).Finite := (finite_range x).subset (by
   intro z m
   obtain ⟨i, s⟩ := mem_iUnion.mp m.2
   exact ⟨i, (show z = x i from of_not_not
     fun u => ((q i).punctured_subset ⟨s, u⟩).1 m.1).symm⟩)
 have K : (cores p∩P).Finite := finite_empty.subset fun z n => ((bp n.2) n.1).elim

 have g :
     FingerData (CommonExterior l p) univ (coreExterior p\P) (coreExterior l\P) P (range t) := by
    refine ⟨w.dim, w.isOpen_exterior, isOpen_univ, subset_univ _, c,
      fun _ h => ⟨trivial, h.2⟩,
      fun _ h => ⟨trivial, h.2⟩,
      by simpa [CommonExterior,coreExterior,sdiff_eq,compl_inter] using a.left.smoothDimLE.union a.right.smoothDimLE,
      smoothDimLE_iUnion fun i => (q i).dim_le,
      ?_, finite_range _,
      ?_⟩

    · rintro _ _ H h J _ ⟨i, rfl⟩
      exact a.trivialOnLoops e r d c L K h J ((q i).supported.mono inter_subset_left)
         (q i).loop.symm
    rintro _ ⟨i, rfl⟩
    exact (q i).supported.mono (inter_subset_inter_right _ (subset_iUnion _ _))

 obtain ⟨h, j, u, v⟩ := a.move_by_fingers g
 let p₁ := castAttachingMaps h p
 have d₁ : ExtendsSpheres ↥(coreExterior p₁) 2 := by
    unfold p₁
    rw[←coreExterior_cast]
    exact d.homeomorph (h.image _)
 have r₁ : P ⊆ coreExterior p₁ := by
    unfold p₁
    rw[←coreExterior_cast]
    exact fun z n => ⟨z, bp n, j.fixed_off _ (fun m => m n)⟩
 refine ⟨_, j.weaken (subset_univ _), u, killsLoops_iff_fill.mp ?_⟩
 intro G _ H n
 refine u.sphereSheets.trivialOnLoops d₁ n fun i => ?_
 have r₂ : S i ⊆ coreExterior p₁ := (subset_iUnion S i).trans r₁
 have y' : x i ∈ exposedCore l p₁ i := ⟨(y i).1, r₂ (q i).mem⟩
 exact ⟨x i, y', (q i).generates (CommonExterior l p₁)
   (fun _ m => ⟨((q i).punctured_subset m).1, r₂ m.1⟩)
   (u.sphereSheets.normalCoordinate (a.thomMap i) y') n (v H n (t i) (mem_range_self _))⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
