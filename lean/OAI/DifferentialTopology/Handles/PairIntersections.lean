module

public import OAI.DifferentialTopology.Handles.HomologyCoverage
public import OAI.DifferentialTopology.Handles.IntersectionSigns

/-! Pairing intersection points of opposite sign. -/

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

variable {I : Type} [Finite I] [DecidableEq I] {i j : I}
 {l p : FramedTwoSpheres I M} {D : I → M → twoSphere}

structure FramedDualData (l p : FramedTwoSpheres I M) (D : I → M → twoSphere) : Prop where
 leftAdmissible : AdmissibleAttachingMaps l
 rightAdmissible : AdmissibleAttachingMaps p
 normalCollapse : ∀ i, NormalCollapse l i (D i)
 basisMatrix : ∀ j, intersectionMatrix D p j = basisVector j

structure AlgebraicallyDual (l p : FramedTwoSpheres I M) (D : I → M → twoSphere)
    : Prop extends FramedDualData l p D where
 dimension : HasDimension M 4
 transverse : ∀ i j x y, coreSphere l i x = coreSphere p j y → TransverseAt (coreSphere l i) (coreSphere p j) x y

def RegularAtNorth (f : twoSphere → twoSphere) :=
  Continuous f ∧ ∀ x, f x=north→LocalDiffeoAt f x

lemma RegularAtNorth.exists_localDiffeo_preimages {f : twoSphere → twoSphere}
    (a : RegularAtNorth f) : ∃ K, LocalDiffeoAlong f K := by
 classical
 have h := isCompact_univ.finite_of_locally_unique (p := fun x => f x = north) (by
    intro x _
    rw [nhdsWithin_univ]
    by_cases v : f x = north
    · obtain ⟨b, m⟩ := (a.2 x v).inverseGerms
      exact m.leftInverseNear.mono fun z h w => h.symm.trans ((congr_arg b (w.trans v.symm)).trans m.leftInverse_apply)
    exact (a.1.continuousAt.eventually (eventually_ne_nhds v)).mono fun _ d e => (d e).elim)
 refine ⟨h.toFinset, a.1, fun z w => a.2 _ (by simpa using w), fun x => by simp⟩

omit [CompactSpace M] [Finite I] in
lemma AlgebraicallyDual.regular_preimages_of_duality (a : AlgebraicallyDual l p D) (i j : I) :
    ∃ K, LocalDiffeoAlong (D i ∘ coreSphere p j) K :=
  RegularAtNorth.exists_localDiffeo_preimages ⟨(a.normalCollapse i).continuous.comp
     (continuousOn_univ.mp (a.rightAdmissible.core_embeddingOn j).cont),
   fun _ w => let ⟨_, r⟩ := ((a.normalCollapse i).polePreimage _).mp w
              (a.normalCollapse i).localDiffeoAt a.leftAdmissible (a.transverse _ _ _ _ r).swap⟩

def positivePreimages (f : twoSphere → twoSphere) (K : Finset twoSphere) : Finset twoSphere :=
    K.filter (fun x => localSign f x = 1)
def negativePreimages (f : twoSphere → twoSphere) (K : Finset twoSphere) : Finset twoSphere :=
    K.filter (fun x => localSign f x ≠ 1)

lemma LocalDiffeoAlong.degree_eq_signed_card
    {f : twoSphere → twoSphere} {K : Finset twoSphere}
    (m : LocalDiffeoAlong f K) :
    degree f = (positivePreimages f K).card - (negativePreimages f K).card := by
 rw [m.degree_eq_sum_localSigns,← Finset.sum_filter_add_sum_filter_not K (fun x => localSign f x = 1),
     Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (by
       intro _ t; simp [(Finset.mem_filter.mp t).2]),
     Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) (s₂ := K.filter (fun x => ¬localSign f x = 1))
       (by intro _ t; simp [(Int.units_eq_one_or _).resolve_left (Finset.mem_filter.mp t).2])]
 simp [positivePreimages, negativePreimages, sub_eq_add_neg]

abbrev diagonalIndex (i j : I) := {_x : Unit // i = j}

omit [CompactSpace M] [Finite I] in
lemma AlgebraicallyDual.pair_opposite_signs (a : AlgebraicallyDual l p D) (i j : I) :
    ∃ K, LocalDiffeoAlong (D i ∘ coreSphere p j) K ∧
     Nonempty ((diagonalIndex i j ⊕ ↥(negativePreimages (D i ∘ coreSphere p j) K)) ≃
               ↥(positivePreimages (D i ∘ coreSphere p j) K)) := by
 classical
 obtain ⟨K, h⟩ := a.regular_preimages_of_duality i j

 refine ⟨_, h, ⟨Fintype.equivOfCardEq ?_⟩⟩
 rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
 have t := congr_fun (a.basisMatrix j) i
 rw [intersectionMatrix, degreeHom_sphereClass (a.normalCollapse i).continuous (continuousOn_univ.mp (a.rightAdmissible.core_embeddingOn j).cont),
     h.degree_eq_signed_card, basisVector] at t
 by_cases v : i = j
 · subst i; rw [ite_eq_left rfl] at t; simp [diagonalIndex]; omega
 rw [ite_eq_right v] at t; simp [diagonalIndex, v]; omega

abbrev intersectionIndex (I N : Type) := I ⊕ (N × Bool)
def sphereIndex {I N : Type} (f : N → I) : intersectionIndex I N → I :=
   Sum.elim id (fun z => f z.1)
def intersectionSign {I N : Type} : intersectionIndex I N → ℤˣ
 | .inl _ => 1
 | .inr (_, false) => -1
 | .inr (_, true) => 1

/-- Pairing all intersections of opposite sign. -/
structure IntersectionPairing {N : Type} (l p : FramedTwoSpheres I M) (D : I → M → twoSphere)
    (lft rgt : N → I) (x y : intersectionIndex I N → twoSphere) : Prop where
 intersection_eq : ∀ z, coreSphere l (sphereIndex lft z) (x z) = coreSphere p (sphereIndex rgt z) (y z)
 sign_eq : ∀ z, localSign (D (sphereIndex lft z) ∘ coreSphere p (sphereIndex rgt z)) (y z) = intersectionSign z
 injective : Injective fun z => coreSphere p (sphereIndex rgt z) (y z)
 exhaustive : coreImages l ∩ coreImages p ⊆ range (fun z => coreSphere p (sphereIndex rgt z) (y z))

abbrev signedPairIndex (i j : I) (U : I → I → Type) :=
    diagonalIndex i j ⊕ (U i j × Bool)

def pairSign {U : I → I → Type} : signedPairIndex i j U → ℤˣ
 | .inl _ => 1
 | .inr (_, false) => -1
 | .inr (_, true) => 1

variable (U : I → I → Type)
abbrev intersectionPairs := (i : I) × (j : I) × U i j
abbrev allIntersections := (i : I) × (j : I) × signedPairIndex i j U

def pairOfIndex : intersectionIndex I (intersectionPairs U) → allIntersections U
 | .inl i => ⟨i, i,.inl ⟨(), rfl⟩⟩
 | .inr (⟨i, j, x⟩, b) => ⟨i, j,.inr (x, b)⟩

def indexOfPair : allIntersections U → intersectionIndex I (intersectionPairs U)
 | ⟨i, _,.inl _⟩ => .inl i
 | ⟨i, j,.inr (x, b)⟩ => .inr (⟨i, j, x⟩, b)

def intersectionEquiv : intersectionIndex I (intersectionPairs U) ≃ allIntersections U :=
  ⟨pairOfIndex _, indexOfPair _, by rintro (i|⟨⟨_, _, _⟩, _⟩) <;> rfl, by
    rintro ⟨i, j, (⟨_, h⟩|⟨x, b⟩)⟩
    · subst j; rfl
    rfl⟩

omit [Finite I] [DecidableEq I] in
lemma intersectionIndex_left (z : intersectionIndex I (intersectionPairs U)) :
    sphereIndex (fun n => n.1) z = (intersectionEquiv U z).1 := by cases z <;> rfl

omit [Finite I] [DecidableEq I] in
lemma intersectionIndex_right (z : intersectionIndex I (intersectionPairs U)) :
    sphereIndex (fun n => n.2.1) z = (intersectionEquiv U z).2.1 := by cases z <;> rfl

omit [Finite I] [DecidableEq I] in
lemma intersectionIndex_pairSign (z : intersectionIndex I (intersectionPairs U)) :
    intersectionSign z = pairSign (intersectionEquiv U z).2.2 := by
 rcases z with (_|⟨_, b⟩)
 · exact rfl
 cases b <;> rfl

variable {U}

omit [Finite I] [DecidableEq I] in
lemma exists_signed_enumeration
    {f : twoSphere → twoSphere} {K : Finset twoSphere}
    (E : (diagonalIndex i j ⊕ U i j) ≃ ↥(positivePreimages f K))
    (N : U i j ≃ ↥(negativePreimages f K)) :
    ∃ g : signedPairIndex i j U → twoSphere, Injective g ∧ range g = K ∧
       ∀ t, localSign f (g t) = pairSign t := by
 let Q : signedPairIndex i j U ≃ (diagonalIndex i j ⊕ U i j) ⊕ U i j :=
   ⟨Sum.elim (fun x => .inl (.inl x))
      (fun x => if x.2 then .inl (.inr x.1) else .inr x.1),
    Sum.elim (Sum.elim Sum.inl (fun x => .inr (x, true))) (fun x => .inr (x, false)),
    by rintro (_|⟨_, _|_⟩) <;> rfl, by rintro ((_ | _)|_) <;> rfl⟩
 let h := Sum.elim (Subtype.val ∘ E) (Subtype.val ∘ N)
 have l (x) := Finset.mem_filter.mp (E x).prop
 have r (x) := Finset.mem_filter.mp (N x).prop
 refine ⟨h ∘ Q, Injective.comp ?_ Q.injective,?_,?_⟩
 · refine Sum.elim_injective.mpr
      ⟨Subtype.val_injective.comp E.injective, Subtype.val_injective.comp N.injective,?_⟩
   intro i j m
   exact (r j).2 ((congr_arg _ m.symm).trans (l i).2)

 · rw [Q.surjective.range_comp]
   ext z
   constructor
   · rintro ⟨(x | x), rfl⟩
     · exact (l x).1
     exact (r x).1
   intro v
   by_cases w : localSign f z = 1
   · obtain ⟨x, y⟩ := E.surjective ⟨z, Finset.mem_filter.mpr ⟨v, w⟩⟩
     exact ⟨.inl x, congr_arg Subtype.val y⟩
   obtain ⟨x, y⟩ := N.surjective ⟨z, Finset.mem_filter.mpr ⟨v, w⟩⟩
   exact ⟨.inr x, congr_arg Subtype.val y⟩
 rintro (x|⟨x, _|_⟩)
 · exact (l (.inl x)).2
 · exact (Int.units_eq_one_or _).resolve_left (r x).2
 exact (l (.inr x)).2

omit [CompactSpace M] in
lemma AlgebraicallyDual.exists_intersectionPairing
    (a : AlgebraicallyDual l p D) :
    ∃ (N : Type) (_ : Finite N) (f g : N → I) (x y : intersectionIndex I N → twoSphere), IntersectionPairing l p D f g x y := by
 choose K q e using a.pair_opposite_signs
 let U i j := ↥(negativePreimages (D i ∘ coreSphere p j) (K i j))
 choose y m t h using fun i j =>
    exists_signed_enumeration (U := U) (Classical.choice (e i j)) (.refl _)
 let z (w : allIntersections U) : M := coreSphere p w.2.1 (y w.1 w.2.1 w.2.2)
 have k (w : allIntersections U) : z w ∈ range (coreSphere l w.1) :=
    ((a.normalCollapse _).polePreimage _).mp
      (((q _ _).northPreimage _).mpr ((t w.1 w.2.1).le (mem_range_self w.2.2)))
 choose x v using k
 have s : Injective z := by
   rintro ⟨i, j, u⟩ ⟨i', j', r⟩ d
   obtain rfl : j = j' := a.rightAdmissible.coreIndex_eq d
   obtain rfl : i = i' := a.leftAdmissible.coreIndex_eq (Eq.trans (v ⟨i, j, u⟩)
       (d.trans (v ⟨i', j, r⟩).symm))
   obtain rfl := m i j ((a.rightAdmissible.core_embeddingOn j).injOn trivial trivial d)
   rfl

 let Y := (fun w : allIntersections U => y w.1 w.2.1 w.2.2) ∘ intersectionEquiv U
 let g : intersectionPairs U → I := fun w => w.2.1
 have eq : (fun w => coreSphere p (sphereIndex g w) (Y w)) = z ∘ intersectionEquiv U := funext fun w =>
    by unfold g; rw [intersectionIndex_right]; rfl
 refine ⟨intersectionPairs U, inferInstance, Sigma.fst, g, fun a => x (intersectionEquiv _ a), Y,?_,?_, eq.symm ▸
    Injective.comp s (intersectionEquiv _).injective,?_⟩
 · intro w
   rw [congr_fun eq w, intersectionIndex_left]
   exact v _
 · intro w
   unfold g
   rw [intersectionIndex_left, intersectionIndex_right, intersectionIndex_pairSign]
   exact h ..
 rw [eq, (intersectionEquiv _).surjective.range_comp]
 rintro u ⟨c, d⟩
 obtain ⟨j, b, rfl⟩ := mem_iUnion.mp d
 obtain ⟨i, m⟩ := mem_iUnion.mp c
 obtain ⟨w, rfl⟩ := (t i j).ge <|
      (q i j|>.northPreimage b).mp (((a.normalCollapse i).polePreimage _).mpr m)
 exact ⟨⟨i, j, w⟩, rfl⟩

omit [CompactSpace M] [Finite I] in
lemma AlgebraicallyDual.local_orientation_formula
 (a : AlgebraicallyDual l p D) {N : Type} {f g : N → I} {x y : intersectionIndex I N → twoSphere}
 (k : IntersectionPairing l p D f g x y)
 (b : Orientation M planePair) (z : intersectionIndex I N) :
 ∃ q, LocalDiffeoAt q (x z, y z) ∧
    (∀ u, q (u, y z) = coreSphere l (sphereIndex f z) u) ∧
    (∀ u, q (x z, u) = coreSphere p (sphereIndex g z) u) ∧
    orientationSign productOrientation b q (x z, y z) = attachmentSign b l (sphereIndex f z) * intersectionSign z := by
 have e := a.transverse _ _ _ _ (k.intersection_eq z)
 have t (x : twoSphere) := height_euclideanSphere 3 x
 obtain ⟨q, d, s, r⟩ := e.exists_product_chart (by rw [a.dimension, t _, t _])
 exact ⟨_, d, s, r, by rw [(a.normalCollapse _).intersectionSign_eq_product a.leftAdmissible b e.swap d s r, k.sign_eq z]⟩

end DifferentialTopology.Handles

end

end

end OAI
