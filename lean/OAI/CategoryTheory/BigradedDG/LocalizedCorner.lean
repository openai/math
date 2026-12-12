import OAI.CategoryTheory.BigradedDG.AdjointKernels
import OAI.CategoryTheory.BigradedDG.BarLocalization

/-!
An adjunction identifies the localization of a full corner with the corner in the localized
category.
-/

/-! `comparison` is the corner comparison as a derived map for arbitrary list of objects and
arbitrary arrow (identity on objects). -/

namespace OAI.CategoryTheory.BigradedDG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace LocalizedCorner
open Function

private lemma fractions_image_iff {D D' X Y : Type} [Zero X] [Zero Y]
    (S : Set D) (g : D → D') (a : D' → X → X) (b : D' → Y → Y)
    (f : X → Y) :
    Morita.FractionCriterion (g '' S) a b f ↔ Morita.FractionCriterion S (a ∘ g) (b ∘ g) f := by
  constructor
  · intro h
    constructor
    · exact fun s m => h.action_bijective _ ⟨s, m, rfl⟩
    · intro x z
      obtain ⟨_, ⟨s, m, rfl⟩, e⟩ := h.kernel_torsion x z
      exact ⟨s, m, e⟩
    · intro y
      obtain ⟨_, ⟨s, m, rfl⟩, x, e⟩ := h.clearsDenominators y
      exact ⟨s, m, x, e⟩
  · intro h
    constructor
    · rintro _ ⟨s, m, rfl⟩
      exact h.action_bijective s m
    · intro x z
      obtain ⟨s, m, e⟩ := h.kernel_torsion x z
      exact ⟨_, ⟨s, m, rfl⟩, e⟩
    · intro y
      obtain ⟨s, m, x, e⟩ := h.clearsDenominators y
      exact ⟨_, ⟨s, m, rfl⟩, x, e⟩

variable {I J K : Type} {A B : Morita.IndexedCategory I} {C : Morita.IndexedCategory K}
  {F : Morita.QuasiFunctor A B id} {S : Set (Morita.EndFamily A)}
  (u : J → I)

abbrev project (s : Morita.EndFamily A) : Morita.EndFamily (A.restrict u) :=
  fun j => s (u j)

theorem localized_restriction (h : Morita.IsLocalization S F) :
    Morita.IsLocalization (project u '' S) (F.part u) := by
  refine ⟨⟨⟨1, h.ore.one_mem, rfl⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ _ ⟨s, m, rfl⟩ ⟨t, n, rfl⟩
    exact ⟨_, h.ore.mul_mem m n, rfl⟩
  · rintro _ _ ⟨s, m, rfl⟩ ⟨t, n, rfl⟩
    exact congrArg (project u) (h.ore.comm m n)
  · rintro _ ⟨s, m, rfl⟩
    obtain ⟨n, e⟩ := h.ore.degree m
    exact ⟨n, fun j => e (u j)⟩
  · rintro _ ⟨s, m, rfl⟩ j j'
    exact h.ore.locallyNilpotent m (u j) (u j')
  · rintro _ ⟨s, m, rfl⟩ j
    exact h.inverts _ m (u j)
  · intro j j'
    exact (fractions_image_iff ..).mpr (h.post (u j) (u j'))

abbrev restrict (P : Morita.Bimodule A C) := P.resL (A.inclusionFunctor u)

variable (r : Morita.RightAdjoint F) (t : Morita.RightAdjoint (F.part u))

def restrictedUnit (P : Morita.Bimodule A C) :
    Morita.DerivedMap (restrict u P) ((F.part u).bimodule ⊚ restrict (id ∘ u) (r.bimodule ⊚ P)) :=
  (P.asRestriction (A.inclusionFunctor u)).toDerivedMap.trans <|
    ((r.insertUnitLeft P).prepend _).trans
      (F.partLeft u (r.bimodule ⊚ P)).toDerivedMap

lemma restrictedUnit_h {P : Morita.Bimodule A C} {j k} (x : P.cohomology (u j) k) :
    (restrictedUnit u r P).cohomMap x =
      (F.part u).mark j ⋈ (show (restrict (id ∘ u) (r.bimodule ⊚ P)).cohomology j k from r.generator
          (u j) ⋈ x) := by
  let a := (A.inclusion u).mark j
  let first := P.asRestriction (A.inclusionFunctor u)
  let last := F.partLeft u (r.bimodule ⊚ P)
  let step := (r.insertUnitLeft P).prepend (A.inclusion u).bimodule
  let tail := step.trans last.toDerivedMap
  refine (Morita.Zigzag.trans_cohomMap first.toDerivedMap tail (i:=j) (j:=k) x).trans ?_
  refine (congrArg tail.cohomMap ((first.toDerivedMap_cohomMap (i:=j) x).trans
    (P.asRestriction_h (A.inclusionFunctor u) (i := j) x))).trans ?_
  refine (Morita.Zigzag.trans_cohomMap step last.toDerivedMap (a ⋈ x)).trans ?_
  refine (congrArg last.toDerivedMap.cohomMap (((r.insertUnitLeft P).prepend_barPairing a x).trans
    (congrArg (fun v => a ⋈ v) (r.insertUnitLeft_h x)))).trans ?_
  refine (last.toDerivedMap_cohomMap _).trans ?_
  exact F.partLeft_h u (k := j) (P := r.bimodule ⊚ P) (r.generator (u j) ⋈ x)

def comparison (P : Morita.Bimodule A C) :
    Morita.DerivedMap (t.bimodule ⊚ restrict u P) (restrict (id ∘ u) (r.bimodule ⊚ P)) :=
  ((restrictedUnit u r P).prepend t.bimodule).trans (t.applyCounitLeft _)

private lemma comparison_aux {P : Morita.Bimodule (A.restrict u) C}
    {Q : Morita.Bimodule (B.restrict (id ∘ u)) C}
    (f : Morita.DerivedMap P ((F.part u).bimodule ⊚ Q)) {j k} (x : P.cohomology j k)
      (y : Q.cohomology j k)
    (e : f.cohomMap x = (F.part u).mark j ⋈ y) :
    ((f.prepend t.bimodule).trans (t.applyCounitLeft Q)).cohomMap (t.generator j ⋈ x) = y := by
  rw [Morita.Zigzag.trans_cohomMap, Morita.Zigzag.prepend_barPairing, e]
  exact t.applyCounitLeft_h (P := Q) (i := j) y

lemma comparison_h {P : Morita.Bimodule A C} {j k} (x : (restrict u P).cohomology j k) :
    (comparison u r t P).cohomMap (t.generator j ⋈ x) =
      r.generator (u j) ⋈ (show P.cohomology (u j) k from x) := by
  let v : P.cohomology (u j) k := x
  let y : (restrict (id ∘ u) (r.bimodule ⊚ P)).cohomology j k := r.generator (u j) ⋈ v
  have h := restrictedUnit_h u r (P := P) (j := j) (k := k) v
  exact comparison_aux u t (P := restrict u P) (Q := restrict (id ∘ u) (r.bimodule ⊚ P))
    (restrictedUnit u r P) x y h

private lemma fractions_extended (h : Morita.IsLocalization S F) (P : Morita.Bimodule A C) (j k) :
    Morita.FractionCriterion (project u '' S)
      (fun s x => (s j).val ▷ x)
      (fun s (y : (restrict (id ∘ u) (r.bimodule ⊚ P)).cohomology (id j) k) => (F.part
            u).mapCohomology (s j).val ▷ y)
      (fun x : (restrict u P).cohomology j k => r.generator (u j) ⋈
          (show P.cohomology (u j) k from x)) :=
  (fractions_image_iff ..).mpr ((moduleLocalization.bimoduleFractions h).left P r (u j) k)

private lemma triangle (h : Morita.IsLocalization S F) (P : Morita.Bimodule A C)
    (Q : Morita.Bimodule B C)
    (z : Morita.DerivedMap (r.bimodule ⊚ P) Q) (i k)
    (f : P.cohomology i k → Q.cohomology (id i) k)
    (big : Morita.FractionCriterion S (fun s x => (s i).val ▷ x)
      (fun s y => F.mapCohomology (s i).val ▷ y) f)
    (sq : ∀ x, z.cohomMap (r.generator i ⋈ x) = f x) :
    Bijective (z.cohomMap (i := i) (j := k)) := by
  suffices Bijective (z.cohomMap (i:=id i) (j:=k)) by exact this
  refine Morita.Saturation.localIso_of_triangle ((moduleLocalization.bimoduleFractions h).left P r i
      k) big
    (map_zero _) ?_ (fun _ _ => map_zero _) (fun _ _ => map_zero _)
    (map_sub _) (fun _ _ _ => z.leftAction _ _) sq
  intro s _ x
  rw [Morita.barPairing_leftAction, r.generator_turn, Morita.barPairing_balance]

lemma comparison_bij (h : Morita.IsLocalization S F) (P : Morita.Bimodule A C) (j k) :
    Bijective ((comparison u r t P).cohomMap (i := j) (j := k)) :=
  triangle t (localized_restriction u h) (restrict u P) (restrict (id ∘ u) (r.bimodule ⊚ P))
    (comparison u r t P) j k _
    (fractions_extended u r h P j k)
    (comparison_h u r t (P := P) (j := j) (k := k))

private def pointedEquiv (P Q : Morita.Bimodule A C) (z : Morita.DerivedMap P Q)
    (b : ∀ i j, Bijective (z.cohomMap (i := i) (j := j)))
    {i j} (p : P.cohomology i j) (q : Q.cohomology i j) (pg qg)
    (e : z.cohomMap p = q) :
    Morita.PointedEquivalence (⟨P, p, pg⟩ : Morita.PointedBimodule A C i j) ⟨Q, q, qg⟩ :=
  ⟨z.upgrade b, (Morita.Zigzag.upgrade_cohomMap z b p).trans e⟩

def cornerComparison (h : Morita.IsLocalization S F) {j} (k : Morita.PointedLeftModule A (u j)) :
    Morita.PointedEquivalence ((t.atPt j).comp (Morita.restrictLeft u j k))
      (Morita.restrictLeft (id ∘ u) j ((r.atPt (u j)).comp k)) :=
  pointedEquiv (t.bimodule ⊚ restrict u k.bimodule) (restrict (id ∘ u) (r.bimodule ⊚ k.bimodule))
    (comparison u r t k.bimodule)
    (comparison_bij u r t h k.bimodule) (i := id j) (j := ())
    (t.generator j ⋈ (show (restrict u k.bimodule).cohomology j () from k.point))
      (r.generator (u j) ⋈ k.point)
    ((t.generator_gr j).barPairing_zero (Morita.restrictLeft u j k).point_degree)
    ((r.generator_gr (u j)).barPairing_zero k.point_degree)
    (comparison_h u r t (P := k.bimodule) (j := j) (k := ()) k.point)

end LocalizedCorner

def localizedCorner : Morita.LocalizedEndBaseChange where
  commute b {_ _ _ F _} h {i} k :=
    LocalizedCorner.cornerComparison (fun _ : Unit => i) (b.chooseAdjoint F) (b.chooseAdjoint (F.endAt i)) h (j := ()) k

end

end OAI.CategoryTheory.BigradedDG
