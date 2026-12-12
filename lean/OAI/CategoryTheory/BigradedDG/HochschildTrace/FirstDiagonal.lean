import OAI.CategoryTheory.BigradedDG.HochschildTrace.CupSlides

/-!
A return sequence of twists controls the kernel on the first diagonal. Induction on the number of
strands gives a binomial dimension bound.
-/

/-! At the end of the return leg. Objectwise reductions and dot normalization for the terminal
lemma. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
open OAI.Algebra.BigradedComplex (totalDegree)
open PointedSequence

section
variable {I J : Type} {A : PositiveCategory I} {B : PositiveCategory J} {C : BasedCompletion A}
  {D : BasedCompletion B}
variable {X : CentralDot C.cat} {Y : CentralDot D.cat} {F : DGFunctor C D}

lemma Boundary.neg {E : DGCategory} {w} {x y : E} {a : hom x y} (h : Boundary w a) :
    Boundary w (-a) := by
  obtain ⟨k, c, rfl⟩ := h
  exact ⟨_, c.neg, differential_neg k⟩

lemma CentralDot.CommutesUpToHomotopy.neg (h : X.CommutesUpToHomotopy Y F) :
    X.neg.CommutesUpToHomotopy Y.neg F := by
  change Boundary _ (@Sub.sub (F ⇉ₛ F) _ (F ⋙ₛ (-X.val)) ((-Y.val) ⋘ₛ F))
  erw [whiskerTarget_neg, whiskerSource_neg]
  let a : F ⇉ₛ F := F ⋙ₛ X.val
  let b : F ⇉ₛ F := Y.val ⋘ₛ F
  change Boundary _ (-a - -b)
  rw [show -a - -b = -(a-b) by abel]
  exact Boundary.neg h

lemma CentralDot.CommutesUpToHomotopy.flip (h : X.CommutesUpToHomotopy Y.neg F) :
    X.neg.CommutesUpToHomotopy Y F := by simpa [CentralDot.neg_twice] using h.neg

lemma CentralDot.CommutesStrictly.intertwines (h : X.CommutesStrictly Y F) :
    X.CommutesUpToHomotopy Y F := by
  have e : X.source F = Y.target F := app_ext h
  rw [CommutesUpToHomotopy, e, sub_self]
  exact Boundary.zero

end
namespace TangleAction
variable {I : ℕ → Type} {A : ∀ n, PositiveCategory (I n)}
variable (H : TangleAction A)
variable {n i j k h : ℕ} {w : Algebra.Graded.KoszulDuality.Degree}

lemma holds_dot (l : i ≤ 2*n) (l' : k ≠ i) (r : k ≠ i+1) :
    (H.strandDot (n+1) k).CommutesUpToHomotopy (H.strandDot (n+1) k) (H.twist n i).twist := by
  by_cases s : k < i
  · have h := H.preservesDots n i l k
    rw [ite_eq_left s] at h
    exact h.homotopyComm _
  have h := H.preservesDots n i l (k-2)
  rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega)] at h
  exact h.homotopyComm _

lemma dot_return (n : ℕ) {h} (l : h ≤ 2*n+1) :
    ∀ k (d : CentralDot (H.completion (n+1)).cat),
    d.CommutesUpToHomotopy (H.strandDot (n+1) k) (H.partialTwist (n+1) h) →
    d.CommutesUpToHomotopy (H.strandDot (n+1) k) (H.returnTwist n h) := by
  by_cases s : h ≤ 2*n
  · have ih := dot_return n (h := h+1) (by omega)
    intro k d g
    rw [H.returnTwist_adjacentPair s]
    by_cases e : k = h
    · subst k
      exact (show d.CommutesUpToHomotopy (H.strandDot (n+1) (h+1)).neg (H.returnTwist n (h+1)) by
        have u := (ih (h+1) _ (g.compFunctor (H.exchangesDots n h s).1).flip).neg
        rwa [d.neg_twice] at u).compFunctor (H.exchangesDots n h s).2.flip
    by_cases e' : k = h+1
    · subst k
      exact (show d.CommutesUpToHomotopy (H.strandDot (n+1) h).neg (H.returnTwist n (h+1)) by
        have u := (ih h _ (g.compFunctor (H.exchangesDots n h s).2).flip).neg
        rwa [d.neg_twice] at u).compFunctor (H.exchangesDots n h s).1.flip
    have c := H.holds_dot s e e'
    exact (ih k d (g.compFunctor c)).compFunctor c
  obtain rfl : h=2*n+1 := by omega
  rw [returnTwist_last]
  exact fun _ _ g => g
termination_by 2*n+1-h

lemma fixes (n k) :
    (H.strandDot (n+1) (k+2)).CommutesUpToHomotopy (H.strandDot (n+1) (k+2)) (H.returnTwist n 1) :=
  H.dot_return n (by omega) _ _ (H.holds_dot (i := 0) (Nat.zero_le (2*n))
    (by omega) (by omega))

def returnShift : ℕ → Algebra.Graded.KoszulDuality.Degree
  | 0 => intShift 2 - homShift
  | n+1 => doubleShift + returnShift n

lemma diagonal_returnShift (n) : totalDegree (returnShift n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [returnShift, sum_weight, ih]
    rfl

private def RetractsAt {C : DGCategory} (w : Algebra.Graded.KoszulDuality.Degree)
    (F : DGFunctor C C) (x : C) :=
  Nonempty (DeformationRetract w (F x) x)

private lemma RetractsAt.of_iso {C : DGCategory} {F : DGFunctor C C} {x y : C}
    (r : ShiftedIso 0 x y) (h : RetractsAt w F y) : RetractsAt w F x :=
  ⟨((r.deformationRetract.map F).trans (h.some.trans r.symmZero.deformationRetract)).reTag
      (by abel)⟩

private lemma retracts_slide (s : h ≤ i) (l : i ≤ 2*n+1) {y}
    (small : RetractsAt w (H.returnTwist n h) y) :
    RetractsAt (doubleShift+w) (H.returnTwist (n+1) h) ((H.twist (n+1) (i+1)).cup y) :=
  ⟨((H.slide_returnTwist s l).1.some.app y).trans
    (small.some.map (H.twist (n+1) (i+1)).cup)⟩

private lemma leadingRetract_generator (n) (a : I n) :
    RetractsAt (returnShift n) (H.returnTwist n 1)
      ((H.twist n 0).cup ((H.completion n).generator a)) := by
  induction n with
  | zero =>
    rw [show H.returnTwist 0 1 = _ from H.returnTwist_last 0]
    exact ⟨(H.twist 0 0).cup_deformationRetract.app _⟩
  | succ n ih =>
    obtain ⟨i, l, -, b, ⟨r⟩⟩ := H.generatedByCups n a
    have sw := (H.leftSquare n 0 i (Nat.zero_le i) l).some.cupIso.app ((H.completion n).generator b)
    exact RetractsAt.of_iso ((r.map (H.twist (n+1) 0).cup).transZero sw.symmZero)
      (H.retracts_slide (h := 1) (i := i+1) (by omega) (by omega) (ih b))

private lemma fullTwist_generator (n) (a : I (n+1)) :
    RetractsAt (returnShift n + (intShift 2 - homShift)) (H.returnTwist n 0)
      ((H.completion (n+1)).generator a) := by
  induction n with
  | zero =>
    obtain ⟨i, l, -, b, ⟨r⟩⟩ := H.generatedByCups 0 a
    obtain rfl : i=0 := by omega
    apply RetractsAt.of_iso r
    rw [H.returnTwist_adjacentPair (by decide)]
    obtain ⟨s⟩ := H.leadingRetract_generator 0 b
    exact ⟨(s.map (H.twist _ _).twist).trans ((H.twist 0 0).cup_deformationRetract.app _)⟩
  | succ n ih =>
    obtain ⟨i, l, d, b, ⟨r⟩⟩ := H.generatedByCups (n+1) a
    have := d (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    rw [returnShift, add_assoc doubleShift]
    exact RetractsAt.of_iso r (H.retracts_slide (Nat.zero_le j) (by omega) (ih b))

lemma leadingRetract (n) :
    Nonempty (NaturalRetract (returnShift n) (H.returnTwist n 1 ◇ (H.twist n 0).cup)
        (H.twist n 0).cup) := by
  refine (H.twist _ _).normalize (H.dotGenerated n) (H.scalarCocyclesTrivial n)
    (H.cup_concentrated _ _) ?_ (H.leadingRetract_generator n)
  intro k
  have t := H.preservesDots n 0 (Nat.zero_le _) k
  rw [ite_eq_right (by omega)] at t
  exact ⟨_, t, t.intertwines.compFunctor (H.fixes n k)⟩

def UntwistedVanishing := ∀ n, TraceVanishing (idFunctor (H.completion n))

lemma fullTwist_vanishesBelow (q : H.UntwistedVanishing) (n) :
    VanishesBelow 2 (H.returnTwist n 0) := by
  have := GeneratorRetract.vanishesBelow
    (F := H.returnTwist n 0) (s := returnShift n + (intShift 2 - homShift))
    ⟨q (n+1), fun a => (H.fullTwist_generator n a).some⟩
  rw [sum_weight, diagonal_returnShift] at this
  exact this

def leadingTwist (q : H.UntwistedVanishing) (n) :
    LeadingTwist (H.twist n 0) (H.returnTwist n 1) (returnShift n) where
  high := by
    have f := H.fullTwist_vanishesBelow q n
    rwa [H.returnTwist_adjacentPair (Nat.zero_le _)] at f
  retract := (H.leadingRetract n).some
  cap_static := H.cap_concentrated _ _
  traceVanishing := q n
  diagonal_shift := diagonal_returnShift n

end TangleAction

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
open OAI.Algebra.BigradedComplex (totalDegree)
open PointedSequence
namespace TangleAction
variable {I : ℕ → Type} {A : ∀ n, PositiveCategory (I n)}
variable (H : TangleAction A)
variable {n i j k h : ℕ} {w : Algebra.Graded.KoszulDuality.Degree}

private def EmbedsInFirstReturn (n k) (F : DGFunctor (H.completion (n+1)) (H.completion (n+1))) :=
  ∃ a : F ⇉ₛ H.returnTwist n 1, ClosedHom 0 a ∧
    (∀ {w} {x}, Morita.Homogeneous w x → totalDegree w < 2 → mapTrans a x = 0 → x = 0) ∧
    (∀ i, i < k → Boundary 0 ((H.twist n (i+1)).cap ⋙ₛ a))

private def ReturnEmbeddings (n) :=
  ∀ k, k ≤ 2*n → H.EmbedsInFirstReturn n k (H.returnTwist n (k+1))

private lemma returnTwist_vanishesBelow (q : H.UntwistedVanishing) (s : H.ReturnEmbeddings n)
    (l : i ≤ 2*n+1) : VanishesBelow 1 (H.returnTwist n i) := by
  intro w d x g
  cases i with
  | zero => exact H.fullTwist_vanishesBelow q n (by omega) g
  | succ i =>
    obtain ⟨a, c, test, -⟩ := s i (by omega)
    exact test g (by omega) ((H.leadingTwist q n).vanishesBelow d (mapTrans_pure c g))

private lemma conjugated_vanishesBelow (q : H.UntwistedVanishing) (s : H.ReturnEmbeddings n)
    (l : i ≤ 2*n+1) :
    VanishesBelow 2 ((H.twist (n+1) (i+1)).capCup (H.returnTwist (n+1) (i+2))) := by
  let K := H.twist (n+1) (i+1)
  have r := (H.slide_returnTwist_high le_rfl l).1.some.postcompose K.cap
  have v :
      FunctorRetract (TwistData.Adjacent.shift + intShift 1) (K.capCup (H.returnTwist (n+1) (i+2)))
        (H.returnTwist n i) :=
    r.trans (((H.adjacent (n+1) i (by omega)).some.back.precompose (H.returnTwist n i)).deformationRetract)
  intro w l' x g
  exact v.vanishesBelow (b := 2) (H.returnTwist_vanishesBelow q s l) (by decide) l' g

private lemma first (n) : H.EmbedsInFirstReturn n 0 (H.returnTwist n 1) :=
  ⟨idTrans _, idTrans_closed _, by
    intro w x _ _ z
    rwa [mapTrans_id] at z,
    fun _ e => (Nat.not_lt_zero _ e).elim⟩

private lemma extend (q : H.UntwistedVanishing) (s : H.ReturnEmbeddings n)
    (l : i ≤ 2*n+1)
    (h : H.EmbedsInFirstReturn (n+1) i (H.returnTwist (n+1) (i+1))) :
    H.EmbedsInFirstReturn (n+1) (i+1) (H.returnTwist (n+1) (i+2)) := by
  rw [H.returnTwist_adjacentPair (by omega)] at h
  obtain ⟨a, c, test, z⟩ := h
  let K := H.twist (n+1) (i+1)
  let F := H.returnTwist (n+1) (i+2)
  have e : ClosedHom 0 (K.entrance ⋘ₛ F) := K.entrance_closed.whiskerSource F
  refine ⟨a ◆ K.entrance ⋘ₛ F, c.comp e, ?_, ?_⟩
  · intro w x g d m
    erw [mapTrans_comp c e] at m
    obtain ⟨y, gy, ey⟩ := K.kernel F (H.cup_concentrated _ _) (H.cap_concentrated _ _) g
      (test (mapTrans_pure e g) d m)
    rw [←ey, H.conjugated_vanishesBelow q s l d gy, map_zero]
  · intro j g
    erw [whiskerTarget_comp]
    by_cases r : j = i
    · subst j
      have u := (c.whiskerTarget K.cap).boundary (K.cap_null.map (precompose F))
      exact u
    have u := (z j (by omega)).comp (e.whiskerTarget (H.twist (n+1) (j+1)).cap)
    exact u

private lemma returnEmbeddings (q : H.UntwistedVanishing) (n) : H.ReturnEmbeddings n := by
  induction n with
  | zero =>
    intro k l
    obtain rfl : k=0 := by omega
    exact H.first 0
  | succ n ih =>
    intro k l
    induction k with
    | zero => exact H.first (n+1)
    | succ k hi =>
      exact H.extend q ih (by omega) (hi (by omega))

variable (q : H.UntwistedVanishing)
include q

private lemma leadingTwist_test
    (F : DGFunctor (H.completion (n+2)) (H.completion (n+2)))
    {a : F ⇉ₛ H.returnTwist (n+1) 1} (c : ClosedHom 0 a)
    (z : ∀ i, i < 2*(n+1) → Boundary 0 ((H.twist (n+1) (i+1)).cap ⋙ₛ a))
    {x} (g : Morita.Homogeneous w x) (d : totalDegree w = 1) :
    mapTrans a x = 0 := by
  let t := H.leadingTwist q (n+1)
  let t' := H.leadingTwist q n
  by_contra nz
  obtain ⟨-, m, gm, em⟩ := t.degree_eq_and_exists_lift (mapTrans_pure c g) d nz
  suffices m=0 by rw [←em,this,map_zero] at nz; exact nz rfl
  apply H.degreeZero_detect gm
  intro i l
  let A := (H.twist n i).cap
  let B := (H.twist (n+1) (i+2)).cap
  let r := (H.slide_returnTwist (n := n) (h := 1) (i := i+1) (by omega) (by omega)).2.some
  have sa : PreservesConcentration A := H.cap_concentrated n i
  have sb : PreservesConcentration B := H.cap_concentrated _ _
  have taut : ScalarNatEnd ((H.twist n 0).cup ◇ A) :=
    ScalarEnd.whiskerTarget_cup (H.scalarNatEnd_cap n i) (H.twist n 0)
  obtain ⟨k, hk, eq⟩ := t.transfer t' sa sb
    (H.left_cap (Nat.zero_le _) l).some.cupIso taut r rfl
  have slip := r.closed_p.boundary (z (i+1) (by omega))
  have kn : k • t'.lift (mapFunctor A m) = 0 := by
    erw [←eq gm, em, mapTrace_mapTrans sb r.closed_p c]
    exact mapTrace_boundary (F := F) (G := H.returnTwist n 1) sb slip x
  exact t'.detect (mapFunctor_gr sa gm) ((smul_eq_zero.mp kn).resolve_left hk)

lemma end_vanishes {x : Trace (H.outgoingTwists (n+1))}
    (g : Morita.Homogeneous w x) (d : totalDegree w = 1) : x = 0 := by
  have s := H.returnEmbeddings q (n+1) (2*(n+1)) le_rfl
  rw [returnTwist_last] at s
  obtain ⟨a, c, test, z⟩ := s
  exact test g (by omega) (H.leadingTwist_test q _ c z g d)

lemma generated (d : totalDegree w = 1) (n : ℕ) : H.untwistedAction.GeneratedByCups w (n+2) := by
  intro x g
  exact H.kernel (q (n+1)).vanishesBelow le_rfl g (by omega)
    (H.end_vanishes q (H.traceInclusion_gr g) d)

end TangleAction

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Bottom ranks and conclusion of the braid argument. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
open OAI.Algebra.BigradedComplex (totalDegree)
open PointedSequence

private lemma hom_bound {G : BasedComplex} {w : Algebra.Graded.KoszulDuality.Degree}
    {z : G.H} (h : ∀ x, Morita.Homogeneous w x → ∃ c : ℂ, x = c • z) :
    DimensionLE G w 1 := by
  let f := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight z
  obtain ⟨g, e⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, l⟩ := g.exists_extend
  refine ⟨LinearMap.pi (fun _ => p), ?_⟩
  intro x gx q
  obtain ⟨c, rfl⟩ := h x gx
  have px : p (f c) = 0 := congrFun q 0
  have t : p (f c) = g (f.rangeRestrict c) := DFunLike.congr_fun l (f.rangeRestrict c)
  have id : f (g (f.rangeRestrict c)) = f c :=
    congrArg Subtype.val (DFunLike.congr_fun e (f.rangeRestrict c))
  rw [←t, px, map_zero] at id
  exact id.symm

section
variable {I : Type} {A : PositiveCategory I}

lemma shiftedGenerator_idClass (C : BasedCompletion A) (i : I) (u : ∀ j, j = i)
    (m : Trace (idFunctor C)) (g : Morita.Homogeneous 0 m) :
    ∃ k : ℂ, m = k • idClass (C.generator i) := by
  refine degreeZero_trace_induction m g ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩; exact ⟨_, (add_smul k l _).symm⟩
  · rintro c _ ⟨k, rfl⟩; exact ⟨_, smul_smul c k _⟩
  · intro j; exact ⟨1, by rw [one_smul, u j]⟩

lemma vanishes_off_zero_of_flat (C : BasedCompletion A)
    (h : ∀ {i j} (a : A.A i j), A.q a = 0)
    {w : Algebra.Graded.KoszulDuality.Degree} (nz : w ≠ 0) :
    VanishesAt (traceComplex (idFunctor C)) w := by
  intro x g
  have fee := normalizedRep_degree g
  have normal := normalizedRep_normalized x
  suffices e : normalizedRep x = 0 from by rw [←classMap_normalizedRep x,e,map_zero]
  refine SupportedOn.empty fun z hz => ?_
  have c := fee z hz
  have n := normal z hz
  cases z with
  | w t p =>
    cases p with
    | cons a p => exact (ne_of_gt n.1) (h a)
    | nil =>
      change basisIndexWt t + 0 = w at c
      have q : Homogeneous 0 (basisHom t) := by
        obtain ⟨v, e⟩ := C.homEquiv.surjective (basisHom t)
        rw [←e]
        exact C.degreeIff.mpr fun a _ => congrArg intShift (h a)
      rw [degree_unique (basisHom_homogeneous t) q (basisHom_ne t), add_zero] at c
      exact nz c.symm

end

namespace TangleAction
variable {I : ℕ → Type} {A : ∀ n, PositiveCategory (I n)}
variable (H : TangleAction A)
variable {n i j k h : ℕ} {w : Algebra.Graded.KoszulDuality.Degree}

lemma initialDimensionBound (q : H.UntwistedVanishing)
    (i : I 0) (u : ∀ j, j = i)
    (d : totalDegree w = 1) :
    DimensionLE (traceComplex (H.outgoingTwists 0)) w 1 ∧
      (w ≠ returnShift 0 → VanishesAt (traceComplex (H.outgoingTwists 0)) w) := by
  rw [←H.returnTwist_last 0]
  change DimensionLE (traceComplex (H.returnTwist 0 1)) w 1 ∧
      (w ≠ returnShift 0 → VanishesAt (traceComplex (H.returnTwist 0 1)) w)
  let t := H.leadingTwist q 0
  refine ⟨hom_bound (z := t.lift (idClass ((H.completion 0).generator i))) ?_,
    fun ne _ g => by_contradiction fun nz => ne (t.degree_eq_and_exists_lift g d nz).1⟩
  intro x g
  by_cases e : x = 0
  · exact ⟨0, by rw [e, zero_smul]⟩
  obtain ⟨-, m, c, rfl⟩ := t.degree_eq_and_exists_lift g d e
  obtain ⟨k, rfl⟩ := shiftedGenerator_idClass (H.completion _) i u m c
  exact ⟨k, map_smul _ _ _⟩

lemma firstDiagonal_estimate (q : H.UntwistedVanishing)
    (i : I 0) (u : ∀ j, j = i)
    (flat : ∀ {a b} (c : (A 0).A a b), (A 0).q c = 0)
    (d : totalDegree w = 1) (n : ℕ) :
    DimensionLE (H.untwistedComplex n) w ((2*n).choose (n+1) - (2*n).choose (n+2)) ∧
      (w ≠ returnShift 0 → VanishesAt (H.untwistedComplex n) w) := by
  have base : VanishesAt (H.untwistedComplex 0) w :=
    vanishes_off_zero_of_flat _ flat (by rintro rfl; contradiction)
  obtain ⟨⟨p, r⟩, off⟩ := H.initialDimensionBound q i u d
  have detect {x : (H.untwistedComplex 1).H} (g : Morita.Homogeneous w x)
      (e : H.traceInclusion 1 1 x = 0) :
      x = 0 := by
    have s := H.kernel (n := 0) (h := 0) (q 0).vanishesBelow le_rfl g (by omega) e
    exact s.detect le_rfl (fun _ l h => base _ (H.untwistedAction.capMap_gr l h g))
  have small : DimensionLE (H.untwistedComplex 1) w 1 :=
    ⟨p ∘ₗ H.traceInclusion 1 1,
      fun x g z => detect g (r (H.traceInclusion 1 1 x) (H.traceInclusion_gr g) z)⟩
  refine ⟨H.untwistedAction.firstDiagonalBound base small (H.generated q d) n, ?_⟩
  intro ne
  induction n with
  | zero => exact base
  | succ n ih =>
    cases n with
    | zero => exact fun x g => detect g (off ne (H.traceInclusion 1 1 x) (H.traceInclusion_gr g))
    | succ n => exact (H.generated q d n).vanishes _ ih

end TangleAction

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
