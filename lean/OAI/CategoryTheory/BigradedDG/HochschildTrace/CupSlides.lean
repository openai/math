import OAI.CategoryTheory.BigradedDG.HochschildTrace.CupSpan
import OAI.CategoryTheory.BigradedDG.HochschildTrace.TraceRetractions

/-!
Cups slide past ordered twist sequences with explicit grading shifts. Compatible maps on partial
traces satisfy the Temperley–Lieb relations.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
open OAI.Algebra.BigradedComplex (totalDegree)
open PointedSequence

section
variable {C D : DGCategory} {A : PointedSequence C} {B : PointedSequence D} {U : DGFunctor C D}

/-- `SequenceMap` using any local crossings that exist. -/
def SequenceMap.choose (A : PointedSequence C) (B : PointedSequence D) (U : DGFunctor C D) :
    SequenceMap A B U where
  component i := Classical.epsilon ((A i).Intertwines (U := U) (B i))

lemma SequenceMap.choose_compatible {h}
    (c : ∀ i, i < h → ∃ a, (A i).Intertwines (U := U) (B i) a) :
    (SequenceMap.choose A B U).Compatible h := fun i l => Classical.epsilon_spec (c i l)

end

lemma TwistIntertwiner.exists_intertwiner {C D C' D' : DGCategory} {K : TwistData C D}
    {K' : TwistData C' D'} {U : DGFunctor D D'}
    (s : TwistIntertwiner K K' U) :
    ∃ a, K.pointedEndofunctor.Intertwines (U := U) K'.pointedEndofunctor a :=
  ⟨_, ⟨s.twistIso, rfl⟩, s.comm⟩

namespace TangleAction
variable {I : ℕ → Type} {A : ∀ n, PositiveCategory (I n)}
variable (H : TangleAction A)
variable {n i j k h : ℕ} {w : Algebra.Graded.KoszulDuality.Degree}

@[implicit_reducible] def twists : ∀ n, PointedSequence (H.completion n).cat
  | 0 => fun _ => ⟨idFunctor _,idTrans _,idTrans_closed _⟩
  | n+1 => fun i => (H.twist n i).pointedEndofunctor

abbrev partialTwist (n h) := run (H.twists n) h

lemma left_cap (ij : i ≤ j) (l : j ≤ 2*n) :
    Nonempty (BeckChevalley (H.twist (n+1) i) (H.twist n i)
      (H.twist n j).cap (H.twist (n+1) (j+2)).cap) :=
  (H.rightSquare _ _ _ ij l).some.mate_square
    ((H.cap_concentrated _ _).compFunctor (H.cap_concentrated _ _))
      ((H.cap_concentrated _ _).compFunctor (H.cap_concentrated _ _))

lemma right_cap (ij : i ≤ j) (l : j ≤ 2*n) :
    Nonempty (BeckChevalley (H.twist (n+1) (j+2)) (H.twist n j)
      (H.twist n i).cap (H.twist (n+1) i).cap) :=
  (H.leftSquare _ _ _ ij l).some.mate_square
    ((H.cap_concentrated _ _).compFunctor (H.cap_concentrated _ _))
      ((H.cap_concentrated _ _).compFunctor (H.cap_concentrated _ _))

abbrev cupMap (n i) :=
  SequenceMap.choose (H.twists n) (H.twists (n+1)) (H.twist n i).cup

abbrev capMap (n i) :=
  SequenceMap.choose (H.twists (n+1)) (H.twists n) (H.twist n i).cap

def start : ℕ → ℕ
  | 0 => 0
  | h+1 => h+2

lemma separated (s : start h ≤ i) (kh : k < h) : k+2 ≤ i := by
  cases h; · omega
  rw [start] at s; omega

lemma cup_compatibleOnGenerators (s : start h ≤ i) (l : i ≤ 2*n) :
    (H.cupMap n i).CompatibleOnGenerators h := by
  refine ⟨H.cup_concentrated _ _, SequenceMap.choose_compatible ?_⟩
  intro k kh
  have := separated s kh
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
    exact (H.leftSquare n k j (by omega) (by omega)).some.twistIntertwiner.some.exists_intertwiner

lemma cap_compatibleOnGenerators (s : start h ≤ i) (l : i ≤ 2*n) :
    (H.capMap n i).CompatibleOnGenerators h := by
  refine ⟨H.cap_concentrated _ _, SequenceMap.choose_compatible ?_⟩
  intro k kh
  have := separated s kh
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
    exact (H.left_cap (n := n) (i := k) (j := j) (by omega)
        (by omega)).some.twistIntertwiner.some.exists_intertwiner

lemma scalarNatEnd (n) : ScalarNatEnd (idFunctor (H.completion n)) := (H.dotGenerated _).scalarEnd

lemma scalarNatEnd_cap (n k) : ScalarNatEnd (H.twist n k).cap :=
  ScalarEnd.in_cap (H.scalarNatEnd n) (H.twist n k)

lemma detectsEnd_id (n h) : DetectsEnd (H.twists n) h (idFunctor (H.completion n)) := by
  intro i _
  cases n with
  | succ n => exact PointedEndofunctor.detectsEnd (H.twist _ _) (H.scalarNatEnd_cap n i)
  | zero =>
    intro _ _ a _ e
    change a ◆ idTrans _ = _ at e
    rwa [idTrans, comp_id] at e

lemma scalarNatEnd_capCup (d : k+2 ≤ i) (l : i ≤ 2*n) :
    ScalarNatEnd ((H.twist n k).cap ◇ (H.twist n i).cup) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
    let r := (H.leftSquare n k j (by omega) (by omega)).some.capIso
    intro w
    exact ScalarEnd.agree (ScalarEnd.whiskerTarget_cup (H.scalarNatEnd_cap n k) (H.twist n j)) r

lemma detectsEnd_capCup (j : ℕ) (s : start h ≤ i) (l : i ≤ 2*n) :
    DetectsEnd (H.twists (n+1)) h
      ((H.twist n i).cup ◇ (H.twist n j).cap) := by
  intro k kh
  exact PointedEndofunctor.detectsEnd (H.twist n k)
    (ScalarEnd.in_cap (H.scalarNatEnd_capCup (separated s kh) l) (H.twist n j))

lemma detectsEnd_pair (s : start h ≤ i) (ij : i ≤ j) (l : j ≤ 2*n) :
    DetectsEnd (H.twists (n+2)) h
      ((H.twist (n+1) (j+2)).cup ◇ (H.twist n i).cup) := by
  intro k kh
  have d := separated s kh
  let r := (H.leftSquare n k j (by omega) l).some.capIso
  intro q
  exact PointedEndofunctor.detectsEnd (V := (H.twist (n+1) (j+2)).cup ◇ (H.twist n i).cup)
    (H.twist (n+1) k)
    (ScalarEnd.agree (ScalarEnd.whiskerTarget_cup (H.scalarNatEnd_capCup d (ij.trans l)) (H.twist n j)) (r.precompose (H.twist n i).cup))

private lemma neighboring_cap_cup (si : start h ≤ i) (sj : start h ≤ j)
    (li : i ≤ 2*n) (lj : j ≤ 2*n)
    (r : ShiftedNatIso (intShift 1) ((H.twist n i).cap ◇ (H.twist n j).cup)
      (idFunctor (H.completion n))) (x) :
    (H.capMap n i).traceMap h ((H.cupMap n j).traceMap h x) = x := by
  have d := H.cap_compatibleOnGenerators si li
  have u := H.cup_compatibleOnGenerators sj lj
  rw [d.comp u, (d.compFunctor u).shiftedIso (SequenceMap.compatibleOnGenerators_identity ..)
      (H.detectsEnd_id _ _)
    (d := -1) r.symm, SequenceMap.traceMap_identity]

abbrev partialTraceComplex (h n) := traceComplex (H.partialTwist n h)

def temperleyLiebAction (h : ℕ) : TemperleyLiebAction (start h) (H.partialTraceComplex h) where
  cupMap n i := (H.cupMap n i).traceMap h
  capMap n i := (H.capMap n i).traceMap h
  cupMap_gr s l _ g := (H.cup_compatibleOnGenerators s l).gr g
  capMap_gr s l _ g := (H.cap_compatibleOnGenerators s l).gr g
  loop n i s l x := by
    have d := H.cap_compatibleOnGenerators s l
    have u := H.cup_compatibleOnGenerators s l
    rw [d.comp u, (d.compFunctor u).split (SequenceMap.compatibleOnGenerators_identity ..)
        (H.detectsEnd_id _ _)
      (H.twist n i).loop, SequenceMap.traceMap_identity]
  left n i s l x :=
    H.neighboring_cap_cup s (by omega) (by omega) l (H.adjacent n i l).some.adjacent x
  right n i s l x :=
    H.neighboring_cap_cup (by omega) s l (by omega) (H.adjacent n i l).some.back x
  pair n i j s ij l x := by
    have u := H.cup_compatibleOnGenerators (n := n+1) s (by omega)
    have v := H.cup_compatibleOnGenerators (h := h) (by omega) l
    have w := H.cup_compatibleOnGenerators (h := h) (n := n+1) (i := j+2) (by omega) (by omega)
    have z := H.cup_compatibleOnGenerators s (ij.trans l)
    rw [u.comp v, w.comp z]
    exact (u.compFunctor v).flat_shiftedIso (w.compFunctor z)
      (H.detectsEnd_pair s ij l) (H.leftSquare n i j ij l).some.cupIso x
  cap_cup_left n i j s ij l x := by
    have u := H.cap_compatibleOnGenerators (n := n+1) s (by omega)
    have v := H.cup_compatibleOnGenerators (h := h) (n := n+1) (i := j+2) (by omega) (by omega)
    have w := H.cup_compatibleOnGenerators (s.trans ij) l
    have z := H.cap_compatibleOnGenerators s (ij.trans l)
    rw [u.comp v, w.comp z]
    exact (u.compFunctor v).flat_shiftedIso (w.compFunctor z)
      (H.detectsEnd_capCup i (s.trans ij) l) (H.leftSquare n i j ij l).some.capIso.symmZero x
  cap_cup_right n i j s ij l x := by
    have u := H.cap_compatibleOnGenerators (h := h) (n := n+1) (i := j+2) (by omega) (by omega)
    have v := H.cup_compatibleOnGenerators (n := n+1) s (by omega)
    have w := H.cup_compatibleOnGenerators s (ij.trans l)
    have z := H.cap_compatibleOnGenerators (s.trans ij) l
    rw [u.comp v, w.comp z]
    exact (u.compFunctor v).flat_shiftedIso (w.compFunctor z)
      (H.detectsEnd_capCup j s (ij.trans l)) (H.rightSquare n i j ij l).some.capIso.symmZero x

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

/-- Ordinary identity-coefficient trace space. -/
abbrev untwistedComplex (n) := traceComplex (idFunctor (H.completion n))

abbrev untwistedAction : TemperleyLiebAction 0 H.untwistedComplex := H.temperleyLiebAction 0

def traceInclusion (n) : ∀ h, (H.untwistedComplex n).H →ₗ[ℂ] Trace (H.partialTwist n h)
  | 0 => LinearMap.id
  | h+1 => transitionMap (H.twists n) h ∘ₗ traceInclusion n h

lemma traceInclusion_gr {x} (g : Morita.Homogeneous w x) :
    Morita.Homogeneous w (H.traceInclusion n h x) := by
  induction h with
  | zero => exact g
  | succ h ih => rw [traceInclusion,LinearMap.comp_apply]; exact transitionMap_gr (H.twists n) h ih

lemma preimage {x} (g : Morita.Homogeneous w x)
    (c : (H.temperleyLiebAction (h+1)).CupSpan w (start (h+1))
        (transitionMap (H.twists (n+1)) h x)) :
    ∃ y, (H.temperleyLiebAction h).CupSpan w (start h) y ∧
      transitionMap (H.twists (n+1)) h y = transitionMap (H.twists (n+1)) h x := by
  have l : start h ≤ start (h+1) := by cases h <;> simp [start]
  obtain ⟨y, r, e⟩ :=
    TemperleyLiebAction.CupSpan.preimage (R := H.temperleyLiebAction h)
      (R' := H.temperleyLiebAction (h+1)) (n := n)
    (transitionMap (H.twists _) h) (transitionMap (H.twists _) h) l le_rfl
    (fun _ s i => (H.cup_compatibleOnGenerators (h := h+1) s i).transition)
    (fun _ s i => (H.cap_compatibleOnGenerators (h := h+1) s i).transition)
    g c
  exact ⟨y, r.mono l, e⟩

def backward (n i) (e : i < 2*n) :
    TwistData.Adjacent (H.twist n (i+1)) (H.twist n i) :=
  let p := (H.adjacent n i e).some
  ⟨p.back, p.adjacent⟩

lemma first_kernel (low : VanishesBelow 0 (idFunctor (H.completion n)))
    {x : (H.untwistedComplex (n+1)).H} (g : Morita.Homogeneous w x) (tilt : totalDegree w < 2)
    (z : transitionMap (H.twists (n+1)) 0 x = 0) :
    H.untwistedAction.CupSpan w 0 x := by
  obtain ⟨m, c, rfl⟩ :=
    (H.twist n 0).zero_kernel (H.cup_concentrated _ _) (H.cap_concentrated _ _) low g tilt z
  exact TemperleyLiebAction.CupSpan.cup (R := H.untwistedAction) (i := 0) le_rfl
    (Nat.zero_le (2*n)) c

lemma adjacentPair_kernel (last : h < 2*n) {x} (g : Morita.Homogeneous w x)
    (z : transitionMap (H.twists (n+1)) (h+1) x = 0) :
    ∃ y, (H.temperleyLiebAction h).CupSpan w (start h) y ∧ transitionMap (H.twists (n+1)) h y =
      x := by
  have s : start h ≤ h+1 := by cases h <;> simp [start]
  obtain ⟨m, c, e⟩ := (H.twist n (h+1)).neighbor_kernel (H.twist n h)
    (H.cup_concentrated _ _) (H.cap_concentrated _ _) (H.backward _ _ last)
    (H.partialTwist (n+1) h) (H.partialTwist n h) (H.cup_compatibleOnGenerators s last).compatible.isClosedIso g z
  exact ⟨_, TemperleyLiebAction.CupSpan.cup s last c, e⟩

lemma kernel (low : VanishesBelow 0 (idFunctor (H.completion n)))
    (last : h ≤ 2*n) {x} (g : Morita.Homogeneous w x) (tilt : totalDegree w < 2)
    (z : H.traceInclusion (n+1) (h+1) x = 0) : H.untwistedAction.CupSpan w 0 x := by
  suffices aux : ∀ j, j ≤ 2*n → ∀ y,
      (H.temperleyLiebAction j).CupSpan w (start j) y →
      transitionMap (H.twists (n+1)) j (H.traceInclusion (n+1) j x - y) = 0 →
      H.untwistedAction.CupSpan w 0 x from
    aux _ last _ TemperleyLiebAction.CupSpan.zero (by rw [sub_zero]; exact z)
  intro j
  induction j with
  | zero =>
    intro _ y r e
    have ry : H.untwistedAction.CupSpan w 0 y := r
    rw [← sub_add_cancel x y]
    exact (H.first_kernel low (g.sub (ry.gr le_rfl)) tilt e).add ry
  | succ j ih =>
    intro l y r e
    obtain ⟨a, ra, p⟩ := H.adjacentPair_kernel l
      ((H.traceInclusion_gr (h := j+1) g).sub (r.gr le_rfl)) e
    have c : (H.temperleyLiebAction (j+1)).CupSpan w (start (j+1))
        (transitionMap (H.twists (n+1)) j (H.traceInclusion (n+1) j x - a)) := by
      rw [map_sub, p]
      change (H.temperleyLiebAction (j+1)).CupSpan _ _ (H.traceInclusion (n+1) (j+1) x - _)
      rwa [sub_sub_cancel]
    obtain ⟨b, rb, q⟩ := H.preimage ((H.traceInclusion_gr (h := j) g).sub (ra.gr le_rfl)) c
    exact ih (by omega) _ (ra.add rb) (by rw [←sub_sub, map_sub, q, sub_self])

lemma degreeZero_span (n) : H.untwistedAction.GeneratedByCups 0 (n+1) := by
  intro x g
  refine degreeZero_trace_induction x g TemperleyLiebAction.CupSpan.zero
    (fun _ _ => TemperleyLiebAction.CupSpan.add)
    (fun c _ h => h.smul c) ?_
  intro j
  obtain ⟨i, l, -, k, ⟨r⟩⟩ := H.generatedByCups n j
  rw [idClass_same ((H.completion _).concentrated j) (H.cup_concentrated n i k) (q := 0) r,
    ←mapFunctor_idClass (H.cup_concentrated n i) ((H.completion n).concentrated k)]
  exact TemperleyLiebAction.CupSpan.cup (R := H.untwistedAction) (Nat.zero_le i) l
    (idClass_gr ((H.completion n).concentrated k))

lemma degreeZero_detect {x : (H.untwistedComplex (n+1)).H} (g : Morita.Homogeneous 0 x)
    (z : ∀ i, i ≤ 2*n → mapFunctor (H.twist n i).cap x = 0) :
    x = 0 :=
  (H.degreeZero_span n x g).detect le_rfl (fun i _ => z i)

end TangleAction

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Sliding through the braid words. -/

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

abbrev doubleShift := TwistData.Adjacent.shift+TwistData.Adjacent.shift

/-- Outward to the end in rank n+1. -/
abbrev outgoingTwists (n : ℕ) := H.partialTwist (n+1) (2*n+1)

def returnTwist (n i : ℕ) : DGFunctor (H.completion (n+1)) (H.completion (n+1)) :=
  if i ≤ 2*n then (H.twist n i).twist ◇ returnTwist n (i+1) else H.outgoingTwists n
termination_by 2*n+1-i

lemma returnTwist_adjacentPair (l : i ≤ 2*n) :
    H.returnTwist n i = (H.twist n i).twist ◇ H.returnTwist n (i+1) := by rw [returnTwist,ite_eq_left l]

lemma returnTwist_last (n) : H.returnTwist n (2*n+1) = H.outgoingTwists n := by
  rw [returnTwist, ite_eq_right (by omega)]

def Slide (n i j : ℕ) (w : Algebra.Graded.KoszulDuality.Degree)
    (G : DGFunctor (H.completion n) (H.completion n)) (F : DGFunctor (H.completion (n+1))
        (H.completion (n+1))) :=
  Nonempty (FunctorRetract w (F ◇ (H.twist n i).cup) ((H.twist n j).cup ◇ G)) ∧
  Nonempty (FunctorRetract w ((H.twist n j).cap ◇ F) (G ◇ (H.twist n i).cap))

lemma Slide.comp {H : TangleAction A} {v t}
    {G₁ G₂ : DGFunctor (H.completion n) (H.completion n)}
    {F₁ F₂ : DGFunctor (H.completion (n+1)) (H.completion (n+1))}
    (h : H.Slide n i j w G₁ F₁) (l : H.Slide n j k v G₂ F₂) (e : w+v = t) :
    H.Slide n i k t (G₂ ◇ G₁) (F₂ ◇ F₁) :=
  ⟨⟨((h.1.some.postcompose F₂).trans (l.1.some.precompose G₁)).reTag e⟩,
   ⟨((l.2.some.precompose F₁).trans (h.2.some.postcompose G₂)).reTag (by rw [add_comm,e])⟩⟩

lemma slide_start (s : start h ≤ i) (l : i ≤ 2*n) :
    H.Slide n i i 0 (H.partialTwist n h) (H.partialTwist (n+1) h) := by
  obtain ⟨r, -⟩ := (H.cup_compatibleOnGenerators s l).compatible.isClosedIso
  obtain ⟨r', -⟩ := (H.cap_compatibleOnGenerators s l).compatible.isClosedIso
  exact ⟨⟨r.deformationRetract⟩, ⟨r'.symmZero.deformationRetract⟩⟩

lemma slide_high (ij : i ≤ j) (l : j ≤ 2*n) :
    H.Slide (n+1) i i 0 (H.twist n j).twist (H.twist (n+1) (j+2)).twist :=
  ⟨⟨(H.rightSquare _ _ _ ij l).some.twistIntertwiner.some.twistIso.deformationRetract⟩,
   ⟨(H.right_cap ij l).some.twistIntertwiner.some.twistIso.symmZero.deformationRetract⟩⟩

lemma slide_low (d : k+2 ≤ i) (l : i ≤ 2*(n+1)) :
    H.Slide (n+1) i i 0 (H.twist n k).twist (H.twist (n+1) k).twist := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  have e : k ≤ j := by omega
  have r : j ≤ 2*n := by omega
  exact ⟨⟨(H.leftSquare _ _ _ e r).some.twistIntertwiner.some.twistIso.deformationRetract⟩,
   ⟨(H.left_cap e r).some.twistIntertwiner.some.twistIso.symmZero.deformationRetract⟩⟩

lemma slide_down (l : i < 2*n) :
    H.Slide n (i+1) i TwistData.Adjacent.shift (idFunctor _)
      ((H.twist n (i+1)).twist ◇ (H.twist n i).twist) :=
  ⟨⟨(H.backward n i l).cupAlong⟩,
    ⟨(H.adjacent n i l).some.capAlong⟩⟩

lemma slide_cup (l : i < 2*n) :
    H.Slide n i (i+1) TwistData.Adjacent.shift (idFunctor _)
      ((H.twist n i).twist ◇ (H.twist n (i+1)).twist) :=
  ⟨⟨(H.adjacent n i l).some.cupAlong⟩,
   ⟨(H.backward n i l).capAlong⟩⟩

lemma slide_partialTwist (s : i ≤ h) (l : h ≤ 2*n+1) :
    H.Slide (n+1) (i+1) i TwistData.Adjacent.shift (H.partialTwist (n+1) h)
      (H.partialTwist (n+2) (h+2)) := by
  induction h, s using Nat.le_induction with
  | base =>
    have e : i < 2*(n+1) := by omega
    have t : start i ≤ i+1 := by cases i <;> simp [start]
    exact (H.slide_start t e).comp (H.slide_down e) (zero_add _)
  | succ j s ih =>
    exact (ih (by omega)).comp (H.slide_high s (by omega)) (add_zero _)

lemma slide_end (s : i ≤ 2*n+1) :
    H.Slide (n+1) (i+1) i TwistData.Adjacent.shift (H.outgoingTwists n) (H.outgoingTwists (n+1)) :=
  H.slide_partialTwist s le_rfl

lemma slide_returnTwist_high {h} (s : i ≤ h) (l : h ≤ 2*n+1) :
    H.Slide (n+1) (i+1) i TwistData.Adjacent.shift (H.returnTwist n h)
      (H.returnTwist (n+1) (h+2)) := by
  by_cases d : h ≤ 2*n
  · rw [H.returnTwist_adjacentPair d, H.returnTwist_adjacentPair (by omega : h+2 ≤ 2*(n+1))]
    exact (slide_returnTwist_high (h := h+1) (by omega) (by omega)).comp
      (H.slide_high s d) (add_zero _)
  obtain rfl : h=2*n+1 := by omega
  rw [returnTwist_last, show 2*n+1+2 = 2*(n+1)+1 by omega, returnTwist_last]
  exact H.slide_end s
termination_by 2*n+1-h

lemma slide_returnTwist {h} (s : h ≤ i) (l : i ≤ 2*n+1) :
    H.Slide (n+1) (i+1) (i+1) doubleShift (H.returnTwist n h) (H.returnTwist (n+1) h) := by
  by_cases d : h < i
  · rw [H.returnTwist_adjacentPair (by omega), H.returnTwist_adjacentPair (by omega : h ≤ 2*(n+1))]
    exact (slide_returnTwist (h := h+1) d l).comp
      (H.slide_low (k := h) (by omega) (by omega)) (add_zero _)
  obtain rfl : h=i := by omega
  have k : h < 2*(n+1) := by omega
  rw [H.returnTwist_adjacentPair (Nat.le_of_lt k), H.returnTwist_adjacentPair k]
  exact (H.slide_returnTwist_high le_rfl l).comp (H.slide_cup k)
    (show TwistData.Adjacent.shift+TwistData.Adjacent.shift = doubleShift from rfl)
termination_by i-h

end TangleAction

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
