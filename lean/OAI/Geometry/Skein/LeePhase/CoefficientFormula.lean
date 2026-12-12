import OAI.Geometry.Skein.Lee.ClosedRealization
import OAI.Geometry.Skein.LeePhase.OrientationSigns

/-!
Compute relative Lee coefficients on planar words from orientation signs and boundary color
changes. Cancel the sorting braids to obtain the formula on admissible words.
-/

namespace OAI.Geometry.Skein.LeePhase.OrientationGauge

open Function Equiv Fintype

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport LocalRelations RelativePhase
open Lee.ModFour hiding flipColoring
open Lee.Complexes.Matching (ThroughMatching Components SameEnds Coloring CompatiblePair)
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {M : Diagram.Resolution m n} {i : Position n}
open Sum

abbrev noRise (x y : Bool) := !(ColorChange.rises ⟨x, y⟩)

def relativeColoring (s p : Matching.State M) := zipColorings noRise s p

lemma left_relativeColoring (x y : Matching.State M) (i) :
    Diagram.sourceColors (relativeColoring x y) i = noRise (Diagram.sourceColors x i)
      (Diagram.sourceColors y i) := by
 let H(j) : Boundary.sourceColors (relativeColoring x y) j=noRise (Boundary.sourceColors x j) (Boundary.sourceColors y j):= by cases j<;>rfl
 exact H _

lemma right_relativeColoring (x y : Matching.State M) (i) :
    Diagram.targetColors (relativeColoring x y) i = noRise (Diagram.targetColors x i)
      (Diagram.targetColors y i) := by
 let H(j) : Boundary.targetColors (relativeColoring x y) j=noRise (Boundary.targetColors x j) (Boundary.targetColors y j):= by cases j<;>rfl
 exact H _

lemma split_relativeColoring {k} {W : Diagram.Resolution n k} (x y : Matching.State (M◆W)) :
    Boundary.components (relativeColoring x y) = (relativeColoring (Boundary.components x).1
        (Boundary.components y).1, relativeColoring (Boundary.components x).2
        (Boundary.components y).2) := by
 ext z<;> first| rfl| cases z<;>rfl

section unit
variable (z : Matching.State (trivialResolution (boundary n)))

lemma pairing_empty (P : Decomposition (trivialResolution (boundary n))) :
    P.boundaryEquiv = Equiv.refl _ := by
 ext i; let d := fun k : (boundary n).Points => decide (k = i); let x := P.components.coloringEquiv Bool (d, fun _ => true)
 have v : x.L = d := P.components.left_extend ..
 have F:x.R=x.L:=by erw [(Components.throughComponents ..).right_eq]; rfl
 have K := P.components.across x i; rw [F, v] at K; change P.boundaryEquiv i = i; simpa [d] using K

lemma orientationSign_empty : orientationSign z = 1 := by
 let P := Decomposition.choose (trivialResolution (boundary n));
 have F : LoopRecoloring z→ Unit := fun _ => ();
 have H : Nat.card (LoopRecoloring z) = 1 := by
    let : Subsingleton (LoopRecoloring z) :=
      ⟨fun i j => Subtype.ext (ThroughMatching.unique (Components.throughComponents (V := Empty)
              (Equiv.refl _)) (i.prop.1.trans j.prop.1.symm))⟩
    apply le_antisymm (Finite.card_le_one_iff_subsingleton.mpr ‹_›); rw [card_loopRecoloring P]; exact Nat.succ_le_of_lt (by positivity)
 have K : pairingSign P z = 1 := by
    have W (i j): coloredInversion P z i j =1:= by unfold coloredInversion inversionSign; rw [pairing_empty]; split_ifs<;> first|rfl| (simp only [Equiv.refl_apply] at *;omega)
    unfold pairingSign; simp only [W, Finset.prod_const_one, complexSign_one]
 have h : loopSign _ P z = 1 := by
    rw [loopSign, prod_σ]
    rw [card_loopRecoloring P] at H
    have l := Nat.pow_right_injective (by decide : 1 < 2) (H.trans (pow_zero _).symm)
    rw [l]; simp
 change boundarySign _ _ * (pairingSign P z*loopSign _ P z) = _
 rw [Tangle.identity_coloring_colors z, K, h, mul_one, mul_one]
 unfold boundarySign
 apply _root_.Even.neg_one_pow; simpa only [mul_add, mul_one] using Nat.even_mul_succ_self (evenFalseCount n (Boundary.targetColors z))

end unit

open Lee.Diagram.Position
/-- For a cup or cap, only spectator strands to the left of the selected pair contribute. -/
private lemma exponent_planar_step (i : Position n) (A B : Fin (n+2)→Bool) (f : OpKind)
    (m : f=.cap ∨ f=.cup) :
 let x(j : Fin (n+2)) : ColorChange := ⟨A j, B j⟩
 RelativePhase.localExponent f i x = ((if f=.cup then 1 else 0) + ∑ j : Fin n,
     (if noRise (A (Position.skipPair i j)) (B (Position.skipPair i j)) = false ∧ j.val <
       i.val then 1 else 0))*(x i.top).rises.toNat*2
 := by
 intro x
 have k(t) :
     RelativePhase.spectatorTerm f i x (Position.skipPair i t) =
       (if noRise (A (Position.skipPair i t)) (B (Position.skipPair i t)) = false ∧ t.val <
         i.val then 1 else 0)*(x i.top).rises.toNat*2 := by
    have l : Position.skipPair i t < i.top ↔ t.val < i.val := by unfold Position.skipPair; simp only [top,Fin.lt_def]; split_ifs<;>omega
    unfold RelativePhase.spectatorTerm; rw [ite_eq_right (by simp [Position.not_top i t, Position.not_bot i t])]; simp only [l]
    change spectatorExponent f _ _ _ _ _ _ =
      (if (Bool.not (ColorChange.rises (x (Position.skipPair i t)))) = false ∧ t.val <
        i.val then _ else _)*_*_
    rcases m with rfl|rfl<;>cases K:(x (Position.skipPair i t)).rises <;> by_cases H:t.val < i.val<;> simp only [spectatorExponent] <;> simp [*]
 unfold RelativePhase.localExponent
 rw [Permutation.gap_sum, show RelativePhase.spectatorTerm f i x (top i) = 0 from ite_eq_left
     (by simp), show RelativePhase.spectatorTerm f i x (bot i) = 0 from ite_eq_left (by simp)]
 simp_rw [k, ← Finset.sum_mul]; rw [Nat.zero_add]
 rcases m with rfl|rfl <;> simp [pairExponent,add_mul]

private lemma skip_cap_output {M : Diagram.Resolution m (n+2)}
    {x : Matching.State (M◆Diagram.capResolution i)} :
    Diagram.sourceColors (Boundary.components x).2 ∘ Position.skipPair i =
      Diagram.targetColors x := by
  rw [right_glue, cap_skip]

private lemma skip_cup_output (x : Matching.State (M◆Diagram.cupResolution i)) :
    Diagram.targetColors (Boundary.components x).2∘ Position.skipPair i = Diagram.targetColors
      (Boundary.components x).1 := by
  rw [matching_colors, cup_skip]

lemma relative_sign_cup (x y : Matching.State (M◆Diagram.cupResolution i)) :
    orientationSign (relativeColoring x y) = orientationSign (relativeColoring
        (Boundary.components x).1 (Boundary.components y).1)*I ^ RelativePhase.localExponent .cup i
      (fun z => ⟨Diagram.targetColors (Boundary.components x).2 z, Diagram.targetColors
          (Boundary.components y).2 z⟩) := by
 let K := relativeColoring x y
 let D := Diagram.targetColors (Boundary.components x).2; let B := Diagram.targetColors (Boundary.components y).2
 change orientationSign K = _ * I^ RelativePhase.localExponent OpKind.cup i (fun z => ⟨D z, B z⟩)
 have t := planSign_cup (Decomposition.choose M) (Decomposition.choose _) K
 unfold orientationSign; rw [t]; change planSign _ _ (Boundary.components (relativeColoring x y)).1 * _ = planSign _ _ _ * _; rw [split_relativeColoring, exponent_planar_step i D B _ (Or.inr rfl)];
 congr 1
 rw [I_pow_double]
 have v :
     Diagram.targetColors (relativeColoring x y) = Diagram.targetColors
       (Boundary.components (relativeColoring x y)).2 :=
   right_glue ..
 let f (z : Fin n) := noRise (D (Position.skipPair i z)) (B (Position.skipPair i z)); let P z := (⟨D z, B z⟩ : ColorChange).rises
 have h: Diagram.targetColors (relativeColoring x y) (top i)= (!P (top i)):= by rw [v,split_relativeColoring]; exact right_relativeColoring ..
 have r :
     ∀z, Diagram.targetColors (relativeColoring (Boundary.components x).1 (Boundary.components y).1)
       z = f z := by
   intro z; rw [right_relativeColoring]; exact congrArg₂ noRise (congrFun (skip_cup_output x) z).symm (congrFun (skip_cup_output y) z).symm

 change (if Diagram.targetColors (relativeColoring x y) _ = false then _ else _) =
   (-1 : ℂ)^(((if OpKind.cup = OpKind.cup then 1 else 0) +∑ j : Fin n, if f j = false ∧ j.val <
       i.val then 1 else 0)*(P (top i)).toNat)
 rw [h]; cases H : P (top i)<;> simp only [Bool.not_false, Bool.not_true, ite_false, Bool.true_eq_false, ite_true, Bool.toNat_true, Bool.toNat_false]
 · simp
 rw [Nat.mul_one]; congr 2
 unfold priorFalseCount

 simp_rw [r]

lemma relative_sign_cap {M : Diagram.Resolution m (n+2)}
    (x y : Matching.State (M◆Diagram.capResolution i)) :
    orientationSign (relativeColoring x y) = orientationSign (relativeColoring
        (Boundary.components x).1 (Boundary.components y).1)*I^RelativePhase.localExponent .cap i
      (fun z => ⟨Diagram.sourceColors (Boundary.components x).2 z, Diagram.sourceColors
          (Boundary.components y).2 z⟩) := by
 let A := Diagram.sourceColors (Boundary.components x).2; let B := Diagram.sourceColors (Boundary.components y).2; let X z : ColorChange := ⟨A z, B z⟩;let z := relativeColoring x y
 change orientationSign (relativeColoring x y) = _* I^ RelativePhase.localExponent .cap i X
 rw [sign_cap, split_relativeColoring]
 erw [exponent_planar_step i A B OpKind.cap (Or.inl rfl)]; congr 1; rw [I_pow_double]
 let f (t : Fin n) := noRise (A (Position.skipPair i t)) (B (Position.skipPair i t))
 have h (t) : Diagram.targetColors z t = f t :=
   Eq.trans (right_relativeColoring ..) (congrArg₂ noRise
       (congrFun (skip_cap_output (x := x)) t).symm (congrFun (skip_cap_output (x := y)) t).symm)
 change (if Diagram.sourceColors (relativeColoring (Boundary.components x).2
       (Boundary.components y).2) _ then 1 else (-1 : ℂ)^priorFalseCount _ i z) =
   (-1 : ℂ)^(((if OpKind.cap = OpKind.cup then 1 else 0) +∑ j : Fin n, if f j = false ∧ j.val <
       i.val then 1 else 0)*(X (top i)).rises.toNat)
 rw [show Diagram.sourceColors (relativeColoring (Boundary.components x).2
       (Boundary.components y).2) (top i) = (!(X (top i)).rises) from left_relativeColoring ..]
 cases (X (top i)).rises
 · simp
 simp only [show ¬OpKind.cap = OpKind.cup from (by decide), Bool.not_true, Bool.false_eq_true,
     ite_false, Bool.toNat_true, Nat.zero_add, mul_one]
 unfold priorFalseCount; simp_rw [h]

end

end OAI.Geometry.Skein.LeePhase.OrientationGauge

namespace OAI.Geometry.Skein.LeePhase.OrientationGauge

open Function Equiv Fintype

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport LocalRelations RelativePhase
open Lee.ModFour hiding flipColoring
open Lee.Complexes.Matching (ThroughMatching Components SameEnds Coloring CompatiblePair)
open scoped Matrix Classical
noncomputable section
variable {A B C : OrientedBoundary} {v : Word A B}

def planarPhase (b : Lee.BasedTangle.BasedResolution A.basedBoundary B.basedBoundary)
    (x : b.basedComplex.IsolatedState) :=
  orientationSign (M := (b.resolution : Diagram.Resolution A.n B.n))
    (relativeColoring b.baseState x.val.2)

def HasPlanarPhase (v : Word A B) : Prop :=
  ∃ (b : Lee.BasedTangle.BasedResolution A.basedBoundary B.basedBoundary)
    (r : BasedEquiv v.basedComplex b.basedComplex), ∀i, RelativePhase.phase v i =
    normalizedScalar r i * planarPhase (A := A) (B := B) b (r.equiv i)

lemma hasPlanarPhase_nil : HasPlanarPhase (Word.nil A) := by
 let b := BasedTangle.identityResolution A.basedBoundary
 refine ⟨b, BasedEquiv.refl _, fun i => ?_⟩
 change RelativePhase.phase (Word.nil A) i = normalizedScalar
   (StateEquiv.refl b.basedComplex).basedEquiv i *_
 erw [pack_gauge, planarPhase, orientationSign_empty]
 unfold RelativePhase.phase;rw [wordExponent];simp

private lemma gauge_hcomp {i0} {j0} {k0} {i j : BasedComplex i0 j0} {m n : BasedComplex j0 k0}
    (p : BasedEquiv i j) (q : BasedEquiv m n) (x : (i⋆m).IsolatedState) :
      normalizedScalar (p.horizontalComp q) x = normalizedScalar p (i.fst m x)*normalizedScalar q
        (i.snd m x) := by
 have H (x) :
     equivScalar (p.horizontalComp q) x = equivScalar p (i.fst m x)*equivScalar q (i.snd m x) := by
   unfold equivScalar; let r := p.horizontalComp q
   have t : j.fst n (r.equiv x) = p.equiv (i.fst m x) := BasedComplex.fst_glue ..
   have k : j.snd n (r.equiv x) = q.equiv (i.snd m x) := BasedComplex.snd_glue ..
   change tensorMap 0 p.homotopyEquiv.forward q.homotopyEquiv.forward (r.equiv x).val x.val = _
   erw [tensorMap_at]; erw [zero_mul, χ_zero, one_mul]
   exact congrArg₂ (·*·) (congrArg (fun z => p.homotopyEquiv.forward (z : j.IsolatedState).val
         (i.fst m x).val) t) (congrArg (fun z => q.homotopyEquiv.forward (z : n.IsolatedState).val
         (i.snd m x).val) k)
 unfold normalizedScalar; rw [H, H, div_mul_div_comm, show i.fst m (i⋆m).baseState = i.baseState from BasedComplex.fst_glue .., show i.snd m (i⋆m).baseState = m.baseState from BasedComplex.snd_glue ..]

private lemma gauge_contract {I0} {J} {K0} {M : Lee.BasedTangle.BasedResolution I0 J} {N : Lee.BasedTangle.BasedResolution J K0}
    (v) :
    normalizedScalar (composeBasedEquiv M N) v = 1 := by
 unfold normalizedScalar
 have s (x) : equivScalar (composeBasedEquiv M N) x = 1 := by
    let X := compositionEquiv M N
    change X.forwardMap (X.stateEquiv x.val) x.val = 1
    erw [GradedEquiv.forward_apply];rfl
 rw [s, s, div_one]

set_option backward.isDefEq.respectTransparency false in
private lemma extend_phase {b : Lee.BasedTangle.BasedResolution A.basedBoundary B.basedBoundary} {r : Step B C}
    {d : Lee.BasedTangle.BasedResolution B.basedBoundary C.basedBoundary}
     (_ : v.basedComplex.IsolatedState→b.basedComplex.IsolatedState)(u :
         BasedEquiv v.basedComplex b.basedComplex)(q : BasedEquiv r.basedComplex d.basedComplex)
     (h : ∀i, RelativePhase.phase v i = normalizedScalar u i*planarPhase (A := A) (B := B) b
         (u.equiv i))
     (e : ∀i, normalizedScalar q i = 1)
     (t : ∀ i : (b.basedComplex⋆d.basedComplex).IsolatedState, let j := q.equiv.symm (b.basedComplex.snd d.basedComplex i); planarPhase (A := A) (B := C) (composeResolutions b d) ((composeBasedEquiv b d).equiv i) =
        planarPhase (A := A) (B := B) b (b.basedComplex.fst d.basedComplex i)*I^stepExponent r r.basedComplex.baseState.val j.val)
          : HasPlanarPhase (v.cat (LocalRelations.singleton r)) := by
 let M := r.basedComplex
 let P := LocalRelations.singleton r
 let U := BasedTangle.rightUnitor M;
 let X := U.trans q
 let s := composeBasedEquiv b d
 let f := u.horizontalComp X
 let S := v.concatEquiv P
 let N := (S.basedEquiv.symm.trans f).trans s
 refine ⟨composeResolutions b d, N, fun x => ?_⟩
 obtain ⟨j, rfl⟩ := (v.concatEquiv (LocalRelations.singleton r)).basedEquiv.equiv.surjective x
 have k : S.basedEquiv.symm.equiv ((v.concatEquiv _).basedEquiv.equiv j) = j :=
   Equiv.symm_apply_apply ..
 erw [phase_append, normalizedScalar_trans, normalizedScalar_trans,
     show normalizedScalar S.basedEquiv.symm _ = 1 from RelativePhase.pack_gauge S.symm _, k]
 let l := v.basedComplex.fst P.basedComplex j
 let m := v.basedComplex.snd P.basedComplex j
 change RelativePhase.phase v l * RelativePhase.phase P m = ((1*normalizedScalar f j) *
     normalizedScalar s (f.equiv (S.basedEquiv.symm.equiv (S.basedEquiv.equiv j))))* planarPhase
   (A := _) (B := _) (composeResolutions b d)
   (s.equiv (f.equiv (S.basedEquiv.symm.equiv (S.basedEquiv.equiv j))))
 erw [k, show normalizedScalar s _ = 1 from gauge_contract _, t (f.equiv j),
       show b.basedComplex.fst d.basedComplex (f.equiv j) = u.equiv l from BasedComplex.fst_glue ..,
       show q.equiv.symm (b.basedComplex.snd d.basedComplex (f.equiv j)) = U.equiv m from (by rw [show b.basedComplex.snd d.basedComplex (f.equiv j) = X.equiv m from BasedComplex.snd_glue ..];exact q.equiv.symm_apply_apply _), show normalizedScalar f j = normalizedScalar u l*normalizedScalar X m from OrientationGauge.gauge_hcomp u X j, h,
       normalizedScalar_trans, e, show normalizedScalar U _ = 1 from pack_gauge (StateEquiv.rightUnitor _) _]
 have l :
     RelativePhase.phase P m = I^stepExponent r r.basedComplex.baseState.val (U.equiv m).val := by
    change I^wordExponent (.cons r (.nil C)) _ _ = _;rw [wordExponent, wordExponent]
    erw [Nat.add_zero (stepExponent r _ _)]
    have s :
        @firstState _ _ _ (M.complex) ((unit C.basedBoundary).complex)
          ((M⋆unit C.basedBoundary).baseState.val) = M.baseState.val :=
      first_glueStates ..
    apply congrArg; exact congrArg₂ (stepExponent r) s rfl
 rw [l];ring

section
variable (u : v.basedComplex.IsolatedState)

lemma hasPlanarPhase_snoc (r : Step B C) (l : PlanarStep r) (h : HasPlanarPhase v) :
    HasPlanarPhase (v.cat (LocalRelations.singleton r)) := by
 obtain ⟨X, p, c⟩ := h

 cases l with
 | @cup n i x y d =>
   let f := Step.cup i x y d
   let V := f.basedComplex
   let T : BasedResolution (⟨n, x⟩ : OrientedBoundary).basedBoundary (⟨n+2, y⟩ : OrientedBoundary).basedBoundary := {resolution := ((Diagram.cupResolution i) : _), baseState := V.baseState.val.2, pre := V.left, post := V.right}
   let r := BasedEquiv.ofThin (M := V) (N := T.basedComplex) (HomotopyEquiv.refl _) (Step.orientationData _|>.thin) (BraidConjugation.narrow (d := T) (by rw [counts_cup]; exact multiplicityFree_cup _))
   have w(i : V.IsolatedState) : (r.equiv i).val = i.val := by
     have s := r.nonzero i; change (1 : T.basedComplex.complex.Matrices T.basedComplex.complex) _ _ ≠ 0 at s
     exact Classical.byContradiction fun e => s (Matrix.one_apply_ne e)
   refine extend_phase (fun i => p.equiv i) p r c ?_ ?_
   · intro i; unfold normalizedScalar equivScalar; erw [w i, w V.baseState]; change (1 : V.complex.Matrices V.complex) _ _ / (1 : V.complex.Matrices V.complex) V.baseState.val V.baseState.val = _;erw [Matrix.one_apply_eq, Matrix.one_apply_eq];exact div_one _
   intro j; let t := Word.cons f (.nil _)
   have w(q:T.basedComplex.IsolatedState): (r.equiv.symm q).val=q.val:=by obtain ⟨q,rfl⟩:=r.equiv.surjective q; rw [r.equiv.symm_apply_apply]; exact (w q).symm
   change orientationSign (relativeColoring (glueColorings X.baseState T.baseState _) j.val.2) = _
   erw [relative_sign_cup, components_glue];

   have Q :
       (r.equiv.symm (X.basedComplex.snd T.basedComplex j)).val =
         (X.basedComplex.snd T.basedComplex j).val := w _

   erw [Q, stepExponent]
   rfl
 | @cap n i x y d =>
   let f := Step.cap i x y d
   let V := f.basedComplex
   let T : BasedResolution (⟨n+2, y⟩ : OrientedBoundary).basedBoundary (⟨n, x⟩ : OrientedBoundary).basedBoundary := {resolution := ((Diagram.capResolution i) : _), baseState := V.baseState.val.2, pre := V.left, post := V.right}
   let r := BasedEquiv.ofThin (M := V) (N := T.basedComplex) (HomotopyEquiv.refl _) (Step.orientationData _|>.thin) (BraidConjugation.narrow (d := T) (by rw [counts_cap]; exact multiplicityFree_cap _))
   have w(i : V.IsolatedState) : (r.equiv i).val = i.val := by
     have s := r.nonzero i; change (1 : T.basedComplex.complex.Matrices T.basedComplex.complex) _ _ ≠ 0 at s
     exact Classical.byContradiction fun e => s (Matrix.one_apply_ne e)
   refine extend_phase (fun i => p.equiv i) p r c ?_ ?_
   · intro i; unfold normalizedScalar equivScalar; erw [w i, w V.baseState]; change (1 : V.complex.Matrices V.complex) _ _ / (1 : V.complex.Matrices V.complex) V.baseState.val V.baseState.val = _;erw [Matrix.one_apply_eq, Matrix.one_apply_eq];exact div_one _
   intro j; let t := Word.cons f (.nil _)
   have w(q:T.basedComplex.IsolatedState): (r.equiv.symm q).val=q.val:=by obtain ⟨q,rfl⟩:=r.equiv.surjective q; rw [r.equiv.symm_apply_apply]; exact (w q).symm
   change orientationSign (relativeColoring (glueColorings X.baseState T.baseState _) j.val.2) = _
   erw [relative_sign_cap, components_glue];

   have Q :
       (r.equiv.symm (X.basedComplex.snd T.basedComplex j)).val =
         (X.basedComplex.snd T.basedComplex j).val := w _

   erw [Q, stepExponent]
   rfl

end

private theorem hasPlanarPhase_append {W : Word B C} (r : PlanarWord W) (V : HasPlanarPhase v) :
    HasPlanarPhase (v.cat W) := by
 induction r generalizing A with
 | nil=> rw [Word.cat_nil]; exact V
 | @cons A B C t b s r g=>
   let w := hasPlanarPhase_snoc _ s V
   let W := g w
   rw [Word.cat_assoc] at W;exact W

lemma hasPlanarPhase_of_planar (h : PlanarWord v) : HasPlanarPhase v :=
  hasPlanarPhase_append h (hasPlanarPhase_nil (A := _))

end

end OAI.Geometry.Skein.LeePhase.OrientationGauge

namespace OAI.Geometry.Skein.LeePhase.OrientationGauge

open Function Equiv Fintype

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport LocalRelations RelativePhase Lee.BasedTangle.BasedResolution
open Lee.ExtremalSupport.SupportParity Lee.ExtremalSupport.SupportParity.FreeCoordinates
  Lee.ExtremalSupport.Transport Lee.BasedTangle.SupportTransport
open Lee.ModFour hiding flipColoring
open Lee.Complexes.Matching (ThroughMatching Components SameEnds Coloring CompatiblePair boundaryFactor)
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {A B : OrientedBoundary}
open Sum
section
variable {Z : Type}[Fintype Z]

def flipCount (p x : Z→Bool) := ∑ z, if x z = p z then 0 else (1 : ℕ)

omit [Fintype Z] in
private lemma root_ratio (u x : Bool) :
    leeRoot x = I^(if x = u then 0 else (1 : ℕ))*Lee.sign (noRise u x)*leeRoot u := by
 cases u <;> cases x<;> norm_num [leeRoot, I, Lee.sign, noRise, ColorChange.rises, pow_succ]; rw [← mul_assoc];simp

omit [Fintype Z] in
private lemma factor_ratio (u x : Bool) :
    (Lee.sign x*Lee.sign u) * factor false x/(factor false u) =
      I^(if x = u then 0 else (1 : ℕ))*Lee.sign (noRise u x) := by
 rw [factor_unit, factor_unit, root_ratio u x]; cases x<;>cases u<;>norm_num [Lee.sign, noRise, ColorChange.rises, I] <;> field_simp

lemma loop_weight_ratio (u x : Z→Bool) :
    SupportParity.relativeSign x u * (monomial (fun _ : Z => false) x / monomial
        (fun _ : Z => false) u) = I^flipCount u x * ∏ i, Lee.sign (noRise (u i) (x i)) := by
 unfold monomial SupportParity.relativeSign sgn
 rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
 simp_rw [← mul_div_assoc, factor_ratio]
 rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum];rfl

lemma boundary_weight_ratio (u x : Z→Bool) :
    Matching.boundaryFactor x /Matching.boundaryFactor u = I^flipCount u x * ∏ i,
      Lee.sign (noRise (u i) (x i)) := by
 unfold Matching.boundaryFactor
 rw [←Finset.prod_div_distrib];
 have h(z:Z) : leeRoot (x z) / leeRoot (u z) = I^(if x z=u z then 0 else (1:ℕ))*Lee.sign (noRise (u z) (x z)) := by rw [root_ratio (u z) (x z),mul_div_cancel_right₀ _ (leeRoot_ne_zero _)]
 simp_rw [h]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum];rfl

lemma card_flipSet (z p : Z→Bool) : (flipSet z p).card = flipCount p z := by
 unfold flipSet flipCount
 exact eq_comm.mp (by rw [show (fun z_1 => if z z_1 = p z_1 then 0 else (1 : ℕ)) = (fun v => if z v ≠ p v then 1 else 0) from funext fun x => by by_cases h : z x = p x<;>simp [h], ← Finset.sum_filter]; simp)

end

section
variable {I J : BasedBoundary} {M N : BasedComplex I J}

def boundaryFlips (M : BasedComplex I J) (x : M.IsolatedState) :=
  flipCount (M.leftColors M.baseState) (M.leftColors x)+ flipCount (M.rightColors M.baseState)
    (M.rightColors x)

abbrev halfFlips (M : BasedComplex I J) (x : M.IsolatedState) : Nat := boundaryFlips M x/2

lemma boundaryFlips_map (u : BasedEquiv M N) (x : M.IsolatedState) :
    boundaryFlips M x = boundaryFlips N (u.equiv x) := by
 unfold boundaryFlips
 rw [(show M.leftColors M.baseState = I.base from M.left), (show N.leftColors N.baseState =
       I.base from N.left), (show M.rightColors _ = J.base from M.right),
     (show N.rightColors _ = J.base from N.right), (u.compatible_image _).1,
     (u.compatible_image _).2]

lemma left_flips_eq_right (M : BasedComplex I J) (h : BijectiveEnds M) (x : M.IsolatedState) :
    flipCount (M.leftColors M.baseState) (M.leftColors x) = flipCount (M.rightColors M.baseState)
      (M.rightColors x) := by
 let e := Equiv.ofBijective (M.leftColors) h.left
 let f := Equiv.ofBijective (M.rightColors) h.right
 have p := card_interval_map e (i := M.nand) (j := BasedTangle.pointwiseNand (M.leftColors M.baseState)) (fun i j => by change BasedTangle.leftColors _ = BasedTangle.pointwiseNand (BasedTangle.leftColors _) _ _; rw [M.left]; exact M.nandL ..) x
 have q := card_interval_map f (i := M.nand) (j := BasedTangle.pointwiseNand (M.rightColors M.baseState)) (fun i j => by change BasedTangle.rightColors _ = BasedTangle.pointwiseNand (BasedTangle.rightColors _) _ _; rw [M.right]; exact M.nandR ..) x
 rw [card_interval, card_flipSet] at p q
 exact Nat.pow_right_injective (by decide : 1 < 2) (p.symm.trans q)

lemma boundaryFlips_prefix {K} {U : BasedComplex J K} (v : BijectiveEnds U)
    (x : (M⋆U).IsolatedState) :
    boundaryFlips M (M.fst U x) = boundaryFlips (M⋆U) x := by
 unfold boundaryFlips
 let s := (M⋆U).baseState
 have A(o : (M⋆U).IsolatedState) : (M⋆U).leftColors o = M.leftColors (M.fst U o) :=
   (BasedTangle.colors_comp _).1
 have B(o : (M⋆U).IsolatedState) : (M⋆U).rightColors o = U.rightColors (M.snd U o) :=
   (BasedTangle.colors_comp _).2
 rw [A, A, B, B, show M.fst _ (M⋆U).baseState = M.baseState from BasedComplex.fst_glue ..,
     show M.snd _ (M⋆U).baseState = U.baseState from BasedComplex.snd_glue ..,
     ←left_flips_eq_right U v]
 erw [show M.rightColors _ = U.leftColors U.baseState from M.right.trans U.left.symm,
     M.middle_colors_eq ..]

lemma boundaryFlips_suffix {K} {V : BasedComplex K I} (v : BijectiveEnds V)
    (x : (V⋆M).IsolatedState) :
    boundaryFlips M (V.snd M x) = boundaryFlips (V⋆M) x := by
 unfold boundaryFlips
 have A(o : (V⋆M).IsolatedState) : (V⋆M).leftColors o = V.leftColors (V.fst M o) :=
   (BasedTangle.colors_comp _).1
 have B(o : (V⋆M).IsolatedState) : (V⋆M).rightColors o = M.rightColors (V.snd M o) :=
   (BasedTangle.colors_comp _).2
 erw [A (V⋆M).baseState, A x, B (V⋆M).baseState, B x, show V.fst _ (V⋆M).baseState =
     V.baseState from BasedComplex.fst_glue .., show V.snd _ (V⋆M).baseState =
     M.baseState from BasedComplex.snd_glue .., left_flips_eq_right V v,
     show M.leftColors M.baseState = V.rightColors V.baseState from M.left.trans V.right.symm,
     V.middle_colors_eq ..]

end
section
variable {d n : Lee.BasedTangle.BasedResolution A.basedBoundary B.basedBoundary}

lemma boundaryFlips_planar (a : d.basedComplex.IsolatedState) :
    boundaryFlips d.basedComplex a = 2*flipCount d.baseState.L (d.coloring a).L := by
 let x := d.baseState;let y := d.coloring a
 unfold boundaryFlips
 change flipCount (Boundary.sourceColors x) (Boundary.sourceColors y)+flipCount
   (Boundary.targetColors x) (Boundary.targetColors y) = 2*_
 have g : flipCount x.L y.L = flipCount x.R y.R := by
    unfold flipCount;let i := Decomposition.choose d.resolution;rw [← i.boundaryEquiv.sum_comp]; refine Finset.sum_congr rfl fun a _ => ?_;rw [← i.components.across, ← i.components.across]
 rw [two_mul, show d.coloring a = y from rfl, show d.baseState = x from rfl]; nth_rw 2 [g]
 unfold flipCount; simp only [Fintype.sum_sum_type]

 unfold Boundary.sourceColors Boundary.targetColors; simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply];
 refine (show ∀ i j k l : ℕ, (i+j)+(k+l) = (i+l)+(k+j) by intros; omega) _ _ _ _ |>.trans ?_
 congr!

end

variable (d n : Lee.BasedTangle.BasedResolution A.basedBoundary B.basedBoundary)
variable {Z : d.basedComplex.CompatiblePairs n.basedComplex→Prop}

private lemma planSign_product_glued {k} {l} (M N : Diagram.Resolution k l) (P : Decomposition M)
    (Q : Decomposition N) (x : Colors (ClosedComponents P Q)) (a : Colors (ClosedComponents P Q)) :
   let z := ClosedColoring.fromComponents P Q x; let α0 := ClosedColoring.fromComponents P Q a
   let v :=
     planSign M P (relativeColoring α0.source z.source) * planSign N Q
       (relativeColoring α0.target z.target)
   v = (∏ i, Lee.sign (noRise (a i) (x i))) *(∏ i, Lee.sign (noRise (α0.source.L i)
         (z.source.L i))) := by
 classical
 intro z p v
 let c (i : ClosedComponents P Q) := noRise (a i) (x i)
 have J :
     (ClosedColoring.fromComponents P Q c).source = relativeColoring p.source z.source ∧
       (ClosedColoring.fromComponents P Q c).target = relativeColoring p.target z.target := by
    let B := ClosedColoring.componentCoordinates P Q
    let m := B.equiv (ClosedComponents P Q) id
    have l (s : Colors (ClosedComponents P Q)) :
        ClosedColoring.fromComponents P Q s = m.recolor s :=
      Lee.ColoringSystem.NaturalEquiv.natural B s id
    unfold z p
    rw [l, l x, l a]; exact ⟨rfl, rfl⟩
 unfold v
 have t := Orientation.compensate P Q c
 rw [planSign_product P Q]
 · rw [←J.1, ←J.2]; rw [t, J.1]; rfl
 rw [←J.1, ←J.2]; exact ⟨(ClosedColoring.fromComponents P Q c).left_eq, (ClosedColoring.fromComponents P Q c).right_eq⟩

lemma turns_transport {i j X Y : BasedBoundary} {u u' : BasedComplex i j} {v w : BasedComplex X Y}
    (r : Lee.BasedTangle.SupportTransport u u' v w) (x : u.CompatiblePairs u') (S : u.CompatiblePairs u'→Prop) :
    ambientRank x = ambientRank (r.pairs x) ∧ supportRank S x = supportRank
      (S ∘ (Equiv.ofBijective _ r.bijective).symm) (r.pairs x) := by
 let R := Equiv.ofBijective _ r.bijective
 unfold ambientRank supportRank
 have W : x = x := rfl
 exact ⟨congrArg _ (card_interval_map R r.nand x), congrArg _ (card_restrictedInterval_map R r.nand
       (h := fun k => iff_of_eq (congrArg S (R.symm_apply_apply k).symm)) x)⟩

private lemma grade_sum (i j k : ℕ) : (-1 : ℂ)^j * I^i*I^k = ModFour.phase ((i : ℤ)-2*j+k) := by
 unfold ModFour.phase
 rw [show (i : ℤ)-2*j+k =
     (i :
       ℤ)+k-2*j by omega, zpow_sub₀ Complex.I_ne_zero, zpow_add₀ Complex.I_ne_zero, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast]
 rw [show Complex.I^(2 : ℤ) = -1 from Complex.I_sq]
 apply (eq_div_iff _).2
 · rw [show (-1 : ℂ)^j*I^i*I^k*(-1)^j = I^i*I^k*((-1)^j*(-1)^j) from (by ring), ← mul_pow]; simp
 exact pow_ne_zero _ (by norm_num)

theorem planar_coeff_ratio {q : ℤ} (u : SupportDegree d.basedComplex n.basedComplex
      (boundaryCard A.basedBoundary B.basedBoundary) q Z)
   {f : d.basedComplex.complex.Matrices n.basedComplex.complex}(h : f ∈
       Hom d.basedComplex.complex n.basedComplex.complex 0 q)(z : ∀x, atBoth f x ≠ 0→Z x)
   (x : d.basedComplex.CompatiblePairs n.basedComplex)(t : Z x) :
 atBoth f x = atBoth f (d.basedComplex.basePair n.basedComplex) * ModFour.phase
   ((ambientRank x : ℤ)-2* supportRank Z x+halfFlips d.basedComplex x.val.1) *
   planarPhase (A := A) (B := B) d x.val.1 * planarPhase (A := A) (B := B) n x.val.2 := by
 classical
 let P := Decomposition.choose d.resolution;let Q := Decomposition.choose n.resolution
 let B0 := ClosedColoring.componentCoordinates P Q
 let k := (label B0).symm x; have w : label B0 k = x := (label B0).apply_symm_apply x
 let C := FreeCoordinates.supportPartition B0 q u
 let Y := baseColoring B0
 have y0 : label B0 Y = d.basedComplex.basePair n.basedComplex := (label B0).apply_symm_apply _
 have μ : A.n = A.n := rfl
 let g : Z (label B0 k) := w.symm ▸ t
 have E := proportional_minimalAmplitude B0 u f h z C.toPartition k
 have R :
     C.minimalAmplitude k / C.minimalAmplitude (baseColoring B0) = dependentSign C k *
       (monomial (fun _ => false) k/monomial _ Y) :=
   minimalAmplitude_ratio C k g

 have G :
     atBoth f x = atBoth f (d.basedComplex.basePair n.basedComplex)* dependentSign C k*(monomial
         (fun _ => false) k/monomial (fun _ => false) Y)*(ExtremalSupport.boundaryFactor B0
         k/ExtremalSupport.boundaryFactor B0 Y) := by
      unfold ExtremalSupport.boundaryFactor
      change atBoth f _ /Matching.boundaryFactor (B0.equiv _ k).source.L * C.minimalAmplitude Y =
        C.minimalAmplitude k * (atBoth f (label B0 Y)/Matching.boundaryFactor
          (B0.equiv _ Y).source.L) at E
      rw [w, y0] at E
      let L := atBoth f x;let X := atBoth f (d.basedComplex.basePair n.basedComplex)
      rw [mul_assoc (atBoth f ..), ← R]
      change _ = X * (C.minimalAmplitude k/C.minimalAmplitude Y) *
        (Matching.boundaryFactor _ /Matching.boundaryFactor _)
      have H : C.minimalAmplitude Y ≠ 0 :=
        (C.minimalAmplitude_ne_zero_iff Y).mpr (show Z (label B0 Y) from y0.symm ▸ u.basePair)
      field_simp at E ⊢
      exact E
 rw [G]
 let v : Z (label B0 Y) := y0 ▸ u.basePair
 rw [FreeCoordinates.dependentSign_eq_mul]

 have χ' : ((label B0) k).val = x.val := congrArg Subtype.val w
 have Θ := v
 have l0 : freeSign C k = (-1 : ℂ)^(supportRank Z x) := by
    rw [← w, freeSign_eq_pow, supportRank]
    let W := (Z ∘ label B0)
    rw [← card_restrictedInterval_map (label B0) (BasedResolution.nand B0) (show ∀x,
          W x ↔ Z ((label B0) x) from fun _ => Iff.rfl) k,
        card_restrictedInterval C k g (fun _ _ q t=> by erw [Function.comp_apply,BasedResolution.nand]; exact u.nand q t),Nat.log_pow (by decide :1<2)]
 have H: ambientRank x=flipCount Y k:= by rw [← w, ambientRank,← card_interval_map (label B0) (BasedResolution.nand B0) k,card_interval,Nat.log_pow (by decide:1<2),card_flipSet]
 have E0 : (B0.equiv _ k).source = x.val.1.val.snd := congrArg (fun z => d.coloring z.val.1) w
 have E1 : (B0.equiv _ k).target = x.val.2.val.snd := congrArg (fun z => n.coloring z.val.2) w
 have B00 : (B0.equiv _ Y).source = d.baseState := congrArg (fun z => d.coloring z.val.1) y0
 have B01 : (B0.equiv _ Y).target = n.baseState := congrArg (fun z => n.coloring z.val.2) y0
 rw [l0, H, mul_assoc (atBoth f _), mul_assoc ((-1 : ℂ)^_), loop_weight_ratio]
 unfold ExtremalSupport.boundaryFactor; rw [boundary_weight_ratio, E0, B00]
 unfold planarPhase orientationSign
 let M :=
   planSign_product_glued (show Diagram.Resolution A.n B.n from d.resolution) n.resolution P Q k Y
 dsimp only at M
 change planSign _ P (relativeColoring _ _) * planSign _ Q (relativeColoring _ _) =
   (∏ i, Lee.sign (noRise (Y i) (k i))) * ∏ i, Lee.sign (noRise (((B0.equiv Bool) Y).source.L i)
     (((B0.equiv Bool) k).source.L i)) at M
 erw [B00, E0, B01, E1] at M; rw [show halfFlips d.basedComplex _ = flipCount d.baseState.L ((d.coloring x.val.1).L) from (by unfold halfFlips; rw [boundaryFlips_planar]; omega), ← grade_sum]
 rw [mul_assoc (_ * ((-1 : ℂ)^supportRank Z x * I^flipCount Y k * _)) _ (planSign n.resolution _ _), M]; ring

end

end OAI.Geometry.Skein.LeePhase.OrientationGauge

namespace OAI.Geometry.Skein.LeePhase.OrientationGauge

open Function Equiv Fintype

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport LocalRelations RelativePhase Lee.BasedTangle.BasedResolution
open Lee.ExtremalSupport.SupportParity Lee.ExtremalSupport.SupportParity.FreeCoordinates
  Lee.ExtremalSupport.Transport Lee.BasedTangle.SupportTransport Lee.BasedTangle.BasedComplex
open Lee.ModFour hiding flipColoring
open Lee.Complexes.Matching (ThroughMatching Components SameEnds Coloring CompatiblePair boundaryFactor)
open scoped Matrix Classical
noncomputable section
variable {m n : ℕ} {A B C K : OrientedBoundary}
open Sum
section
variable {I J : BasedBoundary}

variable {M N : BasedComplex I J}

abbrev relativeCoeff (M N : BasedComplex I J) (V : M.CompatiblePairs N→Prop)
    (x : M.CompatiblePairs N) :=
  ModFour.phase ((ambientRank x : ℤ)-2*supportRank V x + halfFlips M x.val.1)

lemma relativeCoeff_map {D K : BasedBoundary} {M' : BasedComplex D K} {N' : BasedComplex D K}
    (r : Lee.BasedTangle.SupportTransport M N M' N') (z : M.CompatiblePairs N) (A : M.CompatiblePairs N→Prop)
    (h : boundaryFlips M z.val.1 = boundaryFlips M' (r.pairs z).val.1) :
    relativeCoeff M' N' (A ∘ (Equiv.ofBijective _ r.bijective).symm) (r.pairs z) =
      relativeCoeff M N A z := by
 obtain ⟨H, K⟩ := turns_transport r z A; unfold relativeCoeff halfFlips;rw [H, K, h]

def CoeffFormula (M N : BasedComplex I J) (d : ℤ) (u : M.IsolatedState→ℂ) (v : N.IsolatedState→ℂ) :=
 ∀ q ζ, SupportDegree M N d q ζ→ ∀ f, f ∈ Hom M.complex N.complex 0 q→(∀x, atBoth f x ≠ 0→ζ x) →∀ x,
   ζ x→ atBoth f x * v x.val.2 = atBoth f (M.basePair N)*relativeCoeff M N ζ x* u x.val.1

lemma planar_coeffFormula (d n : Lee.BasedTangle.BasedResolution A.basedBoundary B.basedBoundary) :
    CoeffFormula d.basedComplex n.basedComplex (boundaryCard A.basedBoundary B.basedBoundary)
      (planarPhase (A := A) (B := B) d) (planarPhase (A := A) (B := B) n) := by
 intro q z F f P h x t
 rw [OrientationGauge.planar_coeff_ratio d n F P h x t]
 · rw [mul_assoc _ (planarPhase n _), show planarPhase (A := A) (B := B) n x.val.2 *
       planarPhase (A := A) (B := B) n x.val.2 = 1 from planSign_sq .., mul_one]

lemma transport_support {D K : BasedBoundary} {X Y : BasedComplex D K}
    (r : SupportTransport M N X Y) {S : M.CompatiblePairs N→Prop} {u q}
    (A : SupportDegree M N u q S) :
    SupportDegree X Y u q (S ∘ (Equiv.ofBijective _ r.bijective).symm) := by
 let i := Equiv.ofBijective _ r.bijective; let B := S ∘ i.symm
 have t : ∀x, B (r.pairs x) ↔ S x := fun x => iff_of_eq (congrArg S (i.symm_apply_apply _))
 change SupportDegree _ _ _ _ B
 refine ⟨r.map_basePair ▸ (t _).mpr A.basePair, ?_, ?_⟩
 · intro x y; obtain ⟨k, rfl⟩ := r.bijective.2 x; obtain ⟨l, rfl⟩ := r.bijective.2 y; rw [←r.nand, t, t, t]; exact A.nand
 erw [←Fintype.card_congr i, ←Fintype.card_congr (i.subtypeEquiv (q := B) (fun x => (t _).symm))]; exact A.card_degree

private lemma pullback_coeffFormula {D K : BasedBoundary} {X Y : BasedComplex D K}
    (r : SupportTransport M N X Y) {v w μ α q}
    (l : ScalarTransport r)(i : CoeffFormula X Y q v w)(f : ∀ j : M.CompatiblePairs N,
        boundaryFlips M j.val.1 = boundaryFlips X (r.pairs j).val.1)
    (h : (F : M.complex.Matrices N.complex)→(z : M.CompatiblePairs N)→(c : ℂ) → l.scalar z *
        atBoth F z * w (r.pairs z).val.2 = l.scalar (M.basePair N)*atBoth F (M.basePair N)*c*v
        (r.pairs z).val.1 → atBoth F z * μ z.val.2 = atBoth F (M.basePair N)*c* α z.val.1) :
      CoeffFormula M N q α μ := by
 intro γ S W F e g x R
 let X0 := S ∘(Equiv.ofBijective _ r.bijective).symm; have H(v) : X0 (r.pairs v) ↔ S v := iff_of_eq (congrArg S ((Equiv.ofBijective _ r.bijective).symm_apply_apply v))
 have t := i γ X0 (transport_support r W) (r.map F) (r.hom e) (by intro x; obtain ⟨x, rfl⟩ := r.bijective.2 x; exact fun q => (H x).mpr (g _ (mt (r.transfers e x).mp q))) _ ((H x).mpr R)
 apply h F x
 unfold X0 at t; rw [relativeCoeff_map _ _ _ (f _), ←r.map_basePair, l.apply _ F e (M.basePair N), l.apply _ F e] at t; exact t

lemma inverse_coeff (r : BasedEquiv M N) (x : M.IsolatedState) :
    equivScalar r.symm (r.equiv x) = (equivScalar r x)⁻¹ := by
 apply eq_inv_of_mul_eq_one_left; unfold equivScalar; rw [show r.symm.equiv (r.equiv x) = x from r.equiv.symm_apply_apply _]
 exact (r.inverse_entry ..).trans (ite_eq_left rfl)

lemma CoeffFormula.transport {X Y : BasedComplex I J} (a : BasedEquiv M X) (b : BasedEquiv N Y)
    {v w μ ν q}
   (i : CoeffFormula X Y q v w)(p : ∀ x, μ x = normalizedScalar a x*v (a.equiv x))(W : ∀ y,
       ν y = normalizedScalar b y*w (b.equiv y)) : CoeffFormula M N q μ ν := by
 refine pullback_coeffFormula (SupportTransport.through a b) (Transport.transport a b) i
   (fun z => boundaryFlips_map a z.val.1) (fun F z c k => ?_)
 change (equivScalar a.symm (a.equiv z.val.1)*equivScalar b z.val.2)*_ * w (b.equiv z.val.2) =
   (equivScalar a.symm (a.equiv M.baseState)* equivScalar b N.baseState)* _* _ *v
   (a.equiv z.val.1) at k
 rw [inverse_coeff, inverse_coeff] at k
 rw [p, W]; unfold normalizedScalar
 field_simp [equivScalar_ne_zero] at *
 exact k

end

variable {M N : Word A B} {S T : Word B C}

def WordCoeffFormula (x y : Word A B) (q : ℤ) :=
  CoeffFormula x.basedComplex y.basedComplex q (RelativePhase.phase x) (RelativePhase.phase y)

lemma cancel_right (U : BijectiveEnds S.basedComplex) {V : Word C B} {q}
    (a : PhaseEquiv (S.cat V) (Word.nil B)) (h : WordCoeffFormula (M.cat S) (N.cat S) q) :
    WordCoeffFormula M N q := by
 obtain ⟨r, w⟩ := a
 let K := ((S.concatEquiv V).basedEquiv.trans r)
 let X(x : Word A B)(i : (x.basedComplex⋆S.basedComplex).IsolatedState) :=
   RelativePhase.phase x (x.basedComplex.fst _ i)*RelativePhase.phase S (x.basedComplex.snd _ i)
 have H (x:Word A B)(i:(x.basedComplex⋆S.basedComplex).IsolatedState) : X x i=normalizedScalar (x.concatEquiv S).basedEquiv i*RelativePhase.phase (x.cat S) ((x.concatEquiv S).basedEquiv.equiv i):= by rw [pack_gauge,one_mul,phase_append]
 have Z :
     CoeffFormula (M.basedComplex⋆S.basedComplex) (N.basedComplex⋆S.basedComplex) q (X M) (X N) :=
   CoeffFormula.transport _ _ h (H _) (H _)
 refine pullback_coeffFormula (alongR (M := M.basedComplex) (N := N.basedComplex) U K.homotopyEquiv)
   (Transport.append ..) Z (fun x => ?_) (fun F x y p => ?_)
 · let P := extendR U x
   have V := boundaryFlips_prefix U P.val.1
   rw [show M.basedComplex.fst S.basedComplex P.val.1 = x.val.1 from congrArg (fun z : M.basedComplex.CompatiblePairs N.basedComplex => z.val.1) (peel_extend_right U x)] at V; exact V
 let P := extendR U x
 let m := RelativePhase.phase S (M.basedComplex.snd S.basedComplex P.val.1)
 have u : m ≠ 0 := RelativePhase.phase_ne_zero _ _
 change 1 * atBoth F x * X N P.val.2 = 1 * _ * _ * X M P.val.1 at p
 unfold X at p
 rw [← commonR U P, show M.basedComplex.fst S.basedComplex P.val.1 = x.val.1 from congrArg
     (fun z : M.basedComplex.CompatiblePairs N.basedComplex => z.val.1) (peel_extend_right U x),
     show N.basedComplex.fst S.basedComplex P.val.2 = x.val.2 from congrArg (fun z : M.basedComplex.CompatiblePairs N.basedComplex => z.val.2) (peel_extend_right U x), one_mul, one_mul] at p
 apply mul_right_cancel₀ u
 rw [mul_assoc, mul_assoc (_ * y)];exact p

lemma cancel_left {S : Word C A} (U : BijectiveEnds S.basedComplex) {V : Word A C} {q}
    (a : PhaseEquiv (V.cat S) (Word.nil A))
    (h : WordCoeffFormula (S.cat M) (S.cat N) q) : WordCoeffFormula M N q := by
 obtain ⟨r, w⟩ := a
 let K := (V.concatEquiv S).basedEquiv.trans r
 let X(x : Word A B)(i : (S.basedComplex⋆x.basedComplex).IsolatedState) :=
   RelativePhase.phase x (S.basedComplex.snd x.basedComplex i)*RelativePhase.phase S
     (S.basedComplex.fst x.basedComplex i)
 have H(x i):X x i=normalizedScalar (S.concatEquiv x).basedEquiv i *RelativePhase.phase (S.cat x) ((S.concatEquiv x).basedEquiv.equiv i):= by rw [pack_gauge,one_mul,phase_append]; exact mul_comm ..
 have Z :
     CoeffFormula (S.basedComplex⋆M.basedComplex) (S.basedComplex⋆N.basedComplex) q (X M) (X N) :=
   CoeffFormula.transport _ _ h (H _) (H _)
 refine pullback_coeffFormula (alongL (M := M.basedComplex) (N := N.basedComplex) U K.homotopyEquiv)
   (Transport.prepend ..) Z (fun x => ?_) (fun F x y p => ?_)
 · let P := extendL U x
   have V := boundaryFlips_suffix U P.val.1
   rw [show S.basedComplex.snd M.basedComplex P.val.1 = x.val.1 from congrArg (fun z : M.basedComplex.CompatiblePairs N.basedComplex => z.val.1) (peel_extend_left U x)] at V;exact V
 let P := extendL U x
 let m := RelativePhase.phase S (S.basedComplex.fst M.basedComplex P.val.1)
 change 1*atBoth F x*X N P.val.2 = 1* _*_ * X M P.val.1 at p
 unfold X at p
 rw [← commonL U P,
     show S.basedComplex.snd M.basedComplex P.val.1 = x.val.1 from congrArg
       (fun z : M.basedComplex.CompatiblePairs N.basedComplex => z.val.1) (peel_extend_left U x),
     show S.basedComplex.snd N.basedComplex P.val.2 = x.val.2 from congrArg (fun z : M.basedComplex.CompatiblePairs N.basedComplex => z.val.2) (peel_extend_left U x), one_mul, one_mul] at p
 apply mul_right_cancel₀ (show m ≠ 0 from RelativePhase.phase_ne_zero _ _)
 rw [mul_assoc, mul_assoc (_ * y)];exact p

lemma wordCoeffFormula_of_checks {p q} (u : M.CompatiblePermutations p q)
    (v : N.CompatiblePermutations p q) :
    WordCoeffFormula M N (boundaryCard A.basedBoundary B.basedBoundary) := by
 obtain ⟨S, e⟩ := exists_sorting_word A p; obtain ⟨A, l, F, X⟩ := exists_inverse_sort e
 obtain ⟨W, r⟩ := exists_sorting_word B q; obtain ⟨Z, m, k, t⟩ := exists_inverse_sort r
 apply cancel_right (Sorts.cable r) k
 apply cancel_left l F
 obtain ⟨P, p0, j, y⟩ := planarize S W e r X u
 obtain ⟨Y, q0, J, K⟩ := planarize S W e r X v
 apply CoeffFormula.transport j J (μ := _) (ν := _) (v := RelativePhase.phase P)
   (w := RelativePhase.phase Y) ?_ (fun i => (y i).symm) (fun i => (K i).symm)
 obtain ⟨d, s, i⟩ := hasPlanarPhase_of_planar p0; obtain ⟨n, b, f⟩ := hasPlanarPhase_of_planar q0
 exact CoeffFormula.transport s b (planar_coeffFormula d n) i f

end

end OAI.Geometry.Skein.LeePhase.OrientationGauge
