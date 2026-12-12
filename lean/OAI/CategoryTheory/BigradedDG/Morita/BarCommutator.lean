import OAI.CategoryTheory.BigradedDG.Morita.Saturation

/-!
Inserting an even class into a bar word gives a homotopy controlling the difference of its left and
right actions. Local nilpotence of this difference passes to adjoint mates.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-- Not necessarily degree zero. -/
structure UngradedMap (A B : Cochain) where
  map : A →ₗ[ℂ] B
  map_diff : ∀ x, map (A.d x) = B.d (map x)

section
variable {A B C : Cochain}

def UngradedMap.comp (f : UngradedMap B C) (g : UngradedMap A B) : UngradedMap A C where
  map := f.map.comp g.map
  map_diff := fun x => by simp only [LinearMap.comp_apply,g.map_diff,f.map_diff]

def forgetGrading (f : Hom A B) : UngradedMap A B :=
  ⟨f.map, f.comm⟩

def UngradedMap.sub (f g : UngradedMap A B) : UngradedMap A B where
  map := f.map - g.map
  map_diff := fun _ => (congrArg₂ (·-·) (f.map_diff _) (g.map_diff _)).trans (map_sub _ _ _).symm

def add (f g : UngradedMap A B) : UngradedMap A B where
  map := f.map + g.map
  map_diff := fun _ => (congrArg₂ (·+·) (f.map_diff _) (g.map_diff _)).trans (map_add _ _ _).symm

lemma UngradedMap.closed (f : UngradedMap A B) {x} (hx : A.d x = 0) :
    B.d (f.map x) = 0 := by rw [← f.map_diff, hx, map_zero]

def inducedEnd (f : UngradedMap A A) : CohomologyOperator A where
  onC := f.map
  commute := f.map_diff
  onCohomology := A.onClasses (A.onto.comp (f.map.restrict (p := A.cycles) (q := A.cycles)
    (fun _ h => f.closed h))) (fun x =>
      (A.cl_eq0 (f.closed (A.dd x))).mpr ⟨f.map x, (f.map_diff x).symm⟩)
  apply_class _ _ := rfl

end

section
variable {I : Type} (A : I → Cochain) {B C : I → Cochain}
  (f : ∀ i, UngradedMap (B i) (C i))

private def tensorSumLinear : tensorSum A B →ₗ[ℂ] tensorSum A C :=
  Coprod.casesL (fun i => Tensor.linear
    (((TensorSum.wrap A C i).e.flip.comp (f i).map).flip))

private lemma tensorSumLinear_apply (i x k) :
    tensorSumLinear A f ((TensorSum.wrap A B i).e x k) =
      (TensorSum.wrap A C i).e x ((f i).map k) :=
  (Coprod.casesL_put (fun i => Tensor.linear
    (((TensorSum.wrap A C i).e.flip.comp (f i).map).flip)) i _).trans rfl

def tensorSumMap : UngradedMap (tensorSum A B) (tensorSum A C) where
  map := tensorSumLinear A f
  map_diff x := by
    induction x using TensorSum.induction with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | step i x k =>
      rw [Pairing.deriv, map_add, tensorSumLinear_apply, tensorSumLinear_apply,
          tensorSumLinear_apply, Pairing.deriv, (f i).map_diff]

lemma tensorSumMap_apply (i x k) :
    (tensorSumMap A f).map ((TensorSum.wrap A B i).e x k) =
      (TensorSum.wrap A C i).e x ((f i).map k) :=
  tensorSumLinear_apply A f i x k

end

def subEnd {A : Cochain} (f g : CohomologyOperator A) : CohomologyOperator A where
  onC := f.onC - g.onC
  commute _ := (congrArg₂ (·-·) (f.commute _) (g.commute _)).trans (map_sub _ _ _).symm
  onCohomology := f.onCohomology - g.onCohomology
  apply_class x k := (congrArg₂ (·-·) (f.apply_class x k) (g.apply_class x k)).trans
    (A.onto.map_sub ⟨_, _⟩ ⟨_, _⟩).symm

variable {S : DoubleComplex} (E : ∀ n, UngradedMap (S.lv n) (S.lv (n+1)))

def horizontalCommutator : ∀ n, UngradedMap (S.lv n) (S.lv n)
| 0 => (forgetGrading (S.bd 0)).comp (E 0)
| n+1 => add ((forgetGrading (S.bd _)).comp (E _)) ((E n).comp (forgetGrading (S.bd n)))

private def nullHomotopicEnd {X : Cochain} (H : X →ₗ[ℂ] X) : CohomologyOperator X where
  onC := X.d.comp H + H.comp X.d
  commute x := by
    change X.d _ + H (X.d _) = X.d (X.d _ + H _)
    rw [X.dd, map_zero, add_zero, map_add, X.dd, zero_add]
  onCohomology := 0
  apply_class x k := ((X.cl_eq0 _).mpr ⟨H x, by change X.d _ = X.d _ + H _; rw [k, map_zero, add_zero]⟩).symm

lemma locallyNilpotent_of_sub_commutator (r : CohomologyOperator S.tot)
    (u : ∀ n, CohomologyOperator (S.lv n))
    (act : ∀ n x, r.onC (S.inc n x) = S.inc n ((u n).onC x))
    (h : ∀ n, BigradedDG.LocallyNilpotent (subEnd (u n) (inducedEnd
            (horizontalCommutator E n))).onCohomology) :
    BigradedDG.LocallyNilpotent r.onCohomology := by
  let w := S.caseL fun n => (S.inc _).comp (E n).map
  have use n x : w (S.inc n x) = S.inc (n+1) ((E n).map x) := S.caseL_inc ..
  have key :=
    S.filtration.locallyNilpotent_total (subEnd r (nullHomotopicEnd w))
      (fun n => subEnd (u n) (inducedEnd (horizontalCommutator E n)))
  have val (n x) :
      (nullHomotopicEnd w).onC (S.inc n x) = S.inc n ((horizontalCommutator E n).map x) := by
    have diff m y : (S.lv _).d ((E m).map y) = (E m).map ((S.lv _).d y) := ((E m).map_diff y).symm
    change S.tot.d (w (S.inc n x)) + w (S.tot.d (S.inc n x)) = _
    rw [use, S.d_succ, diff]
    cases n with
    | zero =>
      change _ = S.inc 0 (S.bd 0 ((E 0).map x))
      rw [S.d_base, use, pow_one, neg_one_smul]
      abel
    | succ n =>
      change _ = S.inc _ (S.bd _ ((E _).map x) + (E n).map (S.bd n x))
      rw [S.d_succ, map_add, map_smul, use, use, pow_succ, mul_neg_one, neg_smul,
          map_add (S.inc (n+1))]
      abel
  have aug (n x) :
      (subEnd r (nullHomotopicEnd w)).onC (S.inc n x) =
      S.inc n ((subEnd (u n) (inducedEnd (horizontalCommutator E n))).onC x) :=
    (congrArg₂ (·-·) (act n x) (val n x)).trans (map_sub _ _ _).symm
  have fin := key aug S.filtrationFinite h
  change BigradedDG.LocallyNilpotent (r.onCohomology - 0) at fin
  rwa [sub_zero] at fin

private lemma leibniz_onCohomology {X Y Z : Cochain} (f : CohomologyOperator X)
    (g : CohomologyOperator Y) (h : CohomologyOperator Z)
    (p : Pairing X Y Z)
    (c : ∀ x y, h.onC (p.e x y) = p.e (f.onC x) y + p.e x (g.onC y))
    (u v) :
    h.onCohomology (p.H.e u v) = p.H.e (f.onCohomology u) v + p.H.e u (g.onCohomology v) := by
  obtain ⟨u, _, rfl⟩ := X.surj u
  obtain ⟨v, _, rfl⟩ := Y.surj v
  rw [f.apply_class, g.apply_class]
  change h.onCohomology (Z.cl (p.e u v) (p.deriv_closed ‹_› ‹_›)) = _
  rw [h.apply_class]
  exact (Z.cl_congr (c ..)).trans (Z.onto.map_add ⟨_, _⟩ ⟨_, _⟩)

private lemma nilpotentAt_pair {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (f : Module.End ℂ X) (g : Module.End ℂ Y) (h : Module.End ℂ Z)
    (p : X →ₗ[ℂ] Y →ₗ[ℂ] Z)
    (c : ∀ x y, h (p x y) = p (f x) y + p x (g y))
    {x y} (hx : Killed f x) (hy : Killed g y) :
    Killed h (p x y) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  induction m generalizing x y n with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hm
    rw [hm, map_zero, LinearMap.zero_apply]
    exact .zero
  | succ m ih =>
    induction n generalizing y with
    | zero =>
      rw [pow_zero, Module.End.one_apply] at hn
      rw [hn, map_zero]
      exact .zero
    | succ n ih' =>
      rw [pow_succ, Module.End.mul_apply] at hm
      have t : Killed h (h (p x y)) := by
        rw [c]
        refine (ih hm _ hn).add (ih' ?_)
        rwa [pow_succ, Module.End.mul_apply] at hn
      obtain ⟨k, hk⟩ := t
      exact ⟨k+1, by rw [pow_succ, Module.End.mul_apply, hk]⟩

lemma locallyNilpotent_tensorSum {I : Type} {X Y : I → Cochain}
    (f : ∀ i, CohomologyOperator (X i)) (g : ∀ i, CohomologyOperator (Y i))
      (h : CohomologyOperator (tensorSum X Y))
    (hf : ∀ i, BigradedDG.LocallyNilpotent (f i).onCohomology) (hg : ∀ i, BigradedDG.LocallyNilpotent (g i).onCohomology)
    (slot : ∀ i x y, let p := TensorSum.wrap X Y i
      h.onC (p.e x y) = p.e ((f i).onC x) y + p.e x ((g i).onC y)) :
    BigradedDG.LocallyNilpotent h.onCohomology :=
  TensorSum.H_induction X Y _ .zero (fun _ _ => Killed.add)
    (fun i _ _ => nilpotentAt_pair _ _ _ _ (leibniz_onCohomology (f i) (g i) h _ (slot i)) (hf _ _)
        (hg _ _))

end

end OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

/-! ## Internal insertion for bar -/

namespace OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

structure EvenClass (X : Cochain) where
  cls : Cohomology X
  homogeneous : Saturation.EvenHomogeneous cls

namespace EvenClass
variable {X Y Z : Cochain} (z : EvenClass X)

abbrev rep := z.homogeneous.rep

abbrev val := z.rep.val

def leftPairing (p : Pairing X Y Z) : UngradedMap Y Z where
  map := p.e z.val
  map_diff y := by
    rw [p.diff z.rep.degree, z.rep.closed, z.homogeneous.eps]
    simp

def left (p : Pairing X Y Y) : CohomologyOperator Y where
  onC := p.e z.val
  commute := (z.leftPairing p).map_diff
  onCohomology := p.H.e z.cls
  apply_class y k := (congrArg (fun x => p.H.e x (Y.cl y k)) z.rep.class_eq).symm

def right (p : Pairing Y X Y) : CohomologyOperator Y where
  onC := p.e.flip z.val
  commute := (CohomologyOperator.rightAction p z.val z.rep.closed).commute
  onCohomology := p.H.e.flip z.cls
  apply_class y k := (congrArg (p.H.e (Y.cl y k)) z.rep.class_eq).symm

end EvenClass

namespace BarTail
variable {D : Semicategory} (L : BigradedDG.LeftModule D) (z : ∀ i, EvenClass (D.homComplex i i))

def insert : ∀ n i, UngradedMap (L.T n i) (L.T (n+1) i)
| 0, i => (z i).leftPairing (L.cons _ _ _)
| n+1, i =>
  ((z i).leftPairing (L.cons _ _ _)).sub
    (tensorSumMap _ (insert n))

lemma insert_zero i k :
    (insert L z 0 i).map k = (L.cons 0 i i).e (z i).val k := rfl

lemma insert_cons n {i j} x k :
    (insert L z (n+1) i).map ((L.cons n j i).e x k) =
    (L.cons _ i i).e (z i).val ((L.cons n j i).e x k) -
    (L.cons _ j i).e x ((insert L z n j).map k) := by
  rw [insert]
  exact congrArg₂ (·-·) rfl (tensorSumMap_apply (fun j => D.homComplex j i) (insert L z n) j x k)

lemma insert_act n {i j} x k :
    (insert L z n i).map ((L.TailAction n j i).e x k) -
      (L.TailAction _ j i).e x ((insert L z n j).map k) =
    (L.cons _ i i).e (z i).val ((L.TailAction n j i).e x k) -
      (L.cons _ j i).e ((D.comp j j i).e x (z j).val) k := by
  cases n with
  | zero => rw [insert_zero,insert_zero,LeftModule.act_cons]
  | succ =>
    induction k using L.cons_induction with
    | _zero => simp
    | _add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, add_sub_add_comm, ha, hb,
          add_sub_add_comm]
    | _cons =>
      rw [LeftModule.act_cons, insert_cons, insert_cons, map_sub, LeftModule.act_cons,
          LeftModule.act_cons]
      abel

def commutator : ∀ n i, UngradedMap (L.T n i) (L.T n i)
| 0, i => (forgetGrading (L.τ 0 i)).comp (insert L z 0 i)
| n+1, i => add ((forgetGrading (L.τ _ i)).comp (insert L z _ i)) ((insert L z n i).comp (forgetGrading (L.τ n i)))

lemma commutator_zero i k :
    (commutator L z 0 i).map k = (L.act i i).e (z i).val k :=
  L.τ_zero _ _

private lemma commutator_succ n i k :
    (commutator L z (n+1) i).map k = L.τ _ i ((insert L z _ i).map k) + (insert L z n i).map
      (L.τ n i k) :=
  rfl

lemma commutator_cons n {i j} x k :
    (commutator L z (n+1) i).map ((L.cons n j i).e x k) =
    (L.cons _ j i).e ((D.comp ..).e (z i).val x - (D.comp ..).e x (z j).val) k +
    (L.cons _ j i).e x ((commutator L z n j).map k) := by
  rw [commutator_succ, insert_cons, CochainMap.map_sub, LeftModule.τ_cons, LeftModule.τ_cons,
      LeftModule.act_cons,
    map_sub (L.cons _ _ _).e, LinearMap.sub_apply]
  have move := sub_eq_iff_eq_add.mp (insert_act L z n x k)
  cases n with
  | zero =>
    rw [LeftModule.τ_zero, move]
    change _ = _ + (L.cons _ _ _).e x (L.τ _ j ((insert L z 0 j).map k))
    abel
  | succ =>
    rw [LeftModule.τ_cons, map_sub, map_sub, move, insert_cons, commutator_succ, map_add]
    abel

end BarTail

namespace EvenClass

variable (M : BarData) (z : ∀ i, EvenClass (M.D.homComplex i i))

def barInsert (n) : UngradedMap (M.layer n) (M.layer (n+1)) :=
  tensorSumMap _ (BarTail.insert M.L z n)

lemma barInsert_tensor n i x k :
    (barInsert M z n).map ((M.pairLayer n i).e x k) =
    (M.pairLayer _ i).e x ((BarTail.insert M.L z n i).map k) :=
  tensorSumMap_apply _ (BarTail.insert M.L z n) i x k

private lemma firstFace_insert n i x k :
    (M.first (n+1) i).e x ((BarTail.insert M.L z (n+1) i).map k) +
      (barInsert M z n).map ((M.first n i).e x k) =
    (M.pairLayer _ i).e ((M.R.act ..).e x (z i).val) k := by
  induction k using M.L.cons_induction with
  | _zero => simp
  | _add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, map_add, add_add_add_comm, ha, hb]
  | _cons =>
    rw [BarTail.insert_cons, map_sub, BarData.first_cons, BarData.first_cons, BarData.first_cons,
      barInsert_tensor, sub_add_cancel]

lemma commutator_tensor n i x k :
    (horizontalCommutator (S := M.lengthComplex) (barInsert M z) n).map ((M.pairLayer n i).e x k) =
    (M.pairLayer n i).e ((M.R.act ..).e x (z i).val) k -
    (M.pairLayer n i).e x ((BarTail.commutator M.L z n i).map k) := by
  cases n with
  | zero =>
    change M.faceSum 0 ((barInsert M z _).map ((M.pairLayer _ i).e x k)) = _
    rw [barInsert_tensor, BarTail.insert_zero, BarData.face_pairLayer, BarData.first_cons]
    rfl
  | succ n =>
    change M.faceSum _ ((barInsert M z _).map ((M.pairLayer _ i).e x k)) +
      (barInsert M z n).map (M.faceSum _ ((M.pairLayer _ i).e x k)) = _
    rw [barInsert_tensor, BarData.face_pairLayer, BarData.face_pairLayer, map_sub, barInsert_tensor,
      ← firstFace_insert M z n i x k, BarTail.commutator_succ, map_add]
    abel

end EvenClass

namespace EvenClass

variable {D : Semicategory} {R : BigradedDG.RightModule D} {L : BigradedDG.LeftModule D}
  {A B : Cochain}
  (a : EvenClass A) (z : ∀ i, EvenClass (D.homComplex i i)) (b : EvenClass B)
  (P : R.InitialAction R A) (Q : L.TerminalAction L B)

private def actionDifference i j := subEnd ((z j).left (D.comp i j j)) ((z i).right (D.comp i i j))

private def leftDifference i := subEnd (a.left (P.useA i)) ((z i).right (R.act i i))

private def rightDifference i := subEnd ((z i).left (L.act i i)) (b.right (Q.pairAt i))

private def tailDifference n i :=
  subEnd (inducedEnd (BarTail.commutator L z n i)) (b.right (Q.extendT n i))

private lemma inducedEnd_congr {X : Cochain} (r s : CohomologyOperator X)
    (h : ∀ x, r.onC x = s.onC x) :
    r.onCohomology = s.onCohomology := DFunLike.ext _ _ fun u => by
  obtain ⟨x, _, rfl⟩ := X.surj u
  rw [r.apply_class, s.apply_class]
  exact X.cl_congr (h x)

variable (hL : ∀ i, BigradedDG.LocallyNilpotent (leftDifference a z P i).onCohomology)
  (hR : ∀ i, BigradedDG.LocallyNilpotent (rightDifference z b Q i).onCohomology)
  (hz : ∀ i j, BigradedDG.LocallyNilpotent (actionDifference z i j).onCohomology)

include hR hz

private lemma tailDifference_locallyNilpotent n i :
    BigradedDG.LocallyNilpotent (tailDifference z b Q n i).onCohomology := by
  induction n generalizing i with
  | zero =>
    erw [inducedEnd_congr _ (rightDifference z b Q i)]
    · exact hR i
    · exact fun k => congrArg₂ (·-·) (BarTail.commutator_zero L z i k) rfl
  | succ n ih =>
    refine locallyNilpotent_tensorSum (fun j => actionDifference z j i) (tailDifference z b Q n) _
      (hz · i) ih ?_
    intro j x k
    let p := (L.cons n j i).e
    change (BarTail.commutator L z _ _).map (p x k) - (Q.extendT _ _).e (p x k) b.val =
      p _ k + p x ((BarTail.commutator L z _ _).map k - (Q.extendT _ _).e k b.val)
    unfold p
    rw [BarTail.commutator_cons, LeftModule.TerminalAction.extendT_cons,
        map_sub ((L.cons n j i).e x), add_sub_assoc]
    rfl

include hL

lemma barDifference_locallyNilpotent :
    BigradedDG.LocallyNilpotent (subEnd (a.left (P.total L)) (b.right (Q.total R))).onCohomology := by
  refine locallyNilpotent_of_sub_commutator (S := (R.barData L).lengthComplex) (barInsert _ z)
    _ (fun n => subEnd (a.left (P.carrier L n)) (b.right (Q.carrier R n))) ?_ ?_
  · intro n x
    change (P.total L).e a.val ((R.barData L).inc n x) -
      (Q.total R).e ((R.barData L).inc n x) b.val =
      (R.barData L).inc n ((P.carrier L n).e a.val x - (Q.carrier R n).e x b.val)
    erw [P.total_inc L n a.rep.degree, Q.total_inc, map_sub]
    rw [DoubleComplex.braid, a.homogeneous.eps, one_pow, one_smul]
  intro n
  refine locallyNilpotent_tensorSum (leftDifference a z P) (tailDifference z b Q n) _ hL
    (tailDifference_locallyNilpotent z b Q hR hz n) ?_
  intro i x k
  let p := ((R.barData L).pairLayer n i).e
  suffices (P.carrier L n).e a.val (p x k) - (Q.carrier R n).e (p x k) b.val -
      (show (R.barData L).layer n from
        (horizontalCommutator (S := (R.barData L).lengthComplex) (barInsert _ z) n).map (p x k)) =
    p ((P.useA i).e a.val x - (R.act ..).e x (z i).val) k +
    p x ((BarTail.commutator L z _ _).map k - (Q.extendT _ _).e k b.val)
    from this
  unfold p
  rw [P.carrier_box, Q.carrier_box, commutator_tensor, map_sub, LinearMap.sub_apply, map_sub]
  have algebra {V : Type} [AddCommGroup V] (a b c d : V) :
      a - b - (c - d) = a - c + (d - b) := by abel
  exact algebra _ _ _ _

end EvenClass

end

end OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

/-! ## Passing locally nilpotent difference across an exact square -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {W X Y Z : Type} {A : IndexedCategory W} {B : IndexedCategory X} {C : IndexedCategory Y}
  {D : IndexedCategory Z}

def Bimodule.LocallyNilpotentDifference (P : Morita.Bimodule A B) {i j} (a : A.cohomHom i i)
    (b : B.cohomHom j j) :
    Prop :=
  Morita.LocallyNilpotent (fun x : P.cohomology i j => a ▷ x - x ◁ b)

namespace LocalNilpotence

private lemma locallyNilpotent_iff {X : Type} [AddCommGroup X] [Module ℂ X] (f : Module.End ℂ X) :
    BigradedDG.LocallyNilpotent f ↔ Morita.LocallyNilpotent f :=
  forall_congr' fun _ => exists_congr fun n => by rw [Module.End.pow_apply]

lemma locallyNilpotentDifference_bar_even (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C)
    {i k} {a : A.cohomHom i i} {c : C.cohomHom k k} (b : ∀ j, B.cohomHom j j)
    {d : Degree} (ev : Even d.1)
    (ga : Homogeneous d a) (gb : ∀ j, Homogeneous d (b j)) (gc : Homogeneous d c)
    (hP : ∀ j, P.LocallyNilpotentDifference a (b j))
    (hQ : ∀ j, Q.LocallyNilpotentDifference (b j) c)
    (hB : ∀ j t, B.LocallyNilpotentCommutator (b j) (b t)) :
    (P ⊚ Q).LocallyNilpotentDifference a c :=
  (locallyNilpotent_iff _).mp (EvenClass.barDifference_locallyNilpotent (D := B.semicategory)
      ⟨a, _, ga, ev.neg_one_zpow⟩
    (fun j => ⟨b j, _, gb j, ev.neg_one_zpow⟩) ⟨c, _, gc, ev.neg_one_zpow⟩
    (P.underlying.initialAct _ _) (Q.underlying.terminalAct _ _)
    (fun j => (locallyNilpotent_iff _).mpr (hP j)) (fun j => (locallyNilpotent_iff _).mpr (hQ j))
    (fun j t => (locallyNilpotent_iff _).mpr (hB j t)))

private lemma locallyNilpotent_of_surjective {U V : Cochain} (m : CohomologyMap U V)
    (sur : Function.Surjective m)
    {f : Cohomology U → Cohomology U} {g : Cohomology V → Cohomology V}
      (h : Morita.LocallyNilpotent f)
    (e : Function.Semiconj m f g) : Morita.LocallyNilpotent g := by
  intro x
  obtain ⟨y, rfl⟩ := sur x
  obtain ⟨n, d⟩ := h y
  exact ⟨n, by rw [← e.iterate_right, d, map_zero]⟩

lemma locallyNilpotentDifference_quasiFunctor {s} (S : QuasiFunctor A B s) {i j}
    {a : A.cohomHom i i} {b : B.cohomHom j j}
    (h : B.LocallyNilpotentCommutator b (S.mapCohomology a)) :
      S.bimodule.LocallyNilpotentDifference a b := by
  refine locallyNilpotent_of_surjective (S.column ..) (S.universal ..).2 h ?_
  intro x
  rw [map_sub]
  change S.mark _ ◁ _ - S.mark _ ◁ _ = _
  rw [← rightAction_assoc, S.lift_mark, actions_commute, ← rightAction_assoc]
  rfl

lemma locallyNilpotentDifference_rightAdjoint {s} {S : QuasiFunctor A B s} (r : RightAdjoint S)
    {i j} {a : A.cohomHom i i} {b : B.cohomHom j j}
    (h : B.LocallyNilpotentCommutator (S.mapCohomology a) b) :
      r.bimodule.LocallyNilpotentDifference b a := by
  have e : Function.Semiconj (r.eval (u := i) (y := j)) (fun x => b ▷ x - x ◁ a)
      (fun y => b ⋄ y - y ⋄ S.mapCohomology a) := by
    intro x
    dsimp only [RightAdjoint.eval]
    rw [map_sub, LinearMap.sub_apply, map_sub, barPairing_balance, ← barPairing_leftAction,
      ← S.lift_mark, ← barPairing_rightAction, Zigzag.leftAction, Zigzag.rightAction]
    rfl
  intro x
  obtain ⟨n, d⟩ := h (r.eval x)
  have z : r.eval (u := i) (y := j) 0 = 0 := by simp [RightAdjoint.eval]; rfl
  exact ⟨n, (r.counit_bijective ..).1 (((e.iterate_right n _).trans d).trans z.symm)⟩

variable {s t i j} {S : QuasiFunctor A B s} {T : QuasiFunctor A C t}
  {I : QuasiFunctor B D i} {J : QuasiFunctor C D j}
  (k : QuasiFunctorSquare S T I J) (r : RightAdjoint T)

private lemma exists_rightMultiple (J : QuasiFunctor C D j) {y z}
    (w : (C.diagonal ⊚ J.bimodule).cohomology y z) :
    ∃ a, C.diagonalUnit y ⋈ J.mark y ◁ a = w := by
  obtain ⟨t, rfl⟩ := (IndexedCategory.diagonalUnit_bijective_left ..).2 w
  obtain ⟨a, rfl⟩ := (J.universal ..).2 t
  exact ⟨a, rfl⟩

private lemma leftUnitor_point (J : QuasiFunctor C D j) {y z}
    (a : D.cohomHom z (j y)) :
    QuasiFunctorSquare.unitEvaluation J y z (C.diagonalUnit y ⋈ J.mark y ◁ a) = a := by
  rw [QuasiFunctorSquare.unitEvaluation_out]
  change J.mapCohomology (C.one y) ⋄ a = _
  rw [J.mapCohomology_one, id_cohomComp]

private lemma leftUnitor_left {y y' z}
    (b : C.cohomHom y y') (w : (C.diagonal ⊚ J.bimodule).cohomology y z) :
    QuasiFunctorSquare.unitEvaluation J _ _ (b ▷ w) =
    J.mapCohomology b ⋄ QuasiFunctorSquare.unitEvaluation J _ _ w := by
  obtain ⟨a, rfl⟩ := exists_rightMultiple J w
  rw [leftUnitor_point, barPairing_leftAction, QuasiFunctorSquare.unitEvaluation_out]
  change J.mapCohomology (b ⋄ C.one y) ⋄ a = _
  rw [cohomComp_id]

private lemma leftUnitor_right {y z z'}
    (w : (C.diagonal ⊚ J.bimodule).cohomology y z) (b : D.cohomHom z' z) :
    QuasiFunctorSquare.unitEvaluation J _ _ (w ◁ b) =
    QuasiFunctorSquare.unitEvaluation J _ _ w ⋄ b := by
  obtain ⟨a, rfl⟩ := exists_rightMultiple J w
  rw [leftUnitor_point, barPairing_rightAction, rightAction_assoc, leftUnitor_point]

private lemma mate_apply {x y} (w : (r.bimodule ⊚ S.bimodule).cohomology y x) :
    k.mateMap r w = QuasiFunctorSquare.unitEvaluation J _ _ ((k.comparison r).cohomMap
        (w ⋈ I.mark _)) := rfl

lemma mate_left {x y y'} (b : C.cohomHom y y') (w : (r.bimodule ⊚ S.bimodule).cohomology y x) :
    k.mateMap r (b ▷ w) = J.mapCohomology b ⋄ k.mateMap r w := by
  rw [mate_apply, ← barPairing_leftAction, Zigzag.leftAction, leftUnitor_left, mate_apply]

lemma mate_right {x y x'} (w : (r.bimodule ⊚ S.bimodule).cohomology y x) (b : B.cohomHom x' x) :
    k.mateMap r (w ◁ b) = k.mateMap r w ⋄ I.mapCohomology b := by
  rw [mate_apply, barPairing_balance, ← I.lift_mark, ← barPairing_rightAction, Zigzag.rightAction,
      leftUnitor_right, mate_apply]

lemma locallyNilpotentDifference_mate_even (h : k.Exact) {x y} {b : B.cohomHom x x}
    {c : C.cohomHom y y}
    {d : Degree} (ev : Even d.1)
    (a : ∀ w, A.cohomHom w w)
    (ga : ∀ w, Homogeneous d (a w)) (gb : Homogeneous d b) (gc : Homogeneous d c)
    (na : ∀ w w', A.LocallyNilpotentCommutator (a w) (a w'))
    (nb : ∀ w, B.LocallyNilpotentCommutator b (S.mapCohomology (a w)))
    (nc : ∀ w, C.LocallyNilpotentCommutator (T.mapCohomology (a w)) c) :
    D.LocallyNilpotentCommutator (I.mapCohomology b) (J.mapCohomology c) := by
  obtain ⟨r, hr⟩ := h
  have z := locallyNilpotentDifference_bar_even r.bimodule S.bimodule a ev gc ga gb
    (fun w => locallyNilpotentDifference_rightAdjoint _ (nc w))
    (fun w => locallyNilpotentDifference_quasiFunctor _ (nb w)) na
  refine locallyNilpotent_of_surjective (k.mateMap r) (hr _ _).2 z ?_
  intro w
  rw [map_sub, mate_left, mate_right]

lemma locallyNilpotentDifference_mate (h : k.Exact) {x y} {b : B.cohomHom x x} {c : C.cohomHom y y}
    (a : ∀ w, A.cohomHom w w)
    (ga : ∀ w, Homogeneous 0 (a w)) (gb : Homogeneous 0 b) (gc : Homogeneous 0 c)
    (na : ∀ w w', A.LocallyNilpotentCommutator (a w) (a w'))
    (nb : ∀ w, B.LocallyNilpotentCommutator b (S.mapCohomology (a w)))
    (nc : ∀ w, C.LocallyNilpotentCommutator (T.mapCohomology (a w)) c) :
    D.LocallyNilpotentCommutator (I.mapCohomology b) (J.mapCohomology c) :=
  locallyNilpotentDifference_mate_even k h Even.zero a ga gb gc na nb nc

end LocalNilpotence

end

end OAI.CategoryTheory.BigradedDG.Morita
