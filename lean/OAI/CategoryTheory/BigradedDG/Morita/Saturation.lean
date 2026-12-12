import OAI.CategoryTheory.BigradedDG.Morita.Fractions
import OAI.CategoryTheory.BigradedDG.Morita.SaturatedMaps
import OAI.CategoryTheory.DGCat.DrinfeldQuotient

/-!
Saturation passes through tensor sums and bar constructions. The quotient kills the specified
objects.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S I : Type}

abbrev pack (A B : I → Cochain) (i) :
    Cohomology (A i) →ₗ[ℂ] Cohomology (B i) →ₗ[ℂ] Cohomology (tensorSum A B) :=
  (TensorSum.wrap A B i).H.e

lemma expand {A B : I → Cochain} {Z : Cochain}
    (p : ∀ i, Cohomology (A i) →ₗ[ℂ] Cohomology (B i) →ₗ[ℂ] Cohomology Z) :
    ∃ g : Cohomology (tensorSum A B) →ₗ[ℂ] Cohomology Z, ∀ i x y, g (pack A B i x y) = p i x y := by
  let e := LinearEquiv.ofBijective (TensorSum.mergeH A B).map (TensorSum.merge_bijective A B)
  refine ⟨(Coprod.casesL (fun i => Tensor.linear (p i))).comp e.symm.toLinearMap, fun i x y => ?_⟩
  have he : pack A B i x y = e ((TensorSum.wrap _ _ i).e x y) := (TensorSum.mergeH_wrap ..).symm
  rw [he, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
  exact (Coprod.casesL_put ..).trans (Tensor.linear_prod ..)

structure BilinearGenerators (A B : I → Cochain) (X : Cochain) where
  p : ∀ i, Cohomology (A i) →ₗ[ℂ] Cohomology (B i) →ₗ[ℂ] Cohomology X
  ind (P : Cohomology X → Prop) :
    P 0 → (∀ x y, P x → P y → P (x+y)) → (∀ i u v, P (p i u v)) → ∀ x, P x

  elim {Z : Cochain} (f : ∀ i, Cohomology (A i) →ₗ[ℂ] Cohomology (B i) →ₗ[ℂ] Cohomology Z) :
    ∃ g : Cohomology X →ₗ[ℂ] Cohomology Z, ∀ i x y, g (p i x y) = f i x y

def left (A B : I → Cochain) : BilinearGenerators A B (tensorSum A B) where
  p := pack A B
  ind := TensorSum.H_induction A B
  elim := expand

def right (A B : I → Cochain) : BilinearGenerators B A (tensorSum A B) where
  p i := (pack A B i).flip
  ind P z a t := TensorSum.H_induction A B P z a (fun i x y => t i y x)
  elim f := by
    obtain ⟨g, h⟩ := expand (fun i => (f i).flip)
    exact ⟨g, fun i x y => h i y x⟩

variable {A B C : I → Cochain} {X Y : Cochain} (P : BilinearGenerators A B X)
  (Q : BilinearGenerators A C Y)
  {a : S → Cohomology X →ₗ[ℂ] Cohomology X} {b : S → Cohomology Y →ₗ[ℂ] Cohomology Y}
  {f : Cohomology X →ₗ[ℂ] Cohomology Y}

lemma exists_generalizedInverse (f : Cohomology X →ₗ[ℂ] Cohomology Y) :
    ∃ g : Cohomology Y →ₗ[ℂ] Cohomology X, ∀ x, f (g (f x)) = f x := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩))
  obtain ⟨g, rfl⟩ := s.exists_extend
  exact ⟨g, fun x => congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))⟩

lemma saturated_tensorSum
    (c : ∀ i, S → Cohomology (B i) →ₗ[ℂ] Cohomology (B i))
    (d : ∀ i, S → Cohomology (C i) →ₗ[ℂ] Cohomology (C i))
    (r : ∀ i, Cohomology (B i) →ₗ[ℂ] Cohomology (C i))
    (h : ∀ i, Saturated (c i) (d i) (r i))
    (hc : ∀ i x s y, a s (P.p i x y) = P.p i x (c i s y))
    (hd : ∀ i x s y, b s (Q.p i x y) = Q.p i x (d i s y))
    (hr : ∀ i x y, f (P.p i x y) = Q.p i x (r i y)) :
    Saturated a b f := by
  have step (s) : ∀ x, f (a s x) = b s (f x) := by
    refine P.ind _ (by simp) (by intros; simp [*]) ?_
    intro i x y
    rw [hc, hr, hr, (h i).step, hd]
  refine ⟨step, ?_, ?_⟩

  · choose u hu using fun i => exists_generalizedInverse (r i)
    obtain ⟨g, hg⟩ := Q.elim (fun i => (P.p i).compl₂ (u i))
    have kill : ∀ z, EventuallyIn a (· = 0) (z - g (f z)) := by
      apply P.ind
      · simpa using eventuallyIn_zero (a := a) (M := (· = 0)) rfl
      · intros
        rw [map_add, map_add, add_sub_add_comm]
        exact EventuallyIn.add0 ‹_› ‹_›
      · intro i x y
        rw [hr, hg, LinearMap.compl₂_apply, ← map_sub]
        intro w
        obtain ⟨v, hv⟩ := (h i).ker (wordAction (c i) w (y - u i (r i y))) (by
          rw [(h i).word, map_sub, hu, sub_self, map_zero])
        refine ⟨v, ?_⟩
        have hmap := mapWordAction (fun s z => (hc i x s z).symm)
        rw [← hmap, ← hmap, hv, map_zero]
    intro z e
    simpa [e] using (kill z).out
  · have cl : ∀ y, EventuallyIn b (fun z => ∃ t, z = f t) y := by
      apply Q.ind
      · exact eventuallyIn_zero ⟨0, (map_zero f).symm⟩
      · exact fun _ _ => EventuallyIn.addRange step
      · intro i x y w
        obtain ⟨v, z, hv⟩ := (h i).sur (wordAction (d i) w y)
        have hmap := mapWordAction (fun s z => (hd i x s z).symm)
        exact ⟨v, P.p i x z, by rw [← hmap, ← hmap, hv, hr]⟩
    exact fun y => (cl y).out

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S : Type} {X Y : Cochain} {D E : DoubleComplex}

/-- Even degree input avoids all length-braid signs. The homogeneity is used only on the left. -/
def EvenHomogeneous (e : Cohomology X) : Prop := ∃ d, Homogeneous d e ∧ sign ℂ d = 1

namespace EvenHomogeneous
variable {e : Cohomology X} (h : EvenHomogeneous e)

abbrev deg := h.choose

abbrev rep : Homogeneous.Representative h.deg e := h.choose_spec.1.representative

lemma eps : sign ℂ h.deg = 1 := h.choose_spec.2

def left (p : Pairing X Y Y) : CohomologyOperator Y where
  onCohomology := p.H.e e
  onC := p.e h.rep.val
  commute x := by rw [p.diff h.rep.degree,h.rep.closed,h.eps]; simp
  apply_class x d := (congrArg (fun z => p.H.e z (Y.cl x d)) h.rep.class_eq).symm

def right (p : Pairing Y X Y) : CohomologyOperator Y where
  onCohomology := p.H.e.flip e
  onC := p.e.flip h.rep.val
  commute := (CohomologyOperator.rightAction p h.rep.val h.rep.closed).commute
  apply_class x d := (congrArg (p.H.e (Y.cl x d)) h.rep.class_eq).symm

end EvenHomogeneous

def first (p : DoubleComplex.Act X D D)
    {e : S → Cohomology X} (h : ∀ s, EvenHomogeneous (e s)) : FilteredAction S D where
  total s := (h s).left p.total
  layer n s := (h s).left (p.p n)
  commutes_inclusion n s x := by
    exact (p.use_total (h s).rep.degree n x).trans (by rw [DoubleComplex.braid, (h s).eps, one_pow, one_smul]; rfl)

def last (p : DoubleComplex.EndAct D D X)
    {e : S → Cohomology X} (h : ∀ s, EvenHomogeneous (e s)) : FilteredAction S D where
  total s := (h s).right p.onTot
  layer n s := (h s).right (p.layer n)
  commutes_inclusion _ _ _ := p.onTot_inc ..

lemma saturated_filtered' (f : DoubleComplex.Arrow D E)
    (p : FilteredAction S D) (q : FilteredAction S E)
    (st : ∀ s x, f.onTot (p.total.c s x) = q.total.c s (f.onTot x))
    (sat : ∀ n, Saturated (p.layer n).h (q.layer n).h (mapH (f.f n))) :
    Saturated p.total.h q.total.h (mapH f.onTot) := by
  refine saturated_filtered f p q ?_ sat
  intro n s x
  have eq := st s (D.inc n x)
  rw [p.commutes_inclusion, f.onTot_inc, f.onTot_inc, q.commutes_inclusion] at eq
  simpa only [E.get_same] using congrArg (E.get n) eq

lemma map_pack {I : Type} {A B A' B' : I → Cochain}
    {f : Hom (tensorSum A B) (tensorSum A' B')}
    (i) {g : Hom (A i) (A' i)} {k : Hom (B i) (B' i)}
    (h : ∀ x y, f ((TensorSum.wrap A B i).e x y) =
      (TensorSum.wrap A' B' i).e (g x) (k y))
    (x y) : mapH f (pack A B i x y) =
      pack A' B' i (mapH g x) (mapH k y) := by
  obtain ⟨x, _, rfl⟩ := (A i).surj x
  obtain ⟨y, _, rfl⟩ := (B i).surj y
  exact (tensorSum A' B').cl_congr (h x y)

lemma bind_pack {I : Type} {A : I → Cochain}
    (p : ∀ i, Pairing X (A i) (A i)) (B : I → Cochain) (e : Cohomology X)
    (i x y) : (TensorSum.bind p (TensorSum.wrap A B)).H.e e (pack A B i x y) =
        pack A B i ((p i).H.e e x) y := by
  obtain ⟨e, _, rfl⟩ := X.surj e
  obtain ⟨x, _, rfl⟩ := (A i).surj x
  obtain ⟨y, _, rfl⟩ := (B i).surj y
  exact (tensorSum A B).cl_congr (TensorSum.bind_wrap ..)

lemma saturated_of_tensorSum {I : Type} {A A' : I → Cochain}
    (p : ∀ i, Pairing X (A i) (A i)) (q : ∀ i, Pairing X (A' i) (A' i))
    (B : I → Cochain) (e : S → Cohomology X)
    (g : ∀ i, Hom (A i) (A' i))
    (f : Hom (tensorSum A B) (tensorSum A' B))
    (sat : ∀ i, Saturated (fun s => (p i).H.e (e s)) (fun s => (q i).H.e (e s)) (mapH (g i)))
    (m : ∀ i x y, f ((TensorSum.wrap A B i).e x y) = (TensorSum.wrap A' B i).e (g i x) y) :
    Saturated (fun s => (TensorSum.bind p (TensorSum.wrap A B)).H.e (e s))
      (fun s => (TensorSum.bind q (TensorSum.wrap A' B)).H.e (e s)) (mapH f) := by
  refine saturated_tensorSum (right A B) (right A' B) (fun i s => (p i).H.e (e s))
    (fun i s => (q i).H.e (e s)) (fun i => (mapH (g i)).map) sat
    (fun i y s x => bind_pack p B (e s) i x y) (fun i y s x => bind_pack q B (e s) i x y) ?_
    (f := (mapH f).map)
  intro i y x
  have r := map_pack (f := f) (k := (B i).id) (g := g i) i (m i) x y
  rw [mapH_id] at r
  exact r

lemma saturated_lastFactor {I : Type} {B B' : I → Cochain}
    (p : ∀ i, Pairing (B i) X (B i)) (q : ∀ i, Pairing (B' i) X (B' i))
    (A : I → Cochain) (e : S → Cohomology X)
    (g : ∀ i, Hom (B i) (B' i))
    (f : Hom (tensorSum A B) (tensorSum A B'))
    (sat : ∀ i, Saturated (fun s => (p i).H.e.flip (e s)) (fun s => (q i).H.e.flip (e s))
        (mapH (g i)))
    (m : ∀ i x y, f ((TensorSum.wrap A B i).e x y) = (TensorSum.wrap A B' i).e x (g i y)) :
    Saturated (fun s => (TensorSum.bindLast p (TensorSum.wrap A B)).H.e.flip (e s))
      (fun s => (TensorSum.bindLast q (TensorSum.wrap A B')).H.e.flip (e s)) (mapH f) := by
  refine saturated_tensorSum (left A B) (left A B') (fun i s => (p i).H.e.flip (e s))
    (fun i s => (q i).H.e.flip (e s)) (fun i => (mapH (g i)).map) sat
    (fun i x s y => TensorSum.bindLast_coh A B p _ i x y (e s)) (fun i x s y => TensorSum.bindLast_coh A B' q _ i x y (e s)) ?_
    (f := (mapH f).map)
  intro i x y
  have r := map_pack (f := f) (g := (A i).id) (k := g i) i (m i) x y
  rw [mapH_id] at r
  exact r

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K S : Type} {A : IndexedCategory I} {B : IndexedCategory J} {Cj : IndexedCategory K}

abbrev leftAction (P : Morita.Bimodule A B) (i j) (e : S → A.cohomHom i i) (s : S) :
    P.cohomology i j →ₗ[ℂ] P.cohomology i j := P.leftAction (e s)

abbrev rightAction (P : Morita.Bimodule A B) (i j) (e : S → B.cohomHom j j) (s : S) :
    P.cohomology i j →ₗ[ℂ] P.cohomology i j := P.rightAction.flip (e s)

section Left

variable {P Q : Morita.Bimodule A B} (f : BimoduleMap P Q) (R : Morita.Bimodule B Cj)
    (i : I) (k : K)

private lemma tail (n) (j) (y) :
    ((BimoduleMap.id R).underlying.barMap f.underlying k i).T n j y = y := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    induction y using (R.underlying.left k).cons_induction with
    | _zero => exact (((BimoduleMap.id R).underlying.barMap f.underlying k i).T _ _).map_zero
    | _add x y hx hy =>
      exact ((((BimoduleMap.id R).underlying.barMap f.underlying k i).T _ _).map_add _ _).trans
        (congrArg₂ (·+·) hx hy)
    | _cons b x y =>
      exact (((BimoduleMap.id R).underlying.barMap f.underlying k i).T_cons n b j x y).trans
        (congrArg _ (ih b y))

lemma saturated_append
    (e : S → A.cohomHom i i) (h : ∀ s, EvenHomogeneous (e s))
    (sat : ∀ j, Saturated (leftAction P i j e) (leftAction Q i j e) f.mapCohomology) :
    Saturated (leftAction (P ⊚ R) i k e) (leftAction (Q ⊚ R) i k e)
      (f.barMap (.id R)).mapCohomology := by
  refine saturated_filtered' ((BimoduleMap.id R).underlying.barMap f.underlying k i).arrow
    (first ((P.underlying.initialAct i i).staged (R.underlying.left k)) h)
    (first ((Q.underlying.initialAct i i).staged (R.underlying.left k)) h)
    (fun s x => (f.barMap (.id R)).underlying.left_natural k i i (h s).rep.val x) ?_
  intro n
  refine saturated_of_tensorSum (fun j => P.pairLeft i i j) (fun j => Q.pairLeft i i j)
    ((R.underlying.left k).T n) e (f.app i) (((BimoduleMap.id R).underlying.barMap f.underlying k i).layer n) sat ?_
  intro j x y
  exact (((BimoduleMap.id R).underlying.barMap f.underlying k i).layer_box n j x y).trans
    (congrArg _ (tail f R i k n j y))

end Left

variable {P Q : Morita.Bimodule B Cj} (f : BimoduleMap P Q) (R : Morita.Bimodule A B)
    (i : I) (k : K) (e : S → Cj.cohomHom k k)

private lemma saturated_terminalAction (sat : ∀ j, Saturated (rightAction P j k e)
      (rightAction Q j k e) f.mapCohomology) (n) (j) :
    Saturated (fun s => ((P.underlying.terminalAct k k).extendT n j).H.e.flip (e s))
      (fun s => ((Q.underlying.terminalAct k k).extendT n j).H.e.flip (e s))
        (mapH ((f.underlying.barMap (BimoduleMap.id R).underlying k i).T n j)) := by
  induction n generalizing j with
  | zero => exact sat j
  | succ n ih =>
    exact saturated_lastFactor ((P.underlying.terminalAct k k).extendT n)
      ((Q.underlying.terminalAct k k).extendT n)
      (fun j' => B.homComplex j' j) e ((f.underlying.barMap (BimoduleMap.id R).underlying k i).T n) ((f.underlying.barMap (BimoduleMap.id R).underlying k i).T (n+1) j) ih ((f.underlying.barMap (BimoduleMap.id R).underlying k i).T_cons n · j)

lemma saturated_prepend (h : ∀ s, EvenHomogeneous (e s))
    (sat : ∀ j, Saturated (rightAction P j k e) (rightAction Q j k e) f.mapCohomology) :
    Saturated (rightAction (R ⊚ P) i k e) (rightAction (R ⊚ Q) i k e)
      ((BimoduleMap.id R).barMap f).mapCohomology := by
  refine saturated_filtered' (f.underlying.barMap (BimoduleMap.id R).underlying k i).arrow
    (last ((P.underlying.terminalAct k k).staged (R.underlying.right i)) h)
    (last ((Q.underlying.terminalAct k k).staged (R.underlying.right i)) h)
    (fun s x => ((BimoduleMap.id R).barMap f).underlying.right_natural k k i x (h s).rep.val) ?_
  exact fun n => saturated_lastFactor ((P.underlying.terminalAct k k).extendT n)
    ((Q.underlying.terminalAct k k).extendT n)
    (R.c i) e ((f.underlying.barMap (BimoduleMap.id R).underlying k i).T n) ((f.underlying.barMap (BimoduleMap.id R).underlying k i).layer n) (saturated_terminalAction f R i k e sat n) ((f.underlying.barMap (BimoduleMap.id R).underlying k i).layer_box n)

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {D X Y Z : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module ℂ X] [Module ℂ Y] [Module ℂ Z]

abbrev subact (S : Set D) (a : D → X →ₗ[ℂ] X) := fun s : S => a s

abbrev applyAction (a : D → X →ₗ[ℂ] X) := fun s x => a s x

variable {S : Set D}
  {a : D → X →ₗ[ℂ] X} {b : D → Y →ₗ[ℂ] Y} {f : X → Y}

lemma saturated_of_localIso (h : FractionCriterion S (applyAction a) (applyAction b) f)
    (step : ∀ s ∈ S, ∀ x, f (a s x) = b s (f x)) :
    Saturated (subact S a) (subact S b) f where
  step s := step _ s.2
  ker x e := by obtain ⟨s,m,z⟩ := h.kernel_torsion x e; exact ⟨[⟨s,m⟩],z⟩
  sur y := by obtain ⟨s,m,x,z⟩ := h.clearsDenominators y; exact ⟨[⟨s,m⟩],x,z⟩

def ClosedUnderWords (S : Set D) (a : D → X →ₗ[ℂ] X) : Prop :=
  ∀ w, ∃ s ∈ S, ∀ x, wordAction (subact S a) w x = a s x

lemma localIso_of_saturated (hx : ClosedUnderWords S a) (hy : ClosedUnderWords S b)
    (h : Saturated (subact S a) (subact S b) f)
    (units : ∀ s ∈ S, Bijective (b s)) :
    FractionCriterion S (applyAction a) (applyAction b) f where
  action_bijective := units
  kernel_torsion x e := by
    obtain ⟨w, d⟩ := h.ker x e
    obtain ⟨s, m, t⟩ := hx w
    exact ⟨s, m, (t x).symm.trans d⟩
  clearsDenominators y := by
    obtain ⟨w, x, d⟩ := h.sur y
    obtain ⟨s, m, t⟩ := hy w
    exact ⟨s, m, x, (t y).symm.trans d⟩

lemma closedUnderWords [One D] [Mul D] (i : 1 ∈ S) (p : ∀ {s t}, s ∈ S → t ∈ S → s * t ∈ S)
    (h : ∀ x, a 1 x = x)
    (step : ∀ s ∈ S, ∀ t ∈ S, ∀ x, a (s*t) x = a s (a t x)) : ClosedUnderWords S a := by
  intro w
  induction w with
  | nil => exact ⟨1,i, fun x => (h x).symm⟩
  | cons s w ih =>
    obtain ⟨t, m, l⟩ := ih
    exact ⟨_, p s.2 m, fun x => (congrArg (a s) (l x)).trans (step _ s.2 _ m x).symm⟩

section Action

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {i : I} {j : J} {T : Set (EndFamily A)}

abbrev den (A : IndexedCategory I) (i : I) (s : EndFamily A) := (s i).val

abbrev across {g : I → J} (F : QuasiFunctor A B g) (i : I) (s : EndFamily A) :=
  F.mapCohomology (den A i s)

lemma leftClosedUnderWords (P : Morita.Bimodule A B) (i j) (h : OreSystem T) :
    ClosedUnderWords T (leftAction P i j (den A i)) :=
  closedUnderWords h.one_mem h.mul_mem one_leftAction (fun _ _ _ _ _ => leftAction_assoc ..)

lemma rightClosedUnderWords (P : Morita.Bimodule B A) (j i) (h : OreSystem T) :
    ClosedUnderWords T (rightAction P j i (den A i)) := by
  refine closedUnderWords h.one_mem h.mul_mem rightAction_one ?_
  intro s m t n x
  rw [h.comm m n]
  exact (rightAction_assoc x (den A i t) (den A i s)).symm

lemma leftClosedUnderWords' {g : I → J} (F : QuasiFunctor A B g) (P : Morita.Bimodule B C) (i k)
    (h : OreSystem T) :
    ClosedUnderWords T (leftAction P (g i) k (across F i)) := by
  refine closedUnderWords h.one_mem h.mul_mem ?_ ?_
  · intro x
    change F.mapCohomology (A.one i) ▷ x = x
    rw [F.mapCohomology_one, one_leftAction]
  · intro s m t n x
    change F.mapCohomology ((s i).val ⋄ (t i).val) ▷ x = _
    rw [F.mapCohomology_mul, leftAction_assoc]

lemma rightClosedUnderWords' {g : I → J} (F : QuasiFunctor A B g) (P : Morita.Bimodule C B) (k i)
    (h : OreSystem T) :
    ClosedUnderWords T (rightAction P k (g i) (across F i)) := by
  refine closedUnderWords h.one_mem h.mul_mem ?_ ?_
  · intro x
    change x ◁ F.mapCohomology (A.one i) = x
    rw [F.mapCohomology_one, rightAction_one]
  · intro s m t n x
    rw [h.comm m n]
    change x ◁ F.mapCohomology ((t i).val ⋄ (s i).val) = _
    rw [F.mapCohomology_mul, ← rightAction_assoc]
    rfl

lemma turnL (P : Morita.Bimodule A B) (j) (x : CohomologyEnd A i) (h : IsUnit x) :
    Bijective (fun y : P.cohomology i j => x.val ▷ y) := by
  obtain ⟨z, a, b⟩ := (invertible_iff_isUnit x.val).mpr h
  exact ⟨fun {u v} e => by
           have t :=
             congrArg (fun y : P.cohomology i j => z ▷ y) (show x.val ▷ u = x.val ▷ v from e)
           simpa only [← leftAction_assoc, b, one_leftAction] using t,
         fun y => ⟨z ▷ y,by dsimp only; rw [← leftAction_assoc,a,one_leftAction]⟩⟩

lemma turnR (P : Morita.Bimodule A B) (i) (x : CohomologyEnd B j) (h : IsUnit x) :
    Bijective (fun y : P.cohomology i j => y ◁ x.val) := by
  obtain ⟨z, a, b⟩ := (invertible_iff_isUnit x.val).mpr h
  exact ⟨fun {u v} e => by
           have t :=
             congrArg (fun y : P.cohomology i j => y ◁ z) (show u ◁ x.val = v ◁ x.val from e)
           simpa only [rightAction_assoc, a, rightAction_one] using t,
         fun y => ⟨y ◁ z,by dsimp only; rw [rightAction_assoc,b,rightAction_one]⟩⟩

end Action

variable {d : D → X → X} {e : D → Y → Y} {r : D → Z → Z}

omit [Module ℂ X] [Module ℂ Y] [Module ℂ Z] in
lemma localIso_of_triangle {f : X → Y} {g : X → Z}
    (h : FractionCriterion S d e f) (p : FractionCriterion S d r g)
    (fz : f 0 = 0) (fs : ∀ s ∈ S, ∀ x, f (d s x) = e s (f x))
    (ez : ∀ s ∈ S, e s 0 = 0) (rz : ∀ s ∈ S, r s 0 = 0)
    {k : Y → Z} (sub : ∀ y z, k (y-z) = k y - k z)
    (step : ∀ s ∈ S, ∀ y, k (e s y) = r s (k y))
    (sq : ∀ x, k (f x) = g x) :
    Bijective k := by
  constructor
  · suffices ∀ y, k y = 0 → y = 0 from
      fun y z a => sub_eq_zero.mp (this _ (by rw [sub, a, sub_self]))
    intro y z
    obtain ⟨s, m, x, t⟩ := h.clearsDenominators y
    obtain ⟨q, n, l⟩ := p.kernel_torsion x (by rw [← sq, ← t, step _ m, z, rz _ m])
    exact (h.action_bijective _ m).injective ((h.action_bijective _ n).injective
      (by rw [t,← fs _ n,l,fz,ez _ m,ez _ n]))
  · intro z
    obtain ⟨s, m, x, t⟩ := p.clearsDenominators z
    obtain ⟨y, u⟩ := (h.action_bijective _ m).surjective (f x)
    exact ⟨y, (p.action_bijective _ m).injective (by rw [← step _ m, u, sq, t])⟩

omit [Module ℂ X] [Module ℂ Y] in
lemma bijective_of_localIso {f : X → Y} (h : FractionCriterion S d e f)
    (sub : ∀ x y, f (x-y) = f x - f y)
    (step : ∀ s ∈ S, ∀ x, f (d s x) = e s (f x))
    (dz : ∀ s ∈ S, d s 0 = 0) (units : ∀ s ∈ S, Bijective (d s)) :
    Bijective f := by
  constructor
  · intro x y a
    obtain ⟨s, m, t⟩ := h.kernel_torsion (x-y) (by rw [sub, a, sub_self])
    exact sub_eq_zero.mp ((units _ m).injective (t.trans (dz _ m).symm))
  · intro y
    obtain ⟨s, m, x, t⟩ := h.clearsDenominators y
    obtain ⟨x, rfl⟩ := (units _ m).surjective x
    exact ⟨x, (h.action_bijective _ m).injective (by rw [t, step _ m])⟩

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J S : Type} {A : IndexedCategory I} {B : IndexedCategory J}

structure QuotientData (A : IndexedCategory I) {J : Type} (K : J → I) where
  B : IndexedCategory I
  F : DGFunctor A B
  kills (j) : B.one (F.obj (K j)) = 0
  saturated {S : Type} (x y : I) (e : S → A.cohomHom y y) (h : ∀ s, EvenHomogeneous (e s))
    (dead : ∀ (j) (a : A.cohomHom (K j) y), ∃ w, wordAction (fun s => A.mul (e s)) w a = 0) :
    Saturated (fun s => A.mul (e s)) (fun s => B.mul ((toQuasiFunctor F).mapCohomology (e s)))
      ((toQuasiFunctor F).mapCohomology (i := x) (i' := y))

open DGCat DGCat.DrinfeldQuotient

private lemma dead_bind {A : J → Cochain} {X : Cochain}
    (p : ∀ j, Pairing X (A j) (A j)) (B : J → Cochain)
    (e : S → Cohomology X)
    (dead : ∀ j a, ∃ w, Saturation.wordAction (fun s => (p j).H.e (e s)) w a = 0)
    (a) :
    ∃ w, Saturation.wordAction (fun s => (TensorSum.bind p (TensorSum.wrap A B)).H.e (e s)) w a =
      0 := by

  refine EventuallyIn.out (M := (· = 0)) ?_
  induction a using TensorSum.H_induction A B with
  | _zero => exact eventuallyIn_zero rfl
  | _add => exact EventuallyIn.add0 ‹_› ‹_›
  | _pack i x y =>
    intro w
    obtain ⟨u, eq⟩ := dead i (Saturation.wordAction (fun s => (p i).H.e (e s)) w x)
    have hm := mapWordAction (f := (pack A B i).flip y)
      (fun s z => (bind_pack p B (e s) i z y).symm)
    refine ⟨u, ?_⟩
    change Saturation.wordAction _ _ (Saturation.wordAction _ _ ((pack A B i).flip y x)) = 0
    rw [← hm, ← hm, eq, map_zero]

def dgQuotient (A : IndexedCategory I) (K : J → I) : QuotientData A K where
  B := .ofCategory (quotientCategory (A := A.toCategory) K)
  F := quotientFunctor (A := A.toCategory) K
  kills j := (Cochain.cl_eq0 ..).mpr ⟨_, d_contractingHomotopy (A := A.toCategory) K j⟩
  saturated {S} x y e h dead := by
    let L := A.semicategory.repr x
    let F :
        Morita.DGFunctor A (IndexedCategory.ofCategory (quotientCategory (A := A.toCategory) K)) :=
      quotientFunctor (A := A.toCategory) K
    let p := barAction (A := A.toCategory) K L y y
    have sat := (first p h).saturatedBase (fun n z =>
      dead_bind (fun j => A.compPair (K j) y y) (fun j => words (A := A.toCategory) K L n (K j)) e dead z)

    let B := IndexedCategory.ofCategory (quotientCategory (A := A.toCategory) K)
    have post : (fun s => B.mul (i := F.obj x) ((toQuasiFunctor F).mapCohomology (e s))) =
        fun s => p.total.H.e (e s) := by
      funext s
      rw [toQuasiFunctor_cohomology]
      obtain ⟨a, _, eq⟩ := (A.homComplex y y).surj (e s)
      rw [← eq]
      refine LinearMap.ext (fun z => ?_)
      obtain ⟨b, _, rfl⟩ := (B.homComplex _ _).surj z
      exact (B.homComplex _ _).cl_congr (compose_includeHom (A := A.toCategory) K x y y a b)
    change Saturated _ (fun s => B.mul ((toQuasiFunctor F).mapCohomology (e s)))
      ((toQuasiFunctor F).mapCohomology (i := x) (i' := y))
    rw [post, funext (toQuasiFunctor_cohomology F x y)]
    exact sat

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation
