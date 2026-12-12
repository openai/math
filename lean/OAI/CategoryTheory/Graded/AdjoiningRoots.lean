import OAI.CategoryTheory.Graded.GradedCenter

/-!
We adjoin square roots of central parameters to graded morphism spaces and recover the fixed part by
averaging over sign changes.
-/

/-! ## Adjoining square roots to Hom -/

namespace OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
set_option genInjectivity false

variable {S T U : GradedCategory}

/-- Parameters for scalar extension. -/
structure CentralFamily (S : GradedCategory) (L : Type) where
  element : L → S.Center

namespace CentralFamily

open scoped Classical symmDiff

variable {L : Type}
variable {w x y z : S}

lemma joint {M : Type} [CommMonoid M] (u : L → M) (p q : Finset L) :
    (∏ i ∈ p ∆ q, u i) * (∏ i ∈ p ∩ q, u i ^ 2) =
    (∏ i ∈ p, u i) * (∏ i ∈ q, u i) := by
  have dis : Disjoint (p ∆ q) (p ∩ q) := Finset.disjoint_left.mpr (by
    intro i m n
    rw [Finset.mem_symmDiff] at m
    rw [Finset.mem_inter] at n
    rcases m with m|m
    · exact m.2 n.2
    · exact m.2 n.1)
  have eq : (p ∆ q) ∪ (p ∩ q) = p ∪ q := by
    ext i
    by_cases a : i ∈ p <;> by_cases b : i ∈ q <;> simp [Finset.mem_symmDiff, a, b]
  rw [Finset.prod_pow, sq, ← mul_assoc, ← Finset.prod_union dis, eq, Finset.prod_union_inter]

variable (P : CentralFamily S L)

def overlapFactor (p q : Finset L) : S.Center := ∏ i ∈ p ∩ q, P.element i

lemma overlapFactor_empty (p : Finset L) : P.overlapFactor p ∅ = 1 := by simp [overlapFactor]

lemma empty_overlapFactor (p : Finset L) : P.overlapFactor ∅ p = 1 := by simp [overlapFactor]

lemma overlapFactor_comm (p q : Finset L) : P.overlapFactor p q = P.overlapFactor q p := by
  rw [overlapFactor, overlapFactor, Finset.inter_comm]

lemma overlapFactor_assoc (p q r : Finset L) :
    P.overlapFactor (p ∆ q) r * P.overlapFactor p q =
    P.overlapFactor p (q ∆ r) * P.overlapFactor q r := by
  have eq : ((p ∆ q) ∩ r) ∪ (p ∩ q) = (p ∩ (q ∆ r)) ∪ (q ∩ r) := by
    ext i
    by_cases a : i ∈ p <;> by_cases b : i ∈ q <;> by_cases c : i ∈ r <;>
      simp [Finset.mem_symmDiff, a, b, c]
  have dis : Disjoint ((p ∆ q) ∩ r) (p ∩ q) := by
    rw [Finset.disjoint_left]
    intro i m n
    obtain ⟨a, b⟩ := Finset.mem_inter.mp n
    simp [Finset.mem_symmDiff, a, b] at m
  have dis' : Disjoint (p ∩ (q ∆ r)) (q ∩ r) := by
    rw [Finset.disjoint_left]
    intro i m n
    obtain ⟨a, b⟩ := Finset.mem_inter.mp n
    simp [Finset.mem_symmDiff, a, b] at m
  unfold overlapFactor
  rw [← Finset.prod_union dis, eq, Finset.prod_union dis']

def monomial (p : Finset L) : S.h x y →ₗ[ℂ] (Finset L → S.h x y) :=
  LinearMap.single ℂ (fun _ => S.h x y) p

lemma monomial_apply (p : Finset L) (a : S.h x y) (q) :
    monomial p a q = if q = p then a else 0 :=
  Pi.single_apply p a q

def homogeneousHom (d : Degree) : Submodule ℂ (Finset L → S.h x y) where
  carrier := {f | ∀ p, S.IsHomogeneous d (f p)}
  add_mem' h k p := (h p).add (k p)
  zero_mem' _ := IsHomogeneous.zero
  smul_mem' t _ h p := (h p).smul t

lemma monomial_grade {a : S.h x y} (p : Finset L) {d} (g : S.IsHomogeneous d a) :
    monomial p a ∈ homogeneousHom d := by
  intro q
  rw [monomial_apply]; split
  · exact g
  · exact IsHomogeneous.zero

variable [Fintype L]

lemma expand (f : Finset L → S.h x y) : ∑ p, monomial p (f p) = f := by
  funext q
  simp [Finset.sum_apply, monomial_apply]

@[elab_as_elim] lemma monomialInd (r : (Finset L → S.h x y) → Prop)
    (bud : ∀ p a, r (monomial p a))
    (add : ∀ f g, r f → r g → r (f+g)) (f) : r f := by
  rw [← expand f]
  refine Finset.sum_induction _ _ add ?_ (fun _ _ => bud _ _)
  simpa only [map_zero] using bud ∅ 0

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def sumCoefficients (u : Finset L → S.h x y →ₗ[ℂ] V) :
    (Finset L → S.h x y) →ₗ[ℂ] V where
  toFun f := ∑ p, u p (f p)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' t f := by simp [Finset.smul_sum]

lemma sumCoefficients_monomial (u : Finset L → S.h x y →ₗ[ℂ] V) (p) (a) :
    sumCoefficients u (monomial p a) = u p a := by
  change ∑ q, u q (monomial p a q) = _
  rw [Finset.sum_eq_single p]
  · simp [monomial_apply]
  · intro q _ n; simp [monomial_apply, n]
  · simp

end

def convolution :
    (Finset L → S.h y z) →ₗ[ℂ] (Finset L → S.h x y) →ₗ[ℂ] (Finset L → S.h x z) :=
  sumCoefficients (fun p => (sumCoefficients (fun q =>
    S.mul.flip.compr₂ ((monomial (p ∆ q)).comp (P.overlapFactor p q).act))).flip)

lemma convolution_monomial (p q : Finset L) (a : S.h y z) (b : S.h x y) :
    P.convolution (monomial p a) (monomial q b) =
      monomial (p ∆ q) ((P.overlapFactor p q).act (a ▪ b)) := by
  rw [convolution, sumCoefficients_monomial, LinearMap.flip_apply, sumCoefficients_monomial]
  rfl

lemma convolution_assoc (f : Finset L → S.h y z) (g : Finset L → S.h x y)
    (h : Finset L → S.h w x) :
    P.convolution (P.convolution f g) h = P.convolution f (P.convolution g h) := by
  induction f using monomialInd with
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
  | bud =>
    induction g using monomialInd with
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
    | bud =>
      induction h using monomialInd with
      | add _ _ a b => simp only [map_add, a, b]
      | bud =>
        rw [convolution_monomial, convolution_monomial, convolution_monomial, convolution_monomial,
          Center.act_outer, Center.act_inner, ← Center.mul_act, ← Center.mul_act,
          overlapFactor_assoc, S.assoc, symmDiff_assoc]

lemma convolution_empty (p : Finset L) (a : S.h y z) (b : S.h x y) :
    P.convolution (monomial p a) (monomial ∅ b) = monomial p (a ▪ b) := by
  rw [convolution_monomial, overlapFactor_empty, Center.one_act]; simp [Finset.symmDiff_def]

lemma empty_convolution (p : Finset L) (a : S.h y z) (b : S.h x y) :
    P.convolution (monomial ∅ a) (monomial p b) = monomial p (a ▪ b) := by
  rw [convolution_monomial, empty_overlapFactor, Center.one_act]; simp [Finset.symmDiff_def]

lemma convolution_grade {f : Finset L → S.h y z} {g : Finset L → S.h x y} {d e}
    (hf : f ∈ homogeneousHom d) (hg : g ∈ homogeneousHom e) :
    P.convolution f g ∈ homogeneousHom (d+e) := by
  rw [← expand f, ← expand g, map_sum P.convolution, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro p _
  rw [map_sum]
  apply Submodule.sum_mem
  intro q _
  rw [convolution_monomial]
  exact monomial_grade _ ((P.overlapFactor p q).act_grade ((hf p).mul (hg q)))

def rootExtension : GradedCategory where
  Obj := S
  h x y := Finset L → S.h x y
  homogeneousPart _ _ := homogeneousHom
  span _ g add f := by
    induction f using monomialInd with
    | add _ _ a b => exact add _ _ a b
    | bud p a =>
      induction a using S.homogeneousPartInd with
      | band d a h => exact g d _ (monomial_grade p h)
      | add _ _ b c => rw [map_add]; exact add _ _ b c
  mul := P.convolution
  one x := monomial ∅ (S.one x)

  assoc := P.convolution_assoc
  mul_one f := by
    induction f using monomialInd with
    | bud => rw [convolution_empty,S.mul_one]
    | add _ _ a b => rw [map_add,LinearMap.add_apply,a,b]
  one_mul f := by
    induction f using monomialInd with
    | bud => rw [empty_convolution,S.one_mul]
    | add _ _ a b => rw [map_add,a,b]
  one_mem _ := monomial_grade ∅ (S.one_g _)
  mul_mem := P.convolution_grade

def embedBase : S.GradedFunctor P.rootExtension where
  obj x := x
  h := monomial ∅
  grade := monomial_grade ∅
  iden _ := rfl
  comp a b := (P.convolution_empty ∅ a b).symm

@[elab_as_elim] lemma objInd (r : (x : P.rootExtension) → Prop)
    (inset : ∀ x, r (P.embedBase.obj x)) (x) : r x := inset x

abbrev arrow (x y : S) := P.rootExtension.h (P.embedBase.obj x) (P.embedBase.obj y)

def includeTerm (p : Finset L) : S.h x y →ₗ[ℂ] P.arrow x y :=
  monomial p

def coefficient (p : Finset L) : P.arrow x y →ₗ[ℂ] S.h x y :=
  { toFun := fun f => f p
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma coefficient_includeTerm (p q : Finset L) (a : S.h x y) :
    P.coefficient p (P.includeTerm q a) = if p = q then a else 0 :=
  monomial_apply ..

lemma coefficient_embedBase (a : S.h x y) :
    P.coefficient ∅ (P.embedBase.h a) = a := by
  exact (P.coefficient_includeTerm ∅ ∅ a).trans (ite_eq_left rfl)

lemma embedBase_injective (x y) : Function.Injective (P.embedBase.h (x := x) (y := y)) :=
  Function.LeftInverse.injective (g := P.coefficient ∅) (P.coefficient_embedBase)

lemma coefficient_ext {f g : P.arrow x y} (h : ∀ p, P.coefficient p f = P.coefficient p g) :
    f = g := funext h

lemma includeTerm_grade (p) {d} {a : S.h x y} (g : S.IsHomogeneous d a) :
    P.rootExtension.IsHomogeneous d (P.includeTerm p a) := monomial_grade p g

lemma coefficient_grade (p) {d} {f : P.arrow x y} (g : P.rootExtension.IsHomogeneous d f) :
    S.IsHomogeneous d (P.coefficient p f) := g p

lemma decomp (f : P.arrow x y) : ∑ p, P.includeTerm p (P.coefficient p f) = f := expand f

lemma includeTerm_empty (a : S.h x y) : P.includeTerm ∅ a = P.embedBase.h a := rfl

lemma includeTerm_mul (p q) (a : S.h y z) (b : S.h x y) :
    P.includeTerm p a ▪ P.includeTerm q b = P.includeTerm (p ∆ q) ((P.overlapFactor p q).act
        (a ▪ b)) :=
  P.convolution_monomial ..

lemma includeTerm_embedBase (p) (a : S.h y z) (b : S.h x y) :
    P.includeTerm p a ▪ P.embedBase.h b = P.includeTerm p (a ▪ b) := P.convolution_empty ..

lemma embedBase_includeTerm (p) (a : S.h y z) (b : S.h x y) :
    P.embedBase.h a ▪ P.includeTerm p b = P.includeTerm p (a ▪ b) := P.empty_convolution ..

@[elab_as_elim] lemma includeTermInd (r : P.arrow x y → Prop)
    (tag : ∀ p a, r (P.includeTerm p a))
    (add : ∀ f g, r f → r g → r (f+g)) (f) : r f :=
  monomialInd _ tag add f

lemma coefficient_right (p) (f : P.arrow y z) (a : S.h x y) :
    P.coefficient p (f ▪ P.embedBase.h a) = P.coefficient p f ▪ a := by
  induction f using P.includeTermInd with
  | tag =>
    rw [includeTerm_embedBase, coefficient_includeTerm, coefficient_includeTerm]
    split
    · rfl
    · rw [zero_mul]
  | add _ _ h k =>
    rw [add_mul, map_add, map_add, h, k, add_mul]

lemma coefficient_left (p) (a : S.h y z) (f : P.arrow x y) :
    P.coefficient p (P.embedBase.h a ▪ f) = a ▪ P.coefficient p f := by
  induction f using P.includeTermInd with
  | tag =>
    rw [embedBase_includeTerm, coefficient_includeTerm, coefficient_includeTerm]
    split
    · rfl
    · rw [mul_zero]
  | add _ _ h k =>
    rw [mul_add, map_add, map_add, h, k, mul_add]

lemma hasDegree {d} :
    P.rootExtension.HasDegree (P.embedBase.obj x) (P.embedBase.obj y) d ↔ S.HasDegree x y d := by
  constructor
  · rintro ⟨f, g, n⟩
    by_contra h
    refine n (P.coefficient_ext (fun p => ?_))
    rw [map_zero]
    by_contra k
    exact h ⟨_, P.coefficient_grade p g, k⟩
  · rintro ⟨a, g, n⟩
    exact ⟨_, P.embedBase.grade g, fun h => n (P.embedBase_injective _ _
          (h.trans (map_zero _).symm))⟩

lemma map_generation {Q}
    (h : P.rootExtension.GeneratedBy (P.embedBase.obj x) (fun z d => ∃ y, Q y d ∧ z =
          P.embedBase.obj y)) :
    S.GeneratedBy x Q := by
  apply GeneratedByList.map_generation
  rw [← P.coefficient_embedBase (S.one x), P.embedBase.iden]
  refine h.test (fun a => S.GeneratedByList Q (P.coefficient ∅ a)) ?_ ?_ ?_
  · rw [map_zero]; exact .zero
  · intro _ _ h k; rw [map_add]; exact .add h k
  rintro t d f g ⟨y, m, eq⟩ gf gg
  subst t
  rw [← P.decomp f, GradedCategory.mul_sum, map_sum]
  refine .sum (fun p _ => ?_)
  have split : P.includeTerm p (P.coefficient p f) =
      P.includeTerm p (S.one y) ▪ P.embedBase.h (P.coefficient p f) := by rw [P.includeTerm_embedBase,S.one_mul]
  rw [split, ← P.rootExtension.assoc, P.coefficient_right]
  exact .factor m (P.coefficient_grade p gf)
    (P.coefficient_grade _ (gg.mulR (P.includeTerm_grade _ (S.one_g _))))

set_option backward.isDefEq.respectTransparency false in
def extendCenter : S.Center →ₐ[ℂ] P.rootExtension.Center :=
  -- Input glued on the same objects.
  Center.lift (fun x => (P.embedBase.endZero x).comp (component (S := S) x)) (by
    intro z x
    induction x using P.objInd
    rename_i x
    intro y
    induction y using P.objInd
    rename_i y
    intro f
    change P.embedBase.h (component y z).cls ▪ f = f ▪ P.embedBase.h (component x z).cls
    apply P.coefficient_ext
    intro p
    rw [coefficient_left, coefficient_right, z.nat])

lemma sends_extendCenter (z : S.Center) : P.embedBase.Sends z (P.extendCenter z) := fun _ => rfl

def squareRoot (i : L) : P.rootExtension.Center :=
  Center.mk (fun x => EndZero.mk (P.includeTerm {i} (S.one x)) (P.includeTerm_grade _ (S.one_g _)))
    (by
    intro x y
    induction x using P.objInd
    induction y using P.objInd
    rename_i x y
    intro f
    change P.includeTerm {i} (S.one y) ▪ f = f ▪ P.includeTerm {i} (S.one x)
    induction f using P.includeTermInd with
    | tag q a =>
      rw [includeTerm_mul, includeTerm_mul, S.one_mul, S.mul_one, overlapFactor_comm, symmDiff_comm]
    | add _ _ h k => rw [mul_add,add_mul,h,k])

lemma squareRoot_cls (i) (x) :
    (component (P.embedBase.obj x) (P.squareRoot i)).cls = P.includeTerm {i} (S.one x) := rfl

lemma squareRoot_sq (i) : (P.squareRoot i)^2 = P.extendCenter (P.element i) := by
  apply Center.ext
  intro x
  induction x using P.objInd
  rename_i x
  rw [sq, map_mul, ← P.sends_extendCenter (P.element i) x]
  apply EndZero.ext
  rw [EndZero.mul_cls, P.squareRoot_cls, P.includeTerm_mul, S.one_mul, Center.act_id]
  have e : ({i} : Finset L) ∆ {i} = ∅ := symmDiff_self _
  have t : P.overlapFactor {i} {i} = P.element i := by simp [overlapFactor]
  rw [e, t, P.includeTerm_empty]
  rfl

lemma includeTerm_insert {i : L} {p : Finset L} (n : i ∉ p) (a : S.h x y) :
    P.includeTerm (insert i p) a = (P.squareRoot i).act (P.includeTerm p a) := by
  have e : ({i} : Finset L) ∆ p = insert i p := by
    ext j
    by_cases h : j = i
    · subst j; simp [Finset.mem_symmDiff, n]
    · simp [Finset.mem_symmDiff, h]
  have t : P.overlapFactor {i} p = 1 := by
    have g : ({i} : Finset L) ∩ p = ∅ := by
      ext j
      by_cases h : j = i
      · subst j; simp [n]
      · simp [h]
    rw [overlapFactor, g, Finset.prod_empty]
  rw [Center.act_left, squareRoot_cls, includeTerm_mul, e, t, Center.one_act, S.one_mul]

@[elab_as_elim] lemma squareRootInd (r : P.arrow x y → Prop)
    (inset : ∀ a, r (P.embedBase.h a))
    (add : ∀ f g, r f → r g → r (f+g))
    (wave : ∀ i f, r f → r ((P.squareRoot i).act f))
    (f) : r f := by
  induction f using P.includeTermInd with
  | add _ _ a b => exact add _ _ a b
  | tag p a =>
    induction p using Finset.induction_on with
    | empty => exact inset _
    | @insert i p n ih =>
      rw [P.includeTerm_insert n]
      exact wave _ _ ih

lemma squareRootGrade {f : P.arrow x y} {d} (g : P.rootExtension.IsHomogeneous d f)
    (r : P.arrow x y → Prop)
    (inset : ∀ a, S.IsHomogeneous d a → r (P.embedBase.h a))
    (add : ∀ f h, r f → r h → r (f+h))
    (wave : ∀ i f, r f → r ((P.squareRoot i).act f)) :
    r f := by
  rw [← P.decomp f]
  refine Finset.sum_induction _ _ add (by simpa only [map_zero] using inset 0 IsHomogeneous.zero) ?_
  intro p m; clear m
  have k := P.coefficient_grade p g
  generalize P.coefficient p f = a at k ⊢
  induction p using Finset.induction_on with
  | empty => exact inset _ k
  | @insert i p n ih =>
    rw [P.includeTerm_insert n]
    exact wave _ _ ih

section
variable (F : S.GradedFunctor T) (u : L → T.Center)

def castArrow : P.arrow x y →ₗ[ℂ] T.h (F.obj x) (F.obj y) :=
  sumCoefficients (x := x) (y := y) (fun p => (∏ i ∈ p, u i).act.comp F.h)

lemma castArrow_includeTerm (p) (a : S.h x y) :
    P.castArrow F u (P.includeTerm p a) = (∏ i ∈ p, u i).act (F.h a) :=
  sumCoefficients_monomial (fun p => (∏ i ∈ p, u i).act.comp F.h) p a

lemma castArrow_embedBase (a : S.h x y) :
    P.castArrow F u (P.embedBase.h a) = F.h a := by
  rw [← P.includeTerm_empty, P.castArrow_includeTerm, Finset.prod_empty, Center.one_act]

lemma castArrow_grade {d} {f : P.arrow x y} (g : P.rootExtension.IsHomogeneous d f) :
    T.IsHomogeneous d (P.castArrow F u f) := by
  rw [← P.decomp f, map_sum]
  refine IsHomogeneous.sum (fun p _ => ?_)
  rw [castArrow_includeTerm]
  exact Center.act_grade _ (F.grade (P.coefficient_grade p g))

variable (wit : ∀ i, F.Sends (P.element i) ((u i)^2))

include wit in
lemma castArrow_mul (f : P.arrow y z) (g : P.arrow x y) :
    P.castArrow F u (f ▪ g) = P.castArrow F u f ▪ P.castArrow F u g := by
  induction f using P.includeTermInd with
  | add _ _ a b => rw [add_mul,map_add,map_add,a,b,add_mul]
  | tag p a =>
    induction g using P.includeTermInd with
    | add _ _ h k => rw [mul_add,map_add,map_add,h,k,mul_add]
    | tag q b =>
      have h : F.Sends (P.overlapFactor p q) (∏ i ∈ p ∩ q, u i ^ 2) :=
        GradedFunctor.Sends.prod _ (fun i _ => wit i)
      rw [P.includeTerm_mul, castArrow_includeTerm, castArrow_includeTerm, castArrow_includeTerm,
          h.act,
        ← Center.mul_act, joint, F.comp, Center.mul_act, Center.act_outer, Center.act_inner]

def lift : P.rootExtension.GradedFunctor T where
  obj x := F.obj x
  h := P.castArrow F u
  grade := P.castArrow_grade F u
  comp := P.castArrow_mul F u wit
  iden x := (P.castArrow_embedBase F u (S.one x)).trans (F.iden x)

lemma lift_embedBase (a : S.h x y) :
    (P.lift F u wit).h (P.embedBase.h a) = F.h a :=
  P.castArrow_embedBase ..

lemma lift_includeTerm (p) (a : S.h x y) :
    (P.lift F u wit).h (P.includeTerm p a) = (∏ i ∈ p, u i).act (F.h a) :=
  P.castArrow_includeTerm ..

lemma lift_squareRoot (i) : (P.lift F u wit).Sends (P.squareRoot i) (u i) := by
  apply GradedFunctor.Sends.of_cls
  intro x
  induction x using P.objInd
  rw [squareRoot_cls, lift_includeTerm, Finset.prod_singleton, F.iden, Center.act_id]
  rfl

lemma lift_extendCenter {z w'} (s : F.Sends z w') :
    (P.lift F u wit).Sends (P.extendCenter z) w' := by
  apply GradedFunctor.Sends.of_cls
  intro x
  induction x using P.objInd
  rw [← (P.sends_extendCenter z).cls, P.lift_embedBase]
  exact s.cls _

end

/-- Deck involution (all signs). -/
def flip : P.rootExtension.GradedFunctor P.rootExtension :=
  P.lift P.embedBase (fun i => -P.squareRoot i) (fun i => by
    rw [neg_sq, P.squareRoot_sq]
    exact P.sends_extendCenter _)

lemma flip_squareRoot (i) : P.flip.Sends (P.squareRoot i) (-P.squareRoot i) :=
  P.lift_squareRoot _ (fun i => -P.squareRoot i) _ _

lemma flip_extendCenter (z) : P.flip.Sends (P.extendCenter z) (P.extendCenter z) :=
  P.lift_extendCenter _ (fun i => -P.squareRoot i) _ (P.sends_extendCenter z)

lemma flip_embedBase (a : S.h x y) :
    P.flip.h (P.embedBase.h a) = P.embedBase.h a :=
  P.lift_embedBase ..

lemma flip_includeTerm (i : L) (a : S.h x y) :
    P.flip.h (P.includeTerm {i} a) = -P.includeTerm {i} a := by
  unfold flip
  rw [lift_includeTerm, Finset.prod_singleton, Center.act_left, map_neg]
  change (-(component _ (P.squareRoot i)).cls) ▪ P.embedBase.h a = _
  rw [map_neg, LinearMap.neg_apply, P.squareRoot_cls, P.includeTerm_embedBase, S.one_mul]

abbrev conjugateHom (x y : P.rootExtension) : P.rootExtension.h x y →ₗ[ℂ] P.rootExtension.h x y :=
  P.flip.h

lemma average [Subsingleton L] (f : P.arrow x y) :
    f + P.conjugateHom _ _ f = P.embedBase.h (P.coefficient ∅ f) + P.embedBase.h
      (P.coefficient ∅ f) := by
  induction f using P.includeTermInd with
  | add _ _ h k => rw [map_add,map_add,map_add,add_add_add_comm,h,k,add_add_add_comm]
  | tag p a =>
    by_cases e : p = ∅
    · subst p
      rw [P.includeTerm_empty, P.coefficient_embedBase]
      exact congrArg (_ + ·) (P.flip_embedBase a)
    · obtain ⟨i, m⟩ := Finset.nonempty_iff_ne_empty.mpr e
      have eq : p = {i} := by ext j; rw [Subsingleton.elim j i]; simp [m]
      subst p
      have r : P.conjugateHom _ _ (P.includeTerm {i} a) = -P.includeTerm {i} a :=
        P.flip_includeTerm i a
      rw [P.coefficient_includeTerm, ite_eq_right (Ne.symm e), map_zero, r, add_neg_cancel,
          zero_add]

lemma fixed [Subsingleton L] {f : P.arrow x y} (e : P.conjugateHom _ _ f = f) :
    P.embedBase.h (P.coefficient ∅ f) = f := by
  have h := (P.average f).symm
  rw [e, ← two_smul ℂ, ← two_smul ℂ] at h
  apply_fun ((2 : ℂ)⁻¹ • ·) at h
  rwa [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0),
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at h

end CentralFamily

end

end OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory
