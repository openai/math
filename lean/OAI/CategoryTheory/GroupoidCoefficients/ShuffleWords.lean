import OAI.CategoryTheory.GroupoidCoefficients.SuperAlgebras

/-!
The signed shuffle multiplication on words in a homogeneous basis defines a graded supercommutative
algebra.
-/

/-! Construction of `shuffle` (the shuffle algebra). -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct
open _root_.CategoryTheory Function

open OAI.RepresentationTheory.Graded OAI.Algebra.BigradedComplex SuperAlgebra

variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (L : Grading ℂ U) (M : Grading ℂ V) (N : Grading ℂ W)

namespace Shuffle.Raw
open BigradedDG

structure Letter where
  wt : Degree
  basisIndex : Module.Free.ChooseBasisIndex ℂ (L.component wt)

private abbrev basis (i : Degree) := Module.Free.chooseBasis ℂ (L.component i)

def basisVector (a : Letter L) : U := basis L a.wt a.basisIndex

theorem degree_basisVector (a : Letter L) : basisVector L a ∈ L.component a.wt :=
  (basis L a.wt a.basisIndex).2

private def restrict (i : Degree) : U →ₗ[ℂ] L.component i :=
  (L.proj i).codRestrict _ fun x => L.mem_component.mpr (L.proj_idempotent _ x)

def span (f : Letter L → V) : U →ₗ[ℂ] V :=
  L.sumMaps fun i => ((basis L i).constr ℂ (fun t => f ⟨i, t⟩)).comp (restrict L i)

theorem span_basisVector (f : Letter L → V) (a : Letter L) :
    span L f (basisVector L a) = f a := by
  have : restrict L a.wt (basisVector L a) = basis L a.wt a.basisIndex :=
    Subtype.ext (L.mem_component.mp (degree_basisVector L a))
  rw [span, L.sumMaps_apply (degree_basisVector L a), LinearMap.comp_apply,
      this, Module.Basis.constr_basis]

@[elab_as_elim]
theorem letter_induction (x : U) {P : U → Prop}
    (zero : P 0)
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (add : ∀ x y, P x → P y → P (x+y))
    (tell : ∀ a, P (basisVector L a)) : P x := by
  induction x using L.induction with
  | A => exact add _ _ ‹_› ‹_›
  | H i x hx =>
    have h : (⟨x, hx⟩ : L.component i) ∈ Submodule.span ℂ (Set.range (basis L i)) := by
      rw [Module.Basis.span_eq]
      trivial
    exact Submodule.span_induction (p := fun y _ => P y.val)
      (by rintro _ ⟨t, rfl⟩; exact tell ⟨i, t⟩) zero
      (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) h

def T : Type := List (Letter L) →₀ ℂ

instance : AddCommGroup (T L) := inferInstanceAs (AddCommGroup (_ →₀ ℂ))

instance : Module ℂ (T L) := inferInstanceAs (Module ℂ (_ →₀ ℂ))

def coordinateClass (p : List (Letter L)) : T L :=
  Finsupp.single p 1

instance : One (T L) := ⟨coordinateClass L []⟩

irreducible_def lift (f : List (Letter L) → V) : T L →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ f

theorem lift_coordinateClass (f : List (Letter L) → V) (p) :
    lift L f (coordinateClass L p) = f p := by
  rw [lift]
  change Finsupp.linearCombination ℂ f (Finsupp.single p 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

def coeff (p : List (Letter L)) : T L →ₗ[ℂ] ℂ := Finsupp.lapply p

theorem coeff_coordinateClass (p q : List (Letter L)) :
    coeff L p (coordinateClass L q) = if q = p then 1 else 0 :=
  Finsupp.single_apply

theorem coeff_ext {x y : T L} (h : ∀ p, coeff L p x = coeff L p y) : x = y :=
  Finsupp.ext h

@[elab_as_elim]
theorem coordinateClass_induction (x : T L) {P : T L → Prop}
    (ofCoordinateClass : ∀ p, P (coordinateClass L p))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  have z := smul 0 _ (ofCoordinateClass [])
  rw [zero_smul] at z
  refine Finsupp.induction (motive := P) x z ?_
  intro a c y _ _ ih
  have h : c • Raw.coordinateClass L a = Finsupp.single a c := by
    change c • Finsupp.single a (1 : ℂ) = _
    simp
  exact add _ _ (h ▸ smul c _ (ofCoordinateClass a)) ih

def put : U →ₗ[ℂ] T L →ₗ[ℂ] T L :=
  span L fun a => lift L fun p => coordinateClass L (a::p)

theorem put_coordinateClass (a : Letter L) (p) :
    put L (basisVector L a) (coordinateClass L p) = coordinateClass L (a::p) := by
  rw [put, span_basisVector, lift_coordinateClass]

@[elab_as_elim]
theorem induction (x : T L) {P : T L → Prop}
    (one : P 1)
    (put : ∀ u x, P x → P (put L u x))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  refine coordinateClass_induction L x ?_ smul add
  intro p
  induction p with
  | nil => exact one
  | cons a p ih => rw [← put_coordinateClass]; exact put _ _ ih

/-- Defining a map from unit and nonempty cases. -/
def branch (v : V) (f : U →ₗ[ℂ] T L →ₗ[ℂ] V) : T L →ₗ[ℂ] V :=
  lift L fun
    | [] => v
    | a::p => f (basisVector L a) (coordinateClass L p)

theorem branch_one (v : V) (f) : branch L v f 1 = v :=
  (lift_coordinateClass L _ []).trans (by rfl)

private theorem from_coordinateClass (vput : U →ₗ[ℂ] T L →ₗ[ℂ] V) (g : T L →ₗ[ℂ] V)
    (h : ∀ a p, g (coordinateClass L (a::p)) = vput (basisVector L a) (coordinateClass L p))
    (u : U) (x : T L) : g (put L u x) = vput u x := by
  induction u using letter_induction L with
  | zero => simp
  | add => simp [*]
  | smul => simp [*]
  | tell =>
    induction x using coordinateClass_induction L with
    | add => simp [*]
    | smul => simp [*]
    | ofCoordinateClass => rw [put_coordinateClass, h]

theorem branch_put (v : V) (f) (u x) : branch L v f (put L u x) = f u x :=
  from_coordinateClass L f (branch L v f) (fun a p => lift_coordinateClass L _ (a::p)) u x

/-- Fold a word. -/
def fold (v : V) (f : U →ₗ[ℂ] V →ₗ[ℂ] V) : T L →ₗ[ℂ] V :=
  lift L fun p => p.foldr (fun a => f (basisVector L a)) v

theorem fold_one (v : V) (f) : fold L v f 1 = v :=
  lift_coordinateClass L _ []

theorem fold_put (v : V) (f) (u x) :
    fold L v f (put L u x) = f u (fold L v f x) := by
  refine from_coordinateClass L ((fold L v f).lcomp ℂ V ∘ₗ f) (fold L v f) ?_ u x
  intro a p
  change fold L v f (coordinateClass L (a::p)) = f (basisVector L a)
    (fold L v f (coordinateClass L p))
  rw [fold, lift_coordinateClass, lift_coordinateClass]; rfl

abbrev ε₀ : T L →ₗ[ℂ] ℂ := coeff L []

theorem ε₀_coordinateClass (p) :
    ε₀ L (coordinateClass L p) = if p = [] then 1 else 0 := coeff_coordinateClass ..

theorem ε₀_one : ε₀ L 1 = 1 := (ε₀_coordinateClass L []).trans (ite_eq_left rfl)

theorem ε₀_put (u x) : ε₀ L (put L u x) = 0 := by
  exact from_coordinateClass L 0 (ε₀ L) (fun _ _ => by simp [ε₀_coordinateClass]) u x

def act (f : U →ₗ[ℂ] V) : T L →ₗ[ℂ] T M :=
  fold L 1 (put M ∘ₗ f)

theorem act_one (f : U →ₗ[ℂ] V) :
    act L M f 1 = 1 := fold_one ..

theorem act_put (f : U →ₗ[ℂ] V) (u x) :
    act L M f (put L u x) = put M (f u) (act L M f x) := fold_put L _ _ u x

theorem ε₀_act (f : U →ₗ[ℂ] V) (x) :
    ε₀ M (act L M f x) = ε₀ L x := by
  induction x using induction L <;> simp [*, act_one, act_put, ε₀_one, ε₀_put]

theorem act_id (x) : act L L .id x = x := by
  induction x using induction L <;> simp [*, act_one, act_put]

theorem act_comp (g : V →ₗ[ℂ] W) (f : U →ₗ[ℂ] V) (x) :
    act L N (g ∘ₗ f) x = act M N g (act L M f x) := by
  induction x using induction L <;> simp [*, act_one, act_put]

theorem poly_act {X : Type} {O : RepresentationTheory.Algebraic.CoordinateRing X}
    (f : X → U →ₗ[ℂ] V) (h : ∀ u, RepresentationTheory.Algebraic.IsPolynomial O (fun x => f x u))
    (s : T L) : RepresentationTheory.Algebraic.IsPolynomial O (fun x => act L M (f x) s) := by
  induction s using induction L with
  | one =>
    simp only [act_one]
    exact .const _
  | put u _ ih =>
    simp only [act_put]
    exact (h u).bilinear ih _
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | smul _ _ ih =>
    simp only [map_smul]
    exact (RepresentationTheory.Algebraic.IsPolynomial.const _).smul ih

private def action : RepresentationTheory.Algebraic.RationalRep torusCoords (T L) where
  act z := act L L (scale L z)
  one x := by rw [show scale L 1 = LinearMap.id from LinearMap.ext (scale L).one, act_id]
  mul z w x := by
    rw [← act_comp]
    exact congrArg (act L L · x) (LinearMap.ext ((scale L).mul z w))
  poly := poly_act L L (scale L) (scale L).poly

def lev : Grading ℂ (T L) := install (action L)

theorem scale_act (z : GradingTorus) :
    scale (lev L) z = act L L (scale L z) := by rw [lev, scale_install]; rfl

theorem degree_put : Graded₂ L (lev L) (lev L) (put L) := by
  refine graded₂_iff.mpr fun z u x => ?_
  rw [scale_act, act_put]

theorem degree_one : (1 : T L) ∈ (lev L).component 0 := by
  refine mem_degree.mpr fun z => ?_
  rw [scale_act, act_one, character_zero, one_smul]

theorem degree_ε₀ : OAI.RepresentationTheory.Graded.PreservesDegree (lev L) base.L (ε₀ L) := by
  refine graded_iff.mpr fun z x => ?_
  rw [scale_act, scale_plain, ε₀_act]

theorem even_act {f : U →ₗ[ℂ] V} (h : PreservesParity L M f) :
    PreservesParity (lev L) (lev M) (act L M f) := by
  intro x
  rw [flipSign, flipSign, scale_act, scale_act, ←act_comp, ←act_comp]
  exact congrArg (act L M · x) (LinearMap.ext h)

def wt : List (Letter L) → Degree
  | [] => 0
  | a::p => a.wt + wt p

theorem degree_coordinateClass (p) : coordinateClass L p ∈ (lev L).component (wt L p) := by
  induction p with
  | nil => exact degree_one _
  | cons a p ih => rw [←put_coordinateClass]; exact degree_put L (degree_basisVector L a) ih

def contract (χ : U →ₗ[ℂ] ℂ) : T L →ₗ[ℂ] T L :=
  branch L 0 ((LinearMap.lsmul ℂ (T L)).comp χ)

theorem contract_one (χ) : contract L χ 1 = 0 := branch_one ..

theorem contract_put (χ) (u x) : contract L χ (put L u x) = χ u • x := branch_put ..

theorem contract_act (f : U →ₗ[ℂ] V) (χ) (x) :
    contract M χ (act L M f x) = act L M f (contract L (χ ∘ₗ f) x) := by
  induction x using induction L <;> simp [*, contract_one, contract_put, act_one, act_put]

def coordinate (a : Letter L) : U →ₗ[ℂ] ℂ :=
  span L fun b => if b = a then 1 else 0

theorem coordinate_basisVector (a b) :
    coordinate L a (basisVector L b) = if b = a then 1 else 0 := span_basisVector ..

theorem coordinate_scale (a) (z : GradingTorus) (u) :
    coordinate L a (scale L z u) = character z a.wt • coordinate L a u := by
  induction u using letter_induction L with
  | zero => simp
  | add => simp [*, mul_add]
  | smul => simp [*, mul_left_comm]
  | tell b =>
    rw [scale_on (degree_basisVector L b), map_smul, coordinate_basisVector]
    split
    · subst b; rfl
    simp

def homogeneousDual (χ : U →ₗ[ℂ] ℂ) (i : Degree) : Prop :=
  ∀ j u, χ (scale L (signElement j) u) = koszulSign j i • χ u

theorem homogeneousDual_coordinate (a) : homogeneousDual L (coordinate L a) a.wt := by
  intro j u; rw [coordinate_scale, character_signElement]

theorem contract_scale (a : Letter L) (z) (x) :
    contract L (coordinate L a) (scale (lev L) z x) =
      character z a.wt • scale (lev L) z (contract L (coordinate L a) x) := by
  rw [scale_act]
  induction x using induction L with
  | one => simp [act_one, contract_one]
  | add => simp [*, smul_add]
  | smul _ _ h => rw [map_smul, map_smul, map_smul, map_smul, h, smul_comm]
  | put =>
    rw [act_put, contract_put, contract_put, coordinate_scale, map_smul, smul_assoc]

theorem contract_shift (a) : Shift (lev L) (lev L) (-a.wt) (contract L (coordinate L a)) := by
  refine shift_iff.mpr fun z x => ?_
  rw [contract_scale, smul_smul, ← character_add, neg_add_cancel, character_zero, one_smul]

theorem coeff_cons (a : Letter L) (p x) :
    coeff L (a::p) x = coeff L p (contract L (coordinate L a) x) := by
  induction x using coordinateClass_induction L with
  | add => simp [*]
  | smul => simp [*]
  | ofCoordinateClass q =>
    rw [coeff_coordinateClass]
    cases q with
    | nil =>
      change (if [] = a::p then _ else 0) = coeff L p (contract L (coordinate L a) 1)
      simp [contract_one]
    | cons b q =>
      rw [← put_coordinateClass, contract_put, map_smul, coordinate_basisVector,
          coeff_coordinateClass]
      by_cases h : b = a <;> simp [h]

private def row (a : Letter L) (p : List (Letter L))
    (f : List (Letter L) → T L) : List (Letter L) → T L
  | [] => coordinateClass L (a::p)
  | b::q =>
    put L (basisVector L a) (f (b::q)) +
    koszulSign b.wt (wt L (a::p)) • put L (basisVector L b) (row a p f q)

private def merge : List (Letter L) → List (Letter L) → T L
  | [] => coordinateClass L
  | a::p => row L a p (merge p)

def shuffleMul : T L →ₗ[ℂ] T L →ₗ[ℂ] T L :=
  lift L fun p => lift L (merge L p)

private theorem shuffleMul_coordinateClass (p q : List (Letter L)) :
    shuffleMul L (coordinateClass L p) (coordinateClass L q) = merge L p q := by
  rw [shuffleMul, lift_coordinateClass, lift_coordinateClass]

theorem one_shuffleMul (x : T L) : shuffleMul L 1 x = x := by
  induction x using coordinateClass_induction L with
  | add => simp [*]
  | smul => simp [*]
  | ofCoordinateClass =>
    change shuffleMul L (coordinateClass L []) _ = _
    rw [shuffleMul_coordinateClass, merge]

theorem shuffleMul_one (x : T L) : shuffleMul L x 1 = x := by
  induction x using coordinateClass_induction L with
  | add => simp [*]
  | smul => simp [*]
  | ofCoordinateClass p =>
    change shuffleMul L (coordinateClass L p) (coordinateClass L []) = _
    rw [shuffleMul_coordinateClass]
    cases p with
    | nil => rw [merge]
    | cons => rw [merge, row]

theorem shuffleMul_cons (a p b q) :
    shuffleMul L (coordinateClass L (a::p)) (coordinateClass L (b::q)) =
      put L (basisVector L a) (shuffleMul L (coordinateClass L p) (coordinateClass L (b::q))) +
      koszulSign b.wt (wt L (a::p)) • put L (basisVector L b)
        (shuffleMul L (coordinateClass L (a::p)) (coordinateClass L q)) := by
  rw [shuffleMul_coordinateClass, shuffleMul_coordinateClass, shuffleMul_coordinateClass, merge,
      row]

private theorem coordinateClass_nil : coordinateClass L [] = 1 := rfl

theorem ε₀_shuffleMul (x y : T L) : ε₀ L (shuffleMul L x y) = ε₀ L x * ε₀ L y := by
  induction x using coordinateClass_induction L with
  | add => simp [*, add_mul]
  | smul => simp [*, mul_assoc]
  | ofCoordinateClass p =>
    induction y using coordinateClass_induction L with
    | add => simp [*, mul_add]
    | smul => simp [*, mul_left_comm]
    | ofCoordinateClass q =>
      cases p with
      | nil => rw [coordinateClass_nil, one_shuffleMul, ε₀_one, one_mul]
      | cons =>
        cases q with
        | nil => rw [coordinateClass_nil, shuffleMul_one, ε₀_one, mul_one]
        | cons => simp [shuffleMul_cons, ε₀_put, ε₀_coordinateClass]

/-- Core recursion of the shuffle product. -/
theorem contract_shuffleMul {χ i} (h : homogeneousDual L χ i) (x y : T L) :
    contract L χ (shuffleMul L x y) =
      shuffleMul L (contract L χ x) y + shuffleMul L (scale (lev L) (signElement i) x)
        (contract L χ y) := by
  have c (a p) :
      contract L χ (coordinateClass L (a::p)) = χ (basisVector L a) • coordinateClass L p := by
    rw [← put_coordinateClass, contract_put]
  induction x using coordinateClass_induction L with
  | add =>
    simp only [map_add, LinearMap.add_apply, *]
    abel
  | smul => simp [*, smul_add]
  | ofCoordinateClass p =>
    induction y using coordinateClass_induction L with
    | add =>
      simp only [map_add, *]
      abel
    | smul => simp [*, smul_add]
    | ofCoordinateClass q =>
      cases p with
      | nil =>
        rw [coordinateClass_nil, one_shuffleMul, contract_one, map_zero, LinearMap.zero_apply,
            scale_act,
          act_one, one_shuffleMul, zero_add]
      | cons a p =>
        cases q with
        | nil => rw [coordinateClass_nil, shuffleMul_one, shuffleMul_one, contract_one, map_zero, add_zero]
        | cons b q =>
          have e := h (wt L (a::p)) (basisVector L b)
          rw [scale_signElement (degree_basisVector L b), map_smul] at e
          rw [shuffleMul_cons, map_add, map_smul, contract_put, contract_put, c, c,
            scale_signElement (degree_coordinateClass L (a::p)), map_smul (shuffleMul L), LinearMap.smul_apply,
            map_smul (shuffleMul L), LinearMap.smul_apply, map_smul,
            koszulSign_comm b.wt, koszulSign_comm i, ← smul_assoc, e, smul_assoc]

theorem act_shuffleMul {f : U →ₗ[ℂ] V} (h : PreservesParity L M f) (x y : T L) :
    act L M f (shuffleMul L x y) = shuffleMul M (act L M f x) (act L M f y) := by
  apply coeff_ext
  intro p
  induction p generalizing x y with
  | nil =>
    change ε₀ M _ = ε₀ M _
    rw [ε₀_shuffleMul, ε₀_act, ε₀_act, ε₀_act, ε₀_shuffleMul]
  | cons a p ih =>
    have h' : homogeneousDual L (coordinate M a ∘ₗ f) a.wt := by
      intro j u
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h.commutes_parity,
          homogeneousDual_coordinate M a]
    rw [coeff_cons, coeff_cons, contract_act, contract_shuffleMul L h',
      contract_shuffleMul M (homogeneousDual_coordinate M a), contract_act, contract_act, map_add, map_add,
      map_add, ih, ih, (even_act L M h).commutes_parity]

theorem scale_shuffleMul (z) (x y : T L) :
    scale (lev L) z (shuffleMul L x y) =
      shuffleMul L (scale (lev L) z x) (scale (lev L) z y) := by
  rw [scale_act]
  exact act_shuffleMul L L (.of_graded (scale_graded _ _)) x y

theorem shuffleMul_assoc (x y z : T L) :
    shuffleMul L (shuffleMul L x y) z = shuffleMul L x (shuffleMul L y z) := by
  apply coeff_ext
  intro p
  induction p generalizing x y z with
  | nil =>
    change ε₀ L _ = ε₀ L _
    simp only [ε₀_shuffleMul, mul_assoc]
  | cons a p ih =>
    rw [coeff_cons L a, coeff_cons L a]
    simp only [contract_shuffleMul L (homogeneousDual_coordinate L a), map_add, LinearMap.add_apply,
      scale_shuffleMul, ih, add_assoc]

theorem shuffleMul_comm {x : T L} {i} (hx : x ∈ (lev L).component i) (y : T L) :
    shuffleMul L x y = shuffleMul L (scale (lev L) (signElement i) y) x := by
  apply coeff_ext
  intro p
  induction p generalizing i x y with
  | nil =>
    change ε₀ L _ = ε₀ L _
    rw [ε₀_shuffleMul, ε₀_shuffleMul, scale_act, ε₀_act, mul_comm]
  | cons a p ih =>
    have e : signElement (i + -a.wt) = signElement a.wt * signElement i := by
      apply mul_left_cancel (a := signElement a.wt)
      rw [←mul_assoc, signElement_sq, one_mul, ← signElement_add]
      congr 1
      abel
    rw [coeff_cons L a, coeff_cons L a,
      contract_shuffleMul L (homogeneousDual_coordinate L a), contract_shuffleMul L (homogeneousDual_coordinate L a),
      map_add, map_add, add_comm,
      ih (contract_shift L a hx), ih (scale_graded _ _ hx),
      e, RepresentationTheory.Algebraic.RationalRep.mul, contract_scale, scale_signElement hx, map_smul, character_signElement, koszulSign_comm i,
      map_smul (shuffleMul L), LinearMap.smul_apply]

/-- On two words with heads u,v, merge starting with u, or starting with v and crossing v past
the first input. -/
theorem shuffleMul_put_put {v : U} {i} (hv : v ∈ L.component i) (u : U) (x y : T L) :
    shuffleMul L (put L u x) (put L v y) =
      put L u (shuffleMul L x (put L v y)) +
      put L v (shuffleMul L (scale (lev L) (signElement i) (put L u x)) y) := by
  apply coeff_ext
  intro p
  cases p with
  | nil =>
    change ε₀ L _ = ε₀ L _
    simp [ε₀_shuffleMul, ε₀_put]
  | cons a p =>
    have miss (hn : i ≠ a.wt) : coordinate L a v = 0 := by
      by_contra h
      apply hn
      refine character_ext fun z => mul_right_cancel₀ h ?_
      exact (show character z i * coordinate L a v = coordinate L a (scale L z v) by
        rw [scale_on hv, map_smul, smul_eq_mul]).trans (coordinate_scale L a z v)
    rw [coeff_cons L a, coeff_cons L a, contract_shuffleMul L (homogeneousDual_coordinate L a),
      contract_put, contract_put, map_smul (shuffleMul L), LinearMap.smul_apply, map_smul,
      map_add (contract _ _), contract_put, contract_put]
    by_cases e : i = a.wt
    · subst i; rfl
    rw [miss e, zero_smul, zero_smul]

instance : Ring (T L) where
  toAddCommGroup := inferInstance
  mul := fun x y => shuffleMul L x y
  one_mul := one_shuffleMul L
  mul_one := shuffleMul_one L
  mul_assoc := shuffleMul_assoc L
  left_distrib x y z := map_add (shuffleMul L x) y z
  right_distrib x y z := map_add ((shuffleMul L).flip z) x y
  mul_zero x := map_zero (shuffleMul L x)
  zero_mul x := map_zero ((shuffleMul L).flip x)

instance : Algebra ℂ (T L) :=
  Algebra.ofModule
    (fun r x y => map_smul ((shuffleMul L).flip y) r x)
    (fun r x y => map_smul (shuffleMul L x) r y)

def gra : AlgebraGrading (T L) where
  toGrading := lev L
  unit := degree_one L
  mul := graded₂_iff.mpr (scale_shuffleMul L)

theorem super : (gra L).Supercommutative :=
  show (gra L).GradedCommute (gra L) (.id ..) (.id ..) from
  AlgebraGrading.cross_iff.mpr fun _ _ hx y => shuffleMul_comm L hx y

end Shuffle.Raw

open Shuffle.Raw in
/-- The graded shuffle algebra on L. -/
def shuffle : SuperAlgebra where
  carrier := T L
  gra := gra L
  super := super L

end

end OAI.CategoryTheory.GroupoidCoefficients
