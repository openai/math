module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffBasic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Compactness.Compact

/-!
# Effective analysis: toolbox

See `EffDefs` for definitions. Here:

* Logic rules, including taking promises into account (`Eff.imp_guard`).
* Universal and existential quantifiers (`KC`, `Overt`); closure properties.
* `Eff.consensus`: if we can compute the *same* answer from any candidate
  in a nonempty `KC` space, we can compute the answer – without needing to
  compute a candidate. Answer space has to be `Admissible`; includes functions
  with admissible codomain.
* Discrete and finite spaces. Use `[EffDiscrete I]` when indexing by an
  abstract finite type. It means `EffAny` (all elements effective as constants)
  and equality computable. `EffT2` just means inequality semidecidable.
* Some arithmetic and algebra rules.
* Recursion rules (`Eff.by_rec` for general recursion already in `EffBasic`).
* `KC` for Cantor space.
* Matrices.

## `effective` tactic

Use on a goal `Eff t`. Example:

```
example [EffT2 Y] (f : X → ℕ → Y) (y : Y) (hf : Eff f) (hy : Eff y) :
    Eff (fun x => ¬ ∀ n, f x n = y) := by effective
```

The proof search is structural. Think of building a combinatory term.
For functions it is important to express that the entire function
(possibly curried) is effective as *one* element.

* Handles lambdas (functions to represented types), application, beta,
  in-expression lets (local-context lets are treated as constants).
  Match expressions not supported; consider using `if`.
* Uses local hypotheses of form `Eff t`; also tries to instantiate
  their lambdas (e.g. knowing `Eff (fun x y => ¬ P x y)`, can try
  `Eff (fun z => ¬ P z z)`).
* Uses `[effective]` lemmas (logical constructs, arithmetic, etc.).
  Can handle negation via de Morgan.
* Can leave side conditions (e.g. nonzero for division).
* Variant `effective_guard` additionally propagates promises in more
  situations. E.g. in a goal `Eff (fun x => P x ∧ Q x)` it will try
  `Eff (fun x : {x // P x} => Q x.val)` instead of `Eff Q`.

Syntactic; use similar forms (e.g. `≠` vs `¬ ... = ...`) in hypotheses and goal.
`effective` doesn't itself unfold definitions. Not all syntax is supported;
e.g. to prove a universal quantifier effective try to make any bound or
compact domain syntactically clear (consider quantifying over a subtype).

### Rule forms for `[effective]`

* For a new function, typically register `Eff foo` (the whole function,
  a syntactic atom, possibly with earlier args applied). This is an element
  rule. `Eff ((· + ·) : Y → Y → Y)` also counts as this case (simple η).
* Can also register a contextual map rule. Example pattern for a partial
  operation: `Eff f → ... → Eff (fun x : X => foo (f x))` for general
  represented `X`. Use one outer lambda, no lambda at head of body.
  Such rules are indexed by the syntactic head and arity of the lambda
  body's application. Also tried to prove `Eff (foo z)`, by lifting
  to a constant function on Unit.
* Rules need to work by pattern unification (at instances transparency).
  Typeclass premises supported. Can leave propositional side conditions
  (independent of each other). There is no backtracking after applying a
  rule. Keep rules syntactically unambiguous and reducing; where appropriate,
  use local/scoped. Priority among rules of the same form can be set by
  e.g. `[effective high]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

public section

open scoped EffTactic

variable {X Y Z : Type} [Rep X] [Rep Y] [Rep Z]

attribute [effective] Eff.fst Eff.snd Eff.pair Eff.subtype_val
attribute [effective] Eff.all Eff.dite Eff.ite
attribute [effective] Eff.raw_mk Eff.raw_bits Eff.info_app Eff.recur_val Eff.call

/-! ### Basic tactic rules -/

@[effective] lemma Eff.eff_id : Eff (@_root_.id X) := Eff.id

@[effective] lemma Eff.eff_comp : Eff (@Function.comp X Y Z) := by
  unfold Function.comp
  effective

attribute [effective] EffDiscrete.eq EffT2.ne Eff.imp
attribute [effective guard] Eff.and_then Eff.or_else

namespace Eff

@[effective] lemma subtype_mk {P : Y → Prop} {f : X → Y} {h : ∀ x, P (f x)}
    (hf : Eff f) : Eff fun x => (⟨f x, h x⟩ : Subtype P) :=
  Eff.subtype hf

@[effective] lemma and_eff : Eff And :=
  Eff.curry (Eff.fst.and Eff.snd)

@[effective] lemma or_eff : Eff Or :=
  Eff.curry (Eff.fst.or Eff.snd)

@[effective] lemma exists_eff [Overt X] : Eff (@Exists X) := Overt.ex

variable {P Q : X → Prop} {S : ∀ x, P x → Prop}

-- `Eff.imp` takes priority over this in regular mode.

@[effective low, effective guard]
lemma forall_guard (h : Eff fun x => ¬ P x)
    (k : Eff fun x : Subtype P => S _ x.property) :
    Eff fun x => ∀ hp, S x hp :=
  Eff.imp_guard h k

@[effective] lemma exists_guard (h : Eff P)
    (k : Eff fun x : Subtype P => S _ x.property) :
    Eff fun x => ∃ hp, S x hp :=
  Eff.and_guard h k

@[effective guard] lemma ite_guard [DecidablePred P] {f g : X → Y}
    (h : Eff P) (k : Eff fun x => ¬ P x)
    (l : Eff fun x : Subtype P => f x.val)
    (r : Eff fun x : {x // ¬ P x} => g x.val) :
    Eff fun x => if P x then f x else g x :=
  Eff.dite h k l r

@[effective] lemma neg_and (h : Eff fun x => P x → ¬ Q x) :
    Eff fun x => ¬ (P x ∧ Q x) := h.iff fun _ => not_and.symm

@[effective] lemma neg_or (h : Eff fun x => ¬ P x ∧ ¬ Q x) :
    Eff fun x => ¬ (P x ∨ Q x) := h.iff fun _ => not_or.symm

@[effective] lemma neg_imp (h : Eff fun x => P x ∧ ¬ Q x) :
    Eff fun x => ¬ (P x → Q x) := h.iff fun _ => Classical.not_imp.symm

@[effective] lemma neg_neg (h : Eff P) : Eff fun x => ¬ ¬ P x :=
  h.iff fun _ => not_not.symm

@[effective low]
lemma neg_all {I : X → Sort*} {R : ∀ x, I x → Prop} (h : Eff fun x => ∃ i, ¬ R x i) :
    Eff fun x => ¬ ∀ i, R x i := h.iff fun _ => not_forall.symm

@[effective]
lemma neg_exists {I : X → Sort*} {R : ∀ x, I x → Prop} (h : Eff fun x => ∀ i, ¬ R x i) :
    Eff fun x => ¬ ∃ i, R x i := h.iff fun _ => not_exists.symm

@[effective] lemma iff_eff (h : Eff fun x => (P x → Q x) ∧ (Q x → P x)) :
    Eff fun x => P x ↔ Q x := h.iff fun _ => iff_iff_implies_and_implies.symm

@[effective] lemma neg_iff (h : Eff fun x => P x ↔ ¬ Q x) :
    Eff fun x => ¬ (P x ↔ Q x) := h.iff fun _ => by tauto

variable {T : Type*} {f g : X → T}

@[effective] lemma neg_eq (h : Eff fun x => f x ≠ g x) :
    Eff fun x => ¬ f x = g x := h

@[effective] lemma neg_ne (h : Eff fun x => f x = g x) :
    Eff fun x => ¬ f x ≠ g x := h.iff fun _ => not_not.symm

@[effective] lemma gt_eff [LT T] (h : Eff fun x => f x < g x) :
    Eff fun x => g x > f x := h

@[effective] lemma ge_eff [LE T] (h : Eff fun x => f x ≤ g x) :
    Eff fun x => g x ≥ f x := h

@[effective] lemma neg_lt [LinearOrder T] (h : Eff fun x => g x ≤ f x) :
    Eff fun x => ¬ f x < g x := h.iff fun _ => not_lt.symm

@[effective] lemma neg_le [LinearOrder T] (h : Eff fun x => g x < f x) :
    Eff fun x => ¬ f x ≤ g x := h.iff fun _ => not_le.symm

@[effective] lemma neg_gt [LT T] (h : Eff fun x => ¬ f x < g x) :
    Eff fun x => ¬ g x > f x := h

@[effective] lemma neg_ge [LE T] (h : Eff fun x => ¬ f x ≤ g x) :
    Eff fun x => ¬ g x ≥ f x := h

end Eff

/-! ### Compact and overt spaces -/

instance [KC X] [KC Y] : KC (X × Y) where
  all := by
    refine (show Eff fun P : X × Y → Prop => ∀ x y, P (x, y) from by effective).iff ?_
    simp

instance [Overt X] [Overt Y] : Overt (X × Y) where
  ex := by
    refine (show Eff fun P : X × Y → Prop => ∃ x y, P (x, y) from by effective).iff ?_
    simp

lemma KC.surj [KC X] (f : X → Y) (hf : Eff f) (s : Function.Surjective f) : KC Y where
  all := (show Eff fun P => ∀ x, P (f x) from by effective).iff fun _ => s.forall.symm

lemma Overt.surj [Overt X] (f : X → Y) (hf : Eff f) (s : Function.Surjective f) : Overt Y where
  ex := (show Eff fun P => ∃ x, P (f x) from by effective).iff fun _ => s.exists.symm

lemma KC.range [KC X] {f : X → Y} (hf : Eff f) : KC (Set.range f) :=
  KC.surj (fun x => ⟨f x, ⟨_, rfl⟩⟩) (Eff.subtype hf)
    (fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩)

lemma KC.subtype [KC X] {P : X → Prop} (h : Eff fun x => ¬ P x) : KC (Subtype P) where
  all :=
    (show Eff fun Q : Subtype P → Prop => ∀ x hp, Q ⟨x, hp⟩ from by effective).iff
      fun _ => Subtype.forall.symm

lemma Overt.range [Overt X] {f : X → Y} (hf : Eff f) : Overt (Set.range f) :=
  Overt.surj (fun x => ⟨f x, ⟨_, rfl⟩⟩) (Eff.subtype hf)
    (fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩)

lemma Overt.subtype [Overt X] {P : X → Prop} (h : Eff P) : Overt (Subtype P) where
  ex :=
    (show Eff fun Q : Subtype P → Prop => ∃ x hp, Q ⟨x, hp⟩ from by effective).iff
      fun _ => Subtype.exists.symm

lemma KC.named [KC X] (x : X) : Named x := by
  obtain ⟨_, h⟩ := (show Eff fun _ : X => True from by effective).named
  obtain ⟨_, H⟩ := (KC.all (X := X)).named
  have a := (H _ _ h).mpr (fun _ => trivial)
  have b := (H _ Named (fun p y hy =>
    Iff.intro (fun _ => ⟨_, hy⟩) (fun _ => (h p y hy).mpr trivial))).mp a
  exact b x

lemma Overt.named [Overt X] (x : X) : Named x := by
  obtain ⟨_, h⟩ := (show Eff fun _ : X => False from by effective).named
  obtain ⟨_, H⟩ := (Overt.ex (X := X)).named
  by_contra hx
  have a := (H _ (fun x => ¬ Named x) (fun p y hy =>
    Iff.intro (fun hy' => ((h p y hy).mp hy').elim) (fun hn => (hn ⟨_, hy⟩).elim))).mpr ⟨x, hx⟩
  exact ((H _ _ h).mp a).choose_spec

/-- If information about `x` is exactly information about `f x`, and
`f` is surjective, compactness pulls back along `f`. -/
lemma KC.via [KC Y] {A : Type} (f : A → Y) (s : Function.Surjective f) :
    @KC A (Rep.via f) := by
  let := Rep.via f
  obtain ⟨r, hr, H⟩ := (KC.all (X := Y)).out
  refine ⟨⟨r, hr, fun p P hp => ?_⟩⟩
  let Q y := ∀ a, f a = y → P a
  have h : names p Q := by
    intro q y hy
    refine Iff.intro (fun h a ha => (hp q a ?_).mp h) ?_
    · subst y; exact hy
    · obtain ⟨a, rfl⟩ := s y
      exact fun h => (hp q a hy).mpr (h _ rfl)
  exact (H p Q h).trans ⟨fun h a => h _ a rfl, fun h _ a _ => h a⟩

/-! ### Consensus -/

/-- We can compute a point if we can run semi-decisions on it. -/
class Admissible (Y : Type) [Rep Y] : Prop where
  from_cont : ∀ {X : Type} [Rep X] {f : X → Y},
    Eff (fun x (P : Y → Prop) => P (f x)) → Eff f

lemma Eff.eval {f : X → Y} (h : Eff fun x (P : Y → Prop) => P (f x)) {P : X → Y → Prop}
    (hp : Eff P) : Eff fun x => P x (f x) :=
  h.apps hp

lemma Eff.with_cont {f : X → Y} (h : Eff fun x (P : Y → Prop) => P (f x))
    {R : X → Y → Z} (hr : Eff R) [Admissible Z] :
    Eff fun x => R x (f x) := by
  apply Admissible.from_cont
  apply Eff.curry
  exact (h.comp Eff.fst).apps
    (show Eff fun t : X × (Z → Prop) => fun y => t.2 (R t.1 y) from by effective)

instance : Admissible Prop := ⟨fun h => h.apps Eff.id.const⟩

instance [Admissible Y] [Admissible Z] : Admissible (Y × Z) :=
  ⟨fun h => (h.with_cont Eff.fst.const).prod (h.with_cont Eff.snd.const)⟩

instance [Admissible Y] {P : Y → Prop} : Admissible (Subtype P) :=
  ⟨fun h => Eff.subtype (h.with_cont Eff.subtype_val.const)⟩

instance [Admissible Z] : Admissible (Y → Z) where
  from_cont := by
    intro X _ f h
    apply Eff.curry
    exact (h.comp Eff.fst).with_cont
      (show Eff fun t : X × Y => fun g : Y → Z => g t.2 from by effective)

lemma Admissible.via [Admissible Y] {A : Type} (f : A → Y) : @Admissible A (Rep.via f) := by
  let := Rep.via f
  exact ⟨fun h => Eff.of_via f (h.with_cont (Eff.via f).const)⟩

lemma Eff.nat {f : X → ℕ} (h : Eff fun x n => n = f x) : Eff f :=
  Eff.by_names _ h fun _ _ => Iff.rfl

instance : Admissible ℕ where
  from_cont h :=
    Eff.nat (Eff.curry ((h.comp Eff.fst).apps (EffDiscrete.eq.comp Eff.snd)))

lemma Eff.consensus_map [KC Z] [Nonempty Z] [Admissible Y] {f : X → Y}
    (h : Eff fun t : X × Z => f t.1) : Eff f := by
  apply Admissible.from_cont
  have w : Eff fun x (p : Y → Prop) => ∀ _ : Z, p (f x) := by
    -- Make sure to use the extra input z.
    apply Eff.curry
    apply Eff.all
    apply Eff.curry
    exact (Eff.snd.comp Eff.fst).apps (h.comp ((Eff.fst.comp Eff.fst).prod Eff.snd))
  simpa using w

lemma Eff.consensus [KC X] [Nonempty X] [Admissible Y] {y : Y}
    (h : Eff fun _ : X => y) : Eff y :=
  (Eff.consensus_map (f := fun _ : Unit => y) (h.comp Eff.snd)).app (Eff.any ())

lemma StdRep.admissible [Primcodable Y] [StdRep Y] : Admissible Y where
  from_cont := by
    intro X _ f h
    obtain ⟨u, hu, U⟩ := StdRep.uniform (A := Y)
    have eu := eff_RE.mpr hu
    apply Eff.by_names (fun x => u (f x)) _ (fun x => U _)
    apply Eff.curry
    exact (h.comp Eff.fst).apps
      (Eff.curry (f := fun (t : X × ℕ) y => u y t.2) (eu.comp (Eff.snd.prod (Eff.snd.comp Eff.fst))))

instance : Admissible ℤ := StdRep.admissible
instance : Admissible Unit := StdRep.admissible
instance : Admissible Bool := StdRep.admissible
instance {n : ℕ} : Admissible (Fin n) := StdRep.admissible
instance {n : ℕ} : Admissible (List (Fin n)) := StdRep.admissible

/-! ### Discrete and finite spaces -/

instance [EffAny X] [EffAny Y] : EffAny (X × Y) :=
  ⟨fun z => (Eff.any z.1).mk_prod (Eff.any z.2)⟩

instance [EffT2 X] [EffT2 Y] : EffT2 (X × Y) where
  ne := by
    apply Eff.curry
    refine (show Eff fun t : (X × Y) × (X × Y) =>
      t.1.1 ≠ t.2.1 ∨ t.1.2 ≠ t.2.2 from by effective).iff ?_
    intro t
    simp only [Ne, Prod.ext_iff]
    exact not_and_or.symm

instance [EffDiscrete X] [EffDiscrete Y] : EffDiscrete (X × Y) where
  eq := by
    apply Eff.curry
    refine (show Eff fun t : (X × Y) × (X × Y) =>
      t.1.1 = t.2.1 ∧ t.1.2 = t.2.2 from by effective).iff fun _ => Prod.ext_iff.symm

variable {S : X → Prop}

lemma Eff.subtype_point {x : Subtype S} (h : Eff x.val) : Eff x := ⟨h.out⟩

instance [EffAny X] : EffAny (Subtype S) := ⟨fun _ => Eff.subtype_point (Eff.any _)⟩

instance [EffT2 X] : EffT2 (Subtype S) where
  ne := by
    apply Eff.curry
    refine (show Eff fun t : Subtype S × Subtype S => t.1.val ≠ t.2.val
      from by effective).iff fun _ => Subtype.val_injective.ne_iff

instance [EffDiscrete X] : EffDiscrete (Subtype S) where
  eq := by
    apply Eff.curry
    refine (show Eff fun t : Subtype S × Subtype S => t.1.val = t.2.val
      from by effective).iff fun _ => Subtype.val_injective.eq_iff

instance [Overt X] [EffT2 Y] : EffT2 (X → Y) where
  ne := by
    apply Eff.curry
    refine (show Eff fun t : (X → Y) × (X → Y) => ∃ x, t.1 x ≠ t.2 x
      from by effective).iff fun _ => ?_
    simp only [Ne, funext_iff, not_forall]

lemma Eff.empty [IsEmpty X] (f : X → Y) : Eff f :=
  Eff.of_open EOpen.id fun _ x => isEmptyElim x

lemma KC.empty [IsEmpty X] : KC X :=
  ⟨(Eff.const (Eff.any True)).iff fun _ => iff_of_true trivial fun x => isEmptyElim x⟩

lemma Overt.empty [IsEmpty X] : Overt X :=
  ⟨(Eff.const (Eff.any False)).iff fun _ => ⟨False.elim, fun ⟨x,_⟩ => isEmptyElim x⟩⟩

omit [Rep Y] in
lemma Eff.forall_finset (s : Finset Y) {P : X → Y → Prop}
    (h : ∀ y ∈ s, Eff fun x => P x y) :
    Eff fun x => ∀ y ∈ s, P x y := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    effective
  | insert i s _ ih =>
    simp only [Finset.forall_mem_insert] at *
    exact h.1.and (ih h.2)

omit [Rep Y] in
lemma Eff.exists_finset (s : Finset Y) {P : X → Y → Prop}
    (h : ∀ y ∈ s, Eff fun x => P x y) :
    Eff fun x => ∃ y ∈ s, P x y := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false]
    effective
  | insert i s _ ih =>
    simp only [Finset.forall_mem_insert] at h
    exact (h.1.or (ih h.2)).iff fun _ => by simp

@[effective high]
lemma Eff.forall_mem_finset [EffAny Y] (s : Finset Y) {P : X → Y → Prop} (h : Eff P) :
    Eff fun x => ∀ y ∈ s, P x y :=
  Eff.forall_finset s fun y _ => h.apps (Eff.any y).const

@[effective high]
lemma Eff.exists_mem_finset [EffAny Y] (s : Finset Y) {P : X → Y → Prop} (h : Eff P) :
    Eff fun x => ∃ y ∈ s, P x y :=
  Eff.exists_finset s fun y _ => h.apps (Eff.any y).const

instance (priority := low) [Finite X] [EffAny X] : KC X where
  all := by
    let := Fintype.ofFinite X
    simpa using Eff.forall_mem_finset Finset.univ (Eff.id (X := X → Prop))

instance (priority := low) [Finite X] [EffAny X] : Overt X where
  ex := by
    let := Fintype.ofFinite X
    simpa using Eff.exists_mem_finset Finset.univ (Eff.id (X := X → Prop))

variable {I : Type} [Rep I]

lemma Eff.of_pointwise [Finite I] [EffDiscrete I] {f : X → I → Y}
    (h : ∀ i, Eff fun x => f x i) : Eff f := by
  classical
  let := Fintype.ofFinite I
  cases isEmpty_or_nonempty I with
  | inl _ => exact Eff.curry (Eff.empty _)
  | inr hn =>
    have aux (s : Finset I) : ∃ g : X → I → Y, Eff g ∧ ∀ x i, i ∈ s → g x i = f x i := by
      induction s using Finset.induction with
      | empty =>
        obtain ⟨i⟩ := hn
        exact ⟨fun x _ => f x i, Eff.curry ((h i).comp Eff.fst), by simp⟩
      | insert i s _ ih =>
        obtain ⟨g, hg, G⟩ := ih
        have hi := h i
        refine ⟨fun x j => if j = i then f x i else g x j, by effective, ?_⟩
        intro x j hj
        dsimp only
        split
        · subst j; rfl
        · exact G _ _ ((Finset.mem_insert.mp hj).resolve_left (by assumption))
    obtain ⟨g, hg, G⟩ := aux Finset.univ
    exact hg.congr fun x => funext fun i => G _ _ (Finset.mem_univ _)

lemma Eff.pointwise [Finite I] [EffDiscrete I] {f : I → Y} (h : ∀ i, Eff (f i)) : Eff f := by
  have h' : Eff fun _ : Unit => f := Eff.of_pointwise fun i => (h i).const
  exact h'.app (Eff.any ())

instance [Finite I] [EffDiscrete I] [EffAny Y] : EffAny (I → Y) :=
  ⟨fun _ => Eff.pointwise fun _ => Eff.any _⟩

instance [Finite I] [EffDiscrete I] [EffDiscrete Y] : EffDiscrete (I → Y) where
  eq := by
    apply Eff.curry
    refine (show Eff fun t : (I → Y) × (I → Y) => ∀ i, t.1 i = t.2 i
      from by effective).iff fun _ => funext_iff.symm

@[effective] lemma Eff.finCons {n : ℕ} : Eff (@Fin.cons n (fun _ => Y)) := by
  apply Eff.curry
  apply Eff.of_pointwise
  intro i
  cases i using Fin.cases with
  | zero => simpa using Eff.fst
  | succ i =>
    simp only [Fin.cons_succ]
    effective

private lemma kc_fin [KC Y] (n : ℕ) : KC (Fin n → Y) := by
  induction n with
  | zero =>
    refine KC.surj (X := Unit) (fun _ i => Fin.elim0 i) (Eff.curry (Eff.empty _)) ?_
    exact fun _ => ⟨(), Subsingleton.elim _ _⟩
  | succ n ih =>
    exact KC.surj _ Eff.finCons.uncurry fun f => ⟨(f 0, Fin.tail f), Fin.cons_self_tail f⟩

instance [Finite I] [EffDiscrete I] [KC Y] : KC (I → Y) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let := kc_fin (Y := Y) n
  refine KC.surj (fun (f : Fin n → Y) i => f (e i)) (by effective) ?_
  exact fun g => ⟨fun j => g (e.symm j), by simp⟩

private lemma overt_fin [Overt Y] (n : ℕ) : Overt (Fin n → Y) := by
  induction n with
  | zero =>
    refine Overt.surj (X := Unit) (fun _ i => Fin.elim0 i) (Eff.curry (Eff.empty _)) ?_
    exact fun _ => ⟨(), Subsingleton.elim _ _⟩
  | succ n ih =>
    exact Overt.surj _ Eff.finCons.uncurry fun f => ⟨(f 0, Fin.tail f), Fin.cons_self_tail f⟩

instance [Finite I] [EffDiscrete I] [Overt Y] : Overt (I → Y) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let := overt_fin (Y := Y) n
  refine Overt.surj (fun (f : Fin n → Y) i => f (e i)) (by effective) ?_
  exact fun g => ⟨fun j => g (e.symm j), by simp⟩

/-! ### Recursion and naturals -/

namespace Eff

@[effective]
lemma decide_eff {P : X → Prop} [DecidablePred P] (hp : Eff P) (hn : Eff fun x => ¬ P x) :
    Eff fun x => decide (P x) :=
  (Eff.ite hp hn (Eff.any true).const (Eff.any false).const).congr fun x => by
    by_cases h : P x <;> simp [h]

lemma primRel [Primcodable X] [Primcodable Y] [StdRep X] [StdRep Y] {R : X → Y → Prop}
    (h : PrimrecRel R) : Eff R :=
  Eff.curry (eff_RE.mpr (RE.prim h))

@[effective] lemma succ : Eff Nat.succ := prim Primrec.succ
@[effective] lemma pred : Eff Nat.pred := prim Primrec.pred
@[effective] lemma natPair : Eff Nat.pair := prim₂ Primrec₂.natPair
@[effective] lemma unpair : Eff Nat.unpair := prim Primrec.unpair
@[effective] lemma nat_add : Eff ((· + ·) : ℕ → ℕ → ℕ) := prim₂ Primrec.nat_add
@[effective] lemma nat_sub : Eff ((· - ·) : ℕ → ℕ → ℕ) := prim₂ Primrec.nat_sub
@[effective] lemma nat_mul : Eff ((· * ·) : ℕ → ℕ → ℕ) := prim₂ Primrec.nat_mul
@[effective] lemma nat_div : Eff ((· / ·) : ℕ → ℕ → ℕ) := prim₂ Primrec.nat_div
@[effective] lemma nat_mod : Eff ((· % ·) : ℕ → ℕ → ℕ) := prim₂ Primrec.nat_mod
@[effective] lemma nat_min : Eff (min : ℕ → ℕ → ℕ) := prim₂ Primrec.nat_min
@[effective] lemma nat_max : Eff (max : ℕ → ℕ → ℕ) := prim₂ Primrec.nat_max
@[effective] lemma nat_lt : Eff ((· < ·) : ℕ → ℕ → Prop) := primRel Primrec.nat_lt
@[effective] lemma nat_le : Eff ((· ≤ ·) : ℕ → ℕ → Prop) := primRel Primrec.nat_le

lemma by_nat {f : ℕ → X} (zero : Eff (f 0))
    (step : ℕ → X → X) (hs : Eff step) (h : ∀ n, step n (f n) = f (n + 1)) : Eff f := by
  apply Eff.by_rec Nat.lt_wfRel.wf
  have g : Eff fun t : Recur f (· < ·) =>
      if hz : t.val = 0 then f 0
      else step t.val.pred (t.call t.val.pred (Nat.pred_lt hz)) := by effective
  refine g.congr fun t => ?_
  dsimp only [Recur.call]
  cases t.val with
  | zero => simp
  | succ n => simp [h]

lemma by_rec_nat {f : ℕ → X → Y} (zero : Eff (f 0))
    (step : ℕ → X → Y → Y) (hs : Eff step) (h : ∀ n x, step n x (f n x) = f (n + 1) x) : Eff f :=
  by_nat zero (fun n g x => step n x (g x)) (by effective) (fun n => funext (h n))

@[effective] lemma natRec : Eff (@Nat.rec (fun _ => X)) := by
  let f := fun n (x : X) (s : ℕ → X → X) => @Nat.rec (fun _ => X) x s n
  have hf : Eff f :=
    by_nat (f := f) (show Eff fun (x : X) (_ : ℕ → X → X) => x from by effective)
      (fun n g x s => s n (g x s)) (by effective) (fun _ => rfl)
  show Eff fun x s n => f n x s
  effective

@[effective] lemma iterate : Eff (@Nat.iterate X) := by
  have h : Eff fun n (f : X → X) x => f^[n] x := by
    apply by_nat _ (fun _ g f x => f (g f x)) (by effective)
    · intro n
      funext f x
      exact (Function.iterate_succ_apply' ..).symm
    · exact (show Eff fun (_ : X → X) (x : X) => x from by effective)
  change Eff fun (f : X → X) n x => f^[n] x
  effective

variable {n : ℕ}

@[effective] lemma finVal : Eff (@Fin.val n) := prim Primrec.fin_val

@[effective] lemma finMk {f : X → ℕ} {h : ∀ x, f x < n} (hf : Eff f) :
    Eff fun x => (⟨f x, h x⟩ : Fin n) :=
  Eff.of_via Fin.val hf

@[effective] lemma cons : Eff (@List.cons (Fin n)) := prim₂ Primrec.list_cons
@[effective] lemma tail : Eff (@List.tail (Fin n)) := prim Primrec.list_tail
@[effective] lemma length : Eff (@List.length (Fin n)) := prim Primrec.list_length
@[effective] lemma reverse : Eff (@List.reverse (Fin n)) := prim Primrec.list_reverse

@[effective] lemma append :
    Eff ((· ++ ·) : List (Fin n) → List (Fin n) → List (Fin n)) :=
  prim₂ Primrec.list_append

@[effective] lemma head {f : X → List (Fin n)} {h : ∀ x, f x ≠ []} (hf : Eff f) :
    Eff fun x => (f x).head (h x) := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl _ =>
    have : IsEmpty X := ⟨fun x => isEmptyElim ((f x).head (h x))⟩
    exact Eff.empty _
  | inr hn =>
    obtain ⟨i⟩ := hn
    have g : Eff fun l : List (Fin n) => l.head?.getD i :=
      prim (Primrec.option_getD.comp Primrec.list_head? (Primrec.const i))
    exact (g.comp hf).congr fun x => by simp [List.head?_eq_some_head (h x)]

lemma by_list {f : List (Fin n) → X} (nil : Eff (f []))
    (step : Fin n → List (Fin n) → X → X) (hs : Eff step)
    (h : ∀ i l, step i l (f l) = f (i :: l)) : Eff f := by
  apply Eff.by_rec (measure List.length).wf
  have lt : ∀ l : List (Fin n), l ≠ [] → l.tail.length < l.length := by
    rintro (_|_) <;> simp
  have g : Eff fun t : Recur f (fun l l' => l.length < l'.length) =>
      if he : t.val = [] then f []
      else step (t.val.head he) t.val.tail (t.call _ (lt _ he)) := by effective
  refine g.congr fun t => ?_
  dsimp only [Recur.call]
  cases t.val <;> simp [h]

@[effective] lemma foldr : Eff (@List.foldr (Fin n) X) := by
  have h : Eff fun l : List (Fin n) => fun f (x : X) => l.foldr f x :=
    by_list (show Eff fun (_ : Fin n → X → X) (x : X) => x from by effective)
      (fun i _ g f x => f i (g f x)) (by effective) (fun _ _ => rfl)
  change Eff fun f (x : X) (l : List (Fin n)) => l.foldr f x
  effective

@[effective] lemma foldl : Eff (@List.foldl X (Fin n)) := by
  have h : Eff fun (f : X → Fin n → X) (x : X) (l : List (Fin n)) => l.reverse.foldr (fun i y => f y i) x := by
    effective
  simpa [List.foldr_reverse] using h

/-! ### Some algebraic rules -/

omit [Rep I] in
@[to_additive]
lemma finset_prod_pointwise [CommMonoid Y] (one : Eff (1 : Y)) (mul : Eff ((· * ·) : Y → Y → Y))
    (s : Finset I) {f : I → X → Y} (h : ∀ i ∈ s, Eff (f i)) : Eff fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact one.const
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    exact ((mul.comp h.1).apps (ih h.2)).congr fun x => (Finset.prod_insert (f := fun i => f i x) hi).symm

@[to_additive (attr := effective)]
lemma finset_prod [EffAny I] [CommMonoid Y] (one : Eff (1 : Y))
    (mul : Eff ((· * ·) : Y → Y → Y)) (s : Finset I) : Eff (@Finset.prod I Y _ s) :=
  finset_prod_pointwise one mul s (f := fun i (g : I → Y) => g i)
    fun i _ => Eff.id.apps (Eff.any i).const

@[to_additive (attr := effective)]
lemma finset_prod_range [CommMonoid Y] (one : Eff (1 : Y))
    (mul : Eff ((· * ·) : Y → Y → Y)) {f : X → ℕ} (h : Eff f) :
    Eff fun x => @Finset.prod ℕ Y _ (Finset.range (f x)) := by
  have p : Eff fun n => @Finset.prod ℕ Y _ (Finset.range n) :=
    by_rec_nat (finset_prod one mul _) (fun i g y => y * g i) (by effective)
      (fun n g => (Finset.prod_range_succ g n).symm)
  exact p.comp h

@[effective]
lemma pow_nat [Monoid Y] (one : Eff (1 : Y)) (mul : Eff ((· * ·) : Y → Y → Y)) :
    Eff ((· ^ ·) : Y → ℕ → Y) := by
  have h : Eff fun (n : ℕ) (y : Y) => y ^ n :=
    by_rec_nat (one.const.congr fun _ => (pow_zero _).symm)
      (fun _ y z => z * y) (by effective) (fun n y => (pow_succ y n).symm)
  change Eff fun (y : Y) (n : ℕ) => y ^ n
  effective

@[effective]
lemma nsmul [AddMonoid Y] (zero : Eff (0 : Y)) (add : Eff ((· + ·) : Y → Y → Y)) :
    Eff ((· • ·) : ℕ → Y → Y) :=
  by_rec_nat (zero.const.congr fun _ => (zero_nsmul _).symm)
    (fun _ y z => z + y) (by effective) (fun n y => (succ_nsmul y n).symm)

@[effective]
lemma natCast [AddMonoidWithOne Y] (zero : Eff (0 : Y)) (one : Eff (1 : Y))
    (add : Eff ((· + ·) : Y → Y → Y)) : Eff (Nat.cast : ℕ → Y) := by
  apply by_nat _ (fun _ y => y + 1) (by effective) (fun n => (Nat.cast_succ n).symm)
  simpa using zero

@[effective low]
lemma numeral [NatCast Y] {k : ℕ} [k.AtLeastTwo] (h : Eff (Nat.cast : ℕ → Y)) :
    Eff (OfNat.ofNat k : Y) := by
  rw [← Nat.cast_ofNat]
  exact h.app (Eff.any _)

@[effective]
lemma sub [AddGroup Y] (add : Eff ((· + ·) : Y → Y → Y)) (neg : Eff ((- ·) : Y → Y)) :
    Eff ((· - ·) : Y → Y → Y) := by
  simp only [sub_eq_add_neg]
  effective

@[effective low]
lemma smul_self [Mul Y] (mul : Eff ((· * ·) : Y → Y → Y)) :
    Eff ((· • ·) : Y → Y → Y) := mul

lemma piUnary {f : X → Y} (hf : Eff f) : Eff fun (x : I → X) i => f (x i) := by effective

lemma piBinary {f : X → Y → Z} (hf : Eff f) :
    Eff fun (x : I → X) (y : I → Y) i => f (x i) (y i) := by effective

@[to_additive (attr := effective)]
lemma piOne [One Y] (h : Eff (1 : Y)) : Eff (1 : I → Y) := h.const

@[effective]
lemma piNeg [Neg Y] (h : Eff ((- ·) : Y → Y)) : Eff ((- ·) : (I → Y) → (I → Y)) :=
  h.piUnary

@[to_additive (attr := effective)]
lemma piMul [Mul Y] (h : Eff ((· * ·) : Y → Y → Y)) :
    Eff ((· * ·) : (I → Y) → (I → Y) → (I → Y)) := h.piBinary

@[effective]
lemma piSMul [SMul X Y] (h : Eff ((· • ·) : X → Y → Y)) :
    Eff ((· • ·) : X → (I → Y) → (I → Y)) :=
  show Eff fun (x : X) (y : I → Y) i => x • y i from by effective

@[effective]
lemma piSMulPi [SMul X Y] (h : Eff ((· • ·) : X → Y → Y)) :
    Eff ((· • ·) : (I → X) → (I → Y) → (I → Y)) := h.piBinary

@[to_additive (attr := effective)]
lemma prodOne [One X] [One Y] (hx : Eff (1 : X)) (hy : Eff (1 : Y)) :
    Eff (1 : X × Y) := hx.mk_prod hy

@[effective]
lemma prodNeg [Neg X] [Neg Y] (hx : Eff ((- ·) : X → X)) (hy : Eff ((- ·) : Y → Y)) :
    Eff ((- ·) : X × Y → X × Y) :=
  (hx.comp Eff.fst).prod (hy.comp Eff.snd)

@[to_additive (attr := effective)]
lemma prodMul [Mul X] [Mul Y] (hx : Eff ((· * ·) : X → X → X))
    (hy : Eff ((· * ·) : Y → Y → Y)) :
    Eff ((· * ·) : X × Y → X × Y → X × Y) :=
  show Eff fun a b : X × Y => (a.1 * b.1, a.2 * b.2) from by effective

@[effective]
lemma prodSMul [SMul Z X] [SMul Z Y] (hx : Eff ((· • ·) : Z → X → X))
    (hy : Eff ((· • ·) : Z → Y → Y)) :
    Eff ((· • ·) : Z → X × Y → X × Y) :=
  show Eff fun (a : Z) (b : X × Y) => (a • b.1, a • b.2) from by effective

end Eff

/-! ### Cantor compactness -/

open Filter

lemma Info.app_mono (r : Info) : Monotone r.app :=
  fun _ _ h _ ⟨l, hl, H⟩ => ⟨l, hl, fun i hi => h i (H i hi)⟩

lemma Info.app_eventually {A : Type} {F : Filter A} {p r : Info} {q : A → Info}
    (h : ∀ i, p i → ∀ᶠ a in F, q a i) {n : ℕ} (hr : r.app p n) :
    ∀ᶠ a in F, r.app (q a) n := by
  obtain ⟨l, hl, H⟩ := hr
  have k : ∀ᶠ a in F, ∀ i ∈ l, q a i :=
    (eventually_all_finite (I := {i | i ∈ l}) l.finite_toSet).mpr (fun i hi => h i (H i hi))
  exact k.mono fun a ha => ⟨l, hl, ha⟩

open Encodable
open scoped Topology

private abbrev Streams := ℕ → Bool

private def ticket (i : ℕ) (b : Bool) := encode ([i], encode b)

private def diary (n : ℕ) (x : Streams) : Info :=
  fun k => ∃ i < n, k = ticket i (x i)

private def fullDiary (x : Streams) : Info :=
  fun k => ∃ i, k = ticket i (x i)

private lemma fullDiary_names (x : Streams) : names (fullDiary x) x := by
  intro p j hj m
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨l, ⟨i, hi⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (encode_injective hi)
    rw [(hj i).mp (h _ (by simp))]
  · exact ⟨[j], ⟨j, by rw [h]; rfl⟩, fun i hi => (hj _).mpr (by simpa using hi)⟩

private lemma diary_congr (n : ℕ) {x y : Streams} (h : ∀ i < n, x i = y i) :
    diary n x = diary n y := by
  funext k
  unfold diary
  exact propext (exists_congr fun i => and_congr_right fun hi => by rw [h i hi])

private lemma all_diaries : Eff fun n (Q : Info → Prop) => ∀ x, Q (diary n x) := by
  have : Eff ticket :=
    Eff.prim₂ (Primrec.encode.comp
      ((Primrec.list_cons.comp .fst (Primrec.const [])).pair (Primrec.encode.comp .snd)))
  apply Eff.by_nat _ (fun n u Q => u fun p => ∀ b, Q (fun k => p k ∨ k = ticket n b))
    (by effective)
  · intro n
    funext Q
    apply propext
    have eqn (x : Streams) : diary (n+1) x = (fun k => diary n x k ∨ k = ticket n (x n)) := by
      funext k
      unfold diary
      exact propext (Nat.exists_lt_succ_right)
    constructor
    · intro h x
      rw [eqn]
      exact h x (x n)
    · intro h x b
      let y := Function.update x n b
      have e : diary n y = diary n x := diary_congr _ fun _ hi => Function.update_of_ne hi.ne _ _
      have f : y n = b := Function.update_self ..
      have g := h y
      rwa [eqn, e, f] at g
  · unfold diary
    simp
    effective

private lemma cantor_cover (r : Info) :
    (∃ n, ∀ x, r.app (diary n x) 0) ↔ ∀ x, r.app (fullDiary x) 0 := by
  constructor
  · rintro ⟨n, h⟩ x
    have sub : diary n x ≤ fullDiary x := fun _ ⟨i,_, hi⟩ => ⟨i, hi⟩
    exact r.app_mono sub 0 (h x)
  intro h
  let U (n : ℕ) := {x | r.app (diary n x) 0}
  have cov : Set.univ ⊆ ⋃ n, U n := by
    intro x _
    have gain : ∀ᶠ n in atTop, r.app (diary n x) 0 := by
      apply Info.app_eventually _ (h x)
      rintro k ⟨i, hi⟩
      exact (eventually_gt_atTop i).mono fun n hn => ⟨i, hn, hi⟩
    exact Set.mem_iUnion.mpr gain.exists
  have op (n) : IsOpen (U n) := by
    refine isOpen_iff_mem_nhds.mpr (fun x hx => Info.app_eventually ?_ hx)
    rintro k ⟨i, hi, rfl⟩
    have e : ∀ᶠ y : Streams in 𝓝 x, y i = x i :=
      (show ContinuousAt (fun y : Streams => y i) x from (continuous_apply i).continuousAt).eventually
        (show ∀ᶠ b in 𝓝 (x i), b = x i from by simp)
    exact e.mono fun y hy => ⟨i, hi, by rw [hy]⟩
  have m : Monotone U := fun _ _ hm _ hx =>
    r.app_mono (fun _ ⟨i, hi, h⟩ => ⟨i, hi.trans_le hm, h⟩) 0 hx
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U op cov m.directed_le
  exact ⟨n, fun _ => hn (Set.mem_univ _)⟩

/-- Compactness of Cantor space (binary streams).

Given an evaluator for P, test it on *partial* diaries (first n bits of a stream).
Sufficiency follows by positivity, necessity by an increasing open cover argument.
At each length only finitely many cases are needed. -/
instance : KC (ℕ → Bool) where
  all := by
    apply Eff.on_names (fun r => ∃ n, ∀ x, r.app (diary n x) 0)
    · let check := fun n (Q : Info → Prop) => ∀ x, Q (diary n x)
      have : Eff check := all_diaries
      change Eff fun r : Info => ∃ n, check n (fun p => r.app p 0)
      effective
    · intro r P h
      exact propext ((cantor_cover r).trans (forall_congr' fun x => h _ _ (fullDiary_names x)))

/-! ### Matrices -/

variable {J K : Type} [Rep J] [Rep K]

instance [Finite I] [EffDiscrete I] [Finite J] [EffDiscrete J] [KC Y] :
    KC (Matrix I J Y) := inferInstanceAs (KC (I → J → Y))

instance [Finite I] [EffDiscrete I] [Finite J] [EffDiscrete J] [Overt Y] :
    Overt (Matrix I J Y) := inferInstanceAs (Overt (I → J → Y))

instance [Overt I] [Overt J] [EffT2 Y] : EffT2 (Matrix I J Y) :=
  inferInstanceAs (EffT2 (I → J → Y))

instance [Admissible Y] : Admissible (Matrix I J Y) :=
  inferInstanceAs (Admissible (I → J → Y))

namespace Eff

@[effective]
lemma matrix_of : Eff (Matrix.of : (I → J → Y) → Matrix I J Y) :=
  Eff.id (X := I → J → Y)

@[effective]
lemma matrix_transpose : Eff (Matrix.transpose : Matrix I J Y → Matrix J I Y) := by
  show Eff fun (A : Matrix I J Y) => Matrix.of (fun j i => A i j)
  effective

@[effective]
lemma matrix_zero [Zero Y] (h : Eff (0 : Y)) : Eff (0 : Matrix I J Y) :=
  show Eff (0 : I → J → Y) from by effective

@[effective]
lemma matrix_add [Add Y] (h : Eff ((· + ·) : Y → Y → Y)) :
    Eff ((· + ·) : Matrix I J Y → Matrix I J Y → Matrix I J Y) :=
  show Eff ((· + ·) : (I → J → Y) → _ → _) from by effective

@[effective]
lemma matrix_neg [Neg Y] (h : Eff ((- ·) : Y → Y)) :
    Eff ((- ·) : Matrix I J Y → Matrix I J Y) :=
  show Eff ((- ·) : (I → J → Y) → _) from by effective

@[effective]
lemma matrix_smul [SMul X Y] (h : Eff ((· • ·) : X → Y → Y)) :
    Eff ((· • ·) : X → Matrix I J Y → Matrix I J Y) :=
  show Eff fun (x : X) (A : Matrix I J Y) => Matrix.of (fun i j => x • A i j) from by effective

@[effective]
lemma matrix_mul [Fintype J] [EffAny J] [Mul Y] [AddCommMonoid Y]
    (zero : Eff (0 : Y)) (add : Eff ((· + ·) : Y → Y → Y)) (mul : Eff ((· * ·) : Y → Y → Y)) :
    Eff ((· * ·) : Matrix I J Y → Matrix J K Y → Matrix I K Y) := by
  show Eff fun (A : Matrix I J Y) (B : Matrix J K Y) =>
    Matrix.of fun i k => ∑ j, A i j * B j k
  effective

@[effective]
lemma dot [Fintype I] [EffAny I] [Mul Y] [AddCommMonoid Y]
    (zero : Eff (0 : Y)) (add : Eff ((· + ·) : Y → Y → Y)) (mul : Eff ((· * ·) : Y → Y → Y)) :
    Eff (dotProduct : (I → Y) → (I → Y) → Y) := by
  unfold dotProduct
  effective

@[effective]
lemma mulVec [Fintype J] [NonUnitalNonAssocSemiring Y]
    (h : Eff (dotProduct : (J → Y) → (J → Y) → Y)) :
    Eff (Matrix.mulVec : Matrix I J Y → (J → Y) → (I → Y)) := by
  unfold Matrix.mulVec
  effective

@[effective]
lemma vecMul [Fintype I] [NonUnitalNonAssocSemiring Y]
    (h : Eff (dotProduct : (I → Y) → (I → Y) → Y)) :
    Eff (Matrix.vecMul : (I → Y) → Matrix I J Y → (J → Y)) := by
  unfold Matrix.vecMul
  effective

section
variable [DecidableEq I] [EffDiscrete I]

@[effective]
lemma update : Eff (@Function.update I (fun _ => Y) _) := by
  change Eff fun (f : I → Y) i x j => Function.update f i x j
  simp only [Function.update_apply]
  effective

@[effective]
lemma pi_single [Zero Y] (h : Eff (0 : Y)) :
    Eff (@Pi.single I (fun _ => Y) _ _) := by
  change Eff fun i x j => @Pi.single I (fun _ => Y) _ _ i x j
  simp only [Pi.single_apply]
  effective

@[effective]
lemma diagonal [Zero Y] (h : Eff (0 : Y)) :
    Eff (Matrix.diagonal : (I → Y) → Matrix I I Y) := by
  change Eff fun d : I → Y => Matrix.of fun i j => Matrix.diagonal d i j
  simp only [Matrix.diagonal_apply]
  effective

@[effective]
lemma matrix_one [Zero Y] [One Y] (zero : Eff (0 : Y)) (one : Eff (1 : Y)) :
    Eff (1 : Matrix I I Y) := by
  change Eff (Matrix.diagonal (fun _ : I => (1:Y)))
  effective

@[effective]
lemma updateRow :
    Eff (Matrix.updateRow : Matrix I J Y → I → (J → Y) → Matrix I J Y) := by
  change Eff fun (A : Matrix I J Y) i f => Matrix.of fun k j => A.updateRow i f k j
  simp only [Matrix.updateRow_apply]
  effective

variable [Fintype I]

@[effective]
lemma det [CommRing Y] (zero : Eff (0 : Y)) (one : Eff (1 : Y))
    (neg : Eff ((- ·) : Y → Y))
    (add : Eff ((· + ·) : Y → Y → Y)) (mul : Eff ((· * ·) : Y → Y → Y)) :
    Eff (Matrix.det : Matrix I I Y → Y) := by
  change Eff fun A : Matrix I I Y => A.det
  simp only [Matrix.det_apply]
  apply Eff.finset_sum_pointwise zero add
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
  · simp only [e, one_smul]
    effective
  · simp only [e, Units.neg_smul, one_smul]
    effective

@[effective]
lemma adjugate [CommRing Y] (zero : Eff (0 : Y)) (one : Eff (1 : Y))
    (d : Eff (Matrix.det : Matrix I I Y → Y)) :
    Eff (Matrix.adjugate : Matrix I I Y → Matrix I I Y) := by
  change Eff fun (A : Matrix I I Y) => Matrix.of fun i j => A.adjugate i j
  simp only [Matrix.adjugate_apply]
  effective

end

@[effective]
lemma matrix_inv [DecidableEq I] [Fintype I] [Field Y] {f : X → Matrix I I Y}
    (h : Eff fun x => (f x).det⁻¹ • (f x).adjugate) : Eff fun x => (f x)⁻¹ := by
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv] using h

@[effective]
lemma matrix_map : Eff (@Matrix.map I J X Y) := by
  change Eff fun (A : Matrix I J X) (f : X → Y) => Matrix.of (fun i j => f (A i j))
  effective

@[effective] lemma vecCons {n : ℕ} : Eff (@Matrix.vecCons Y n) := Eff.finCons

@[effective] lemma vecEmpty : Eff (@Matrix.vecEmpty Y) := Eff.empty _

/-! ### Bounded quantifiers -/

private lemma blt : Eff fun (n : ℕ) (P : ℕ → Prop) => ∀ i < n, P i := by
  apply Eff.by_nat _ (fun i u P => u P ∧ P i) (by effective)
  · intro n
    funext P
    exact propext (Nat.forall_lt_succ_right).symm
  · simp
    effective

@[effective high]
lemma all_lt {f : X → ℕ} {P : ∀ x, (i : ℕ) → i < f x → Prop} (hf : Eff f)
    (h : Eff fun x i => ∀ hi, P x i hi) : Eff fun x => ∀ i hi, P x i hi :=
  ((blt.comp hf).apps h).iff fun _ =>
    ⟨fun g i hi => g i hi hi, fun g i _ => g i⟩

@[effective high]
lemma all_le {f : X → ℕ} {P : ∀ x, (i : ℕ) → i ≤ f x → Prop} (hf : Eff f)
    (h : Eff fun x i => ∀ hi, P x i hi) : Eff fun x => ∀ i hi, P x i hi :=
  ((blt.comp (Eff.succ.comp hf)).apps h).iff fun _ =>
    ⟨fun g i hi => g i (Nat.lt_succ_of_le hi) hi, fun g i _ => g i⟩

end Eff

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
