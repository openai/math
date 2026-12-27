module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Arc

/-!
# Extending operators one coordinate at a time

If restriction to certain coordinates induces a bijection on unary
operators between slices, it induces a bijection on multivariable
operators. Here "restriction" can be a narrowing of the matching
relation, or pullback under order embeddings.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cross

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

variable {A B A' B' : Type*} [Preorder A] [Preorder B] [Preorder A'] [Preorder B']
  {C : Type*} [Category* C]

section
variable {F : A ⥤ C} {G : B ⥤ C} {r : A → B → Prop}

@[reassoc]
theorem natGo (s : Cross F G r) {a c : A} {b d : B} (ha : a ≤ c) (hb : b ≤ d)
    (h : r a b) (h' : r c d) :
    F.go ha ≫ s.app c d h' = s.app a b h ≫ G.go hb :=
  s.naturality ha hb h h'

/-- If pulling back checks equality it also checks compatibility with
natural transformations on both sides. -/
theorem comm_lift {F' : A ⥤ C} {G' : B ⥤ C}
    (i : A' ⥤ A) (j : B' ⥤ B) {r' : A' → B' → Prop}
    (h : ∀ a b, r' a b → r (i.obj a) (j.obj b))
    (inj : Function.Injective fun s : Cross F G' r => s.pull i j h)
    (s : Cross F G r) (t : Cross F' G' r) (l : F ⟶ F') (m : G ⟶ G')
    (sq : ∀ a b hab, l.app _ ≫ t.app _ _ (h a b hab) = s.app _ _ (h a b hab) ≫ m.app _) :
    ∀ a b hab, l.app _ ≫ t.app a b hab = s.app a b hab ≫ m.app _ := by
  have he : t.whisker l (𝟙 _) = s.whisker (𝟙 _) m := inj (Cross.ext fun a b hab => by
    simpa using! sq a b hab)
  intro a b hab
  simpa using congrArg (fun s => s.app a b hab) he

/-- Pullback when all matches are in the image. -/
theorem pull_bijective (i : A' ⥤ A) (j : B' ⥤ B) {r' : A' → B' → Prop}
    (h : ∀ a b, r' a b → r (i.obj a) (j.obj b))
    (hi : ∀ a b, i.obj a ≤ i.obj b → a ≤ b)
    (hj : ∀ a b, j.obj a ≤ j.obj b → a ≤ b)
    (sur : ∀ a b, r a b → ∃ x y, r' x y ∧ i.obj x = a ∧ j.obj y = b) :
    Function.Bijective fun s : Cross F G r => s.pull i j h := by
  constructor
  · intro s t he
    exact Cross.ext fun a b hab => by
      obtain ⟨x, y, p, rfl, rfl⟩ := sur a b hab
      exact congrArg (fun s => s.app x y p) he
  intro s
  let z (a b) (p : r' a b) : F.obj (i.obj a) ⟶ G.obj (j.obj b) := s.app a b p
  have sq {x x' y y'} (hx : i.obj x ≤ i.obj x') (hy : j.obj y ≤ j.obj y') (p q) :
      F.go hx ≫ z x' y' q = z x y p ≫ G.go hy :=
    s.naturality (hi _ _ hx) (hj _ _ hy) p q
  choose l m p el em using sur
  refine ⟨⟨fun a b hab =>
    F.go (el a b hab).ge ≫ z _ _ (p a b hab) ≫ G.go (em a b hab).le, ?_⟩, ?_⟩
  · intro a c b d ha hb hab hcd
    change F.go ha ≫ _ = _ ≫ G.go hb
    have hl := (el a b hab).le.trans (ha.trans (el c d hcd).ge)
    have hm := (em a b hab).le.trans (hb.trans (em c d hcd).ge)
    rw [F.go_go_assoc, F.go_via_assoc _ (el a b hab).ge hl,
      reassoc_of% (sq hl hm (p _ _ hab) (p _ _ hcd))]
    simp only [Category.assoc, G.go_go]
  · exact Cross.ext fun a b hab => by
      change F.go _ ≫ z _ _ (p _ _ (h _ _ hab)) ≫ G.go _ = z a b hab
      rw [reassoc_of% (sq _ (em _ _ (h _ _ hab)).ge hab (p _ _ (h _ _ hab))),
        G.go_go, G.go_refl, Category.comp_id]

end

namespace Multi

attribute [local instance 2000] Preorder.smallCategory

variable {I : Type*}

/-- Product matching. -/
def allPairs (r : I → A → B → Prop) (x : I → A) (y : I → B) :=
  ∀ i, r i (x i) (y i)

/-- Apply the same functor on each axis. -/
def coordinate (I : Type*) (p : A' ⥤ A) : (I → A') ⥤ (I → A) :=
  (show Monotone (fun x : I → A' => fun i => p.obj (x i)) from
    fun _ _ h i => (p.map (homOfLE (h i))).le).functor

variable [DecidableEq I]

/-- Vary one coordinate. -/
def vary (i : I) (x : I → A) : A ⥤ (I → A) :=
  (show Monotone (Function.update x i) from Function.update_mono).functor

section
variable (i : I) {x x' : I → A}

theorem vary_obj (x : I → A) (a : A) : (vary i x).obj a = Function.update x i a := rfl
theorem vary_self (x : I → A) : (vary i x).obj (x i) = x := Function.update_eq_self ..

theorem vary_le (hx : x ≤ x') {a a' : A} (ha : a ≤ a') :
    (vary i x).obj a ≤ (vary i x').obj a' := by
  intro j
  by_cases h : j = i
  · subst j; simpa only [vary_obj, Function.update_self] using ha
  · simpa only [vary_obj, Function.update_of_ne h] using hx j

def compare (F : (I → A) ⥤ C) (hx : x ≤ x') : vary i x ⋙ F ⟶ vary i x' ⋙ F where
  app _ := F.go (vary_le i hx le_rfl)
  naturality := by intros; simp only [Functor.go, Functor.comp_map]; erw [← F.map_comp, ← F.map_comp]; rfl

end

variable {F : (I → A) ⥤ C} {G : (I → B) ⥤ C}
    {r s : I → A → B → Prop}

private theorem step (h : s ≤ r)
    (i : I) (eq : ∀ j, j ≠ i → ∀ a b, r j a b → s j a b)
    (hyp : ∀ x y,
      Function.Bijective fun t : Cross (vary i x ⋙ F) (vary i y ⋙ G) (r i) =>
        t.restrict (r' := s i) (fun a b => h i a b)) :
    Function.Bijective fun t : Cross F G (allPairs r) =>
      t.restrict (r' := allPairs s) (fun _ _ p j => h j _ _ (p j)) := by
  have lift {x : I → A} {y : I → B} (p : allPairs r x y) {a b} (q : r i a b) :
      allPairs r ((vary i x).obj a) ((vary i y).obj b) := by
    intro j
    by_cases e : j = i
    · subst j; simpa only [vary_obj, Function.update_self] using q
    · simpa only [vary_obj, Function.update_of_ne e] using p j
  have lift' {x : I → A} {y : I → B} (p : allPairs r x y) {a b} (q : s i a b) :
      allPairs s ((vary i x).obj a) ((vary i y).obj b) := by
    intro j
    by_cases e : j = i
    · subst j; simpa only [vary_obj, Function.update_self] using q
    · simpa only [vary_obj, Function.update_of_ne e] using eq j e _ _ (p j)
  constructor
  · intro t u e
    apply Cross.ext; intro x y p
    let z (t : Cross F G (allPairs r)) : Cross _ _ (r i) :=
      t.pull (vary i x) (vary i y) fun _ _ => lift p
    have e' : z t = z u := (hyp x y).injective <|
      Cross.ext fun a b q =>
        congrArg (fun f => f.app _ _ (lift' p q)) e
    have e'' : t.app _ _ (lift p (p i)) = u.app _ _ (lift p (p i)) :=
      congrArg (fun f => f.app _ _ (p i)) e'
    have all (q : allPairs r ((vary i x).obj (x i)) ((vary i y).obj (y i))) :
        t.app _ _ q = u.app _ _ q := e''
    rw [vary_self, vary_self] at all
    exact all p
  intro t
  let z x y (p : allPairs r x y) : Cross _ _ (s i) :=
    t.pull (vary i x) (vary i y) fun _ _ => lift' p
  choose w hw using fun x y p => (hyp x y).surjective (z x y p)
  let M x y p a b q :
      F.obj ((vary i x).obj a) ⟶ G.obj ((vary i y).obj b) :=
    (w x y p).app a b q
  have mw {x y} (p : allPairs r x y) {a b} (q : s i a b) :
      M x y p a b (h i a b q) = t.app _ _ (lift' p q) :=
    congrArg (fun f => f.app a b q) (hw x y p)
  have sq {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') (p : allPairs r x y)
      (p' : allPairs r x' y') {a b} (q : r i a b) :
      F.go (vary_le i hx (le_refl a)) ≫ M x' y' p' a b q =
      M x y p a b q ≫ G.go (vary_le i hy le_rfl) := by
    refine comm_lift (𝟭 A) (𝟭 B) (r' := s i) (fun a b => h i a b)
      (hyp x y').injective (w x y p) (w x' y' p')
      (compare i F hx) (compare i G hy) ?_ a b q
    intro a b h
    change F.go _ ≫ M _ _ _ a b _ = M _ _ _ a b _ ≫ G.go _
    rw [mw _ h, mw _ h]; apply t.natGo
  have nat {x y} (p : allPairs r x y) {a c b d} (ha : a ≤ c) (hb : b ≤ d)
      (q : r i a b) (q' : r i c d) :
      F.go (vary_le i le_rfl ha) ≫ M x y p c d q' =
      M x y p a b q ≫ G.go (vary_le i le_rfl hb) :=
    (w x y p).natGo ha hb q q'
  refine ⟨⟨fun x y p =>
    F.go (vary_self i x).ge ≫ M x y p _ _ (p i) ≫ G.go (vary_self i y).le, ?_⟩, ?_⟩
  · intro x x' y y' hx hy p p'
    change F.go hx ≫ _ = _ ≫ G.go hy
    rw [F.go_go_assoc,
      F.go_via_assoc _ (vary_self i x).ge (vary_le i hx (hx i)),
      F.go_via_assoc _ (vary_le i (le_refl x) (hx i)) (vary_le i hx le_rfl),
      reassoc_of% (sq hx hy p p' (p' i)), reassoc_of% (nat p (hx i) (hy i) (p i) (p' i))]
    simp
  · apply Cross.ext
    intro x y p
    let p' : allPairs r x y := fun j => h j _ _ (p j)
    change F.go _ ≫ M x y p' _ _ (p' i) ≫ G.go _ = _
    rw [mw p' (p i), t.natGo_assoc _ (vary_self i y).ge p, G.go_go, G.go_refl,
      Category.comp_id]

theorem restrict_all [Finite I] (h : s ≤ r)
    (hyp : ∀ i x y,
      Function.Bijective fun t : Cross (vary i x ⋙ F) (vary i y ⋙ G) (r i) =>
        t.restrict (r' := s i) (fun a b => h i a b)) :
    Function.Bijective fun t : Cross F G (allPairs r) =>
      t.restrict (r' := allPairs s) (fun _ _ p j => h j _ _ (p j)) := by
  let m (d : Finset I) i := if i ∈ d then r i else s i
  have le (d) : s ≤ m d := by intro i; dsimp [m]; split; exact h i; exact le_rfl
  let goal (p : I → A → B → Prop) := ∀ hp : s ≤ p,
    Function.Bijective fun t : Cross F G (allPairs p) =>
      t.restrict (r' := allPairs s) (fun _ _ a i => hp i _ _ (a i))
  have main (d : Finset I) : goal (m d) := by
    induction d using Finset.induction with
    | empty =>
      rw [show m ∅ = s by funext i; simp [m]]
      intro
      exact Function.bijective_id
    | @insert i d hi ih =>
      have off (j) (hj : j ≠ i) : m d j = m (insert i d) j := by simp [m, hj]
      have h' : m d ≤ m (insert i d) := by
        intro j
        by_cases e : j = i
        · subst j; simpa [m, hi] using h i
        · exact (off j e).le
      intro
      refine (ih (le d)).comp (step h' i
        (fun j hj a b => (off j hj).ge a b) ?_)
      intro x y
      have here (l : m d i ≤ m (insert i d) i) :
          Function.Bijective fun t : Cross (vary i x ⋙ F) (vary i y ⋙ G) (m (insert i d) i) =>
            t.restrict (r' := m d i) (fun a b => l a b) := by
        revert l
        rw [show m d i = s i by simp [m, hi], show m (insert i d) i = r i by simp [m]]
        exact fun _ => hyp i x y
      exact here (h' i)
  let := Fintype.ofFinite I
  have k := main Finset.univ
  rw [show m Finset.univ = r by funext i; simp [m]] at k
  exact k h

/-- If a pullback is bijective on each axis (holding spectator
coordinates fixed independently on source and target), it is bijective. -/
theorem pull_all [Finite I] {r' : I → A' → B' → Prop} (p : A' ⥤ A) (q : B' ⥤ B)
    (h : ∀ i a b, r' i a b → r i (p.obj a) (q.obj b))
    (hp : ∀ a b, p.obj a ≤ p.obj b → a ≤ b)
    (hq : ∀ a b, q.obj a ≤ q.obj b → a ≤ b)
    (hyp : ∀ i x y,
      Function.Bijective fun t : Cross (vary i x ⋙ F) (vary i y ⋙ G) (r i) =>
        t.pull p q (r' := r' i) (h i)) :
    Function.Bijective fun t : Cross F G (allPairs r) =>
      t.pull (coordinate I p) (coordinate I q) (r' := allPairs r')
        fun _ _ m i => h i _ _ (m i) := by
  let s i a b := ∃ a' b', r' i a' b' ∧ p.obj a' = a ∧ q.obj b' = b
  have le : s ≤ r := by
    rintro i _ _ ⟨a, b, m, rfl, rfl⟩
    exact h i a b m
  have mid (i a b) (m : r' i a b) : s i (p.obj a) (q.obj b) := ⟨_, _, m, rfl, rfl⟩
  have up : Function.Bijective fun t : Cross F G (allPairs s) =>
      t.pull (coordinate I p) (coordinate I q) (r' := allPairs r')
        fun _ _ m i => mid i _ _ (m i) := by
    apply pull_bijective
    · exact fun _ _ m i => hp _ _ (m i)
    · exact fun _ _ m i => hq _ _ (m i)
    intro x y m
    choose a b f ha hb using m
    exact ⟨a, b, f, funext ha, funext hb⟩
  refine up.comp (restrict_all le ?_)
  intro i x y
  exact ((pull_bijective p q (r' := r' i) (mid i) hp hq (fun _ _ => id)).of_comp_iff' _).mp
    (hyp i x y)

end Multi
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cross
