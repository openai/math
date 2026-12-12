import OAI.CategoryTheory.DG.SlotProjections

/-!
Cartesian and cocartesian arrows extend a lift from the base objects of a well-founded recursion.
-/

namespace OAI.CategoryTheory.DG.RepLift

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v w w' u t t'
variable {J : Type u} [Category.{v} J]
  {B : Type t} [Category.{w} B]
  {D : Type t'} [Category.{w'} D]

/-- Strongly cartesian. -/
def Cartesian (π : D ⥤ B) {x y : D} (f : x ⟶ y) : Prop :=
  ∀ ⦃z : D⦄ (h : z ⟶ y) (k : π.obj z ⟶ π.obj x), k ≫ π.map f = π.map h →
    ∃! g, π.map g = k ∧ g ≫ f = h

def Cocartesian (π : D ⥤ B) {x y : D} (f : x ⟶ y) : Prop :=
  ∀ ⦃z : D⦄ (h : x ⟶ z) (k : π.obj y ⟶ π.obj z), π.map f ≫ k = π.map h →
    ∃! g, π.map g = k ∧ f ≫ g = h

lemma Cartesian.ext {π : D ⥤ B} {x y : D} {f : x ⟶ y} (h : Cartesian π f)
    {z : D} {g g' : z ⟶ x} (k : π.map g = π.map g') (e : g ≫ f = g' ≫ f) :
    g = g' :=
  (h _ _ ((π.map_comp g' f).symm)).unique ⟨k, e⟩ ⟨rfl, rfl⟩

lemma Cocartesian.ext {π : D ⥤ B} {x y : D} {f : x ⟶ y} (h : Cocartesian π f)
    {z : D} {g g' : y ⟶ z} (k : π.map g = π.map g') (e : f ≫ g = f ≫ g') :
    g = g' :=
  (h _ _ ((π.map_comp f g').symm)).unique ⟨k, e⟩ ⟨rfl, rfl⟩

lemma Cartesian.ofIso {π : D ⥤ B} {x y : D} (f : x ⟶ y) [IsIso f] : Cartesian π f := by
  intro z h k e
  exact ⟨h ≫ inv f, ⟨by simp [← e], by simp⟩, fun g hg => by simp [← hg.2]⟩

lemma Cocartesian.ofIso {π : D ⥤ B} {x y : D} (f : x ⟶ y) [IsIso f] : Cocartesian π f := by
  intro z h k e
  exact ⟨inv f ≫ h, ⟨by simp [← e], by simp⟩, fun g hg => by simp [← hg.2]⟩

structure Recursion (J : Type u) [Category.{v} J] where
  CanPull : J → Prop
  CanPush : J → Prop
  apart {x} : CanPull x → ¬ CanPush x
  trg {x} : CanPull x → J
  pullStep {x} (h : CanPull x) : x ⟶ trg h
  src {x} : CanPush x → J
  pushStep {x} (h : CanPush x) : src h ⟶ x
  deg : J → ℕ
  pull_decreases {x} (h : CanPull x) : deg (trg h) < deg x
  push_decreases {x} (h : CanPush x) : deg (src h) < deg x

namespace Recursion
variable (R : Recursion J) {x y z : J}

def Base (x : J) : Prop := ¬ R.CanPull x ∧ ¬ R.CanPush x

/-- Exactly one way to determine a morphism. -/
inductive Rule (f : x ⟶ y) : Type v
  | base (hx : R.Base x) (hy : R.Base y)
  | pre (h : R.CanPull x) (g : R.trg h ⟶ y) (w : R.pullStep h ≫ g = f)
  | post (h : R.CanPush y) (g : x ⟶ R.src h) (w : g ≫ R.pushStep h = f)
  | source (h : R.CanPush x)
  | target (h : R.CanPull y)

structure UniqueRules : Prop where
  has {x y : J} (f : x ⟶ y) : Nonempty (R.Rule f)
  eq {x y : J} {f : x ⟶ y} : ∀ r r' : R.Rule f, r = r'

@[elab_as_elim] theorem ind {P : J → Prop} (x : J)
    (base : ∀ {x}, R.Base x → P x)
    (c : ∀ {x} (h : R.CanPull x), P (R.trg h) → P x)
    (e : ∀ {x} (h : R.CanPush x), P (R.src h) → P x) : P x := by
  refine (measure R.deg).wf.induction x ?_
  intro x ih
  by_cases h : R.CanPull x
  · exact c h (ih _ (R.pull_decreases h))
  by_cases k : R.CanPush x
  · exact e k (ih _ (R.push_decreases k))
  exact base ⟨h, k⟩

/-- Recursion on objects, relational form. -/
lemma build {P : J → Sort t}
    (base : ∀ {x}, R.Base x → P x)
    (c : ∀ {x} (h : R.CanPull x), P (R.trg h) → P x)
    (e : ∀ {x} (h : R.CanPush x), P (R.src h) → P x) :
    ∃ p : ∀ x, P x, (∀ {x} (h : R.Base x), p x = base h) ∧
      (∀ {x} (h : R.CanPull x), p x = c h (p _)) ∧
      ∀ {x} (h : R.CanPush x), p x = e h (p _) := by
  classical
  let step (x) (ih : ∀ y, R.deg y < R.deg x → P y) : P x :=
    if h : R.CanPull x then c h (ih _ (R.pull_decreases h)) else
    if k : R.CanPush x then e k (ih _ (R.push_decreases k)) else base ⟨h, k⟩
  refine ⟨(measure R.deg).wf.fix step, ?_, ?_, ?_⟩
  all_goals intro x h; rw [WellFounded.fix_eq]
  · simp [step, h.1, h.2]
  · simp [step, h]
  · simp [step, h, show ¬ R.CanPull x from fun c => R.apart c h]

variable (π : D ⥤ B)

/-- Lifting data. -/
structure LiftData where
  obj : J → D
  down {x y : J} (f : x ⟶ y) : π.obj (obj x) ⟶ π.obj (obj y)
  down_id (x : J) : down (𝟙 x) = 𝟙 _
  down_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) : down (f ≫ g) = down f ≫ down g
  base {x y : J} : R.Base x → R.Base y → (x ⟶ y) → (obj x ⟶ obj y)
  base_id {x : J} (h : R.Base x) : base h h (𝟙 x) = 𝟙 _
  base_comp {x y z : J} (hx hy hz) (f : x ⟶ y) (g : y ⟶ z) :
    base hx hz (f ≫ g) = base hx hy f ≫ base hy hz g
  over_base {x y : J} (hx hy) (f : x ⟶ y) : π.map (base hx hy f) = down f
  c {x : J} (h : R.CanPull x) : obj x ⟶ obj (R.trg h)
  over_c {x : J} (h : R.CanPull x) : π.map (c h) = down (R.pullStep h)
  cartesian {x : J} (h : R.CanPull x) : Cartesian π (c h)
  e {x : J} (h : R.CanPush x) : obj (R.src h) ⟶ obj x
  over_e {x : J} (h : R.CanPush x) : π.map (e h) = down (R.pushStep h)
  cocartesian {x : J} (h : R.CanPush x) : Cocartesian π (e h)

variable {R π}

namespace LiftData
variable (S : R.LiftData π) (good : R.UniqueRules)

private abbrev Lift (f : x ⟶ y) :=
  { a : S.obj x ⟶ S.obj y // π.map a = S.down f }

private abbrev Smaller (x y : J) :=
  ∀ {x' y'}, R.deg x' + R.deg y' < R.deg x + R.deg y →
    ∀ f : x' ⟶ y', S.Lift f

private def Law (f : x ⟶ y) (ih : S.Smaller x y) (a : S.obj x ⟶ S.obj y) :
    R.Rule f → Prop
  | .base hx hy => a = S.base hx hy f
  | .pre h g _ => a = S.c h ≫ (ih (Nat.add_lt_add_right (R.pull_decreases h) _) g).1
  | .post h g _ => a = (ih (Nat.add_lt_add_left (R.push_decreases h) _) g).1 ≫ S.e h
  | .source h => S.e h ≫ a = (ih (Nat.add_lt_add_right (R.push_decreases h) _) (R.pushStep h ≫ f)).1
  | .target h => a ≫ S.c h = (ih (Nat.add_lt_add_left (R.pull_decreases h) _) (f ≫ R.pullStep h)).1

private lemma exists_lift (f : x ⟶ y) (ih : S.Smaller x y) (r : R.Rule f) :
    ∃ a : S.Lift f, S.Law f ih a.1 r := by
  cases r with
  | base hx hy => exact ⟨⟨_, S.over_base hx hy f⟩, rfl⟩
  | pre h g w =>
    let b := ih (Nat.add_lt_add_right (R.pull_decreases h) _) g
    exact ⟨⟨S.c h ≫ b.1, by rw [map_comp, S.over_c, b.2, ← S.down_comp, w]⟩, rfl⟩
  | post h g w =>
    let b := ih (Nat.add_lt_add_left (R.push_decreases h) _) g
    exact ⟨⟨b.1 ≫ S.e h, by rw [map_comp, S.over_e, b.2, ← S.down_comp, w]⟩, rfl⟩
  | source h =>
    let b := ih (Nat.add_lt_add_right (R.push_decreases h) _) (R.pushStep h ≫ f)
    obtain ⟨a, ha, hb⟩ :=
      (S.cocartesian h b.1 (S.down f) (by rw [S.over_e, b.2, S.down_comp])).exists
    exact ⟨⟨a, ha⟩, hb⟩
  | target h =>
    let b := ih (Nat.add_lt_add_left (R.pull_decreases h) _) (f ≫ R.pullStep h)
    obtain ⟨a, ha, hb⟩ := (S.cartesian h b.1 (S.down f) (by rw [S.over_c, b.2, S.down_comp])).exists
    exact ⟨⟨a, ha⟩, hb⟩

include good

private def fix {x y : J} (f : x ⟶ y) : S.Lift f :=
  (S.exists_lift f (fun _ g => fix g) (good.has f).some).choose
termination_by R.deg x + R.deg y

private lemma law (f : x ⟶ y) (r : R.Rule f) :
    S.Law f (fun _ g => S.fix good g) (S.fix good f).1 r := by
  rw [good.eq r (good.has f).some, LiftData.fix.eq_1 S good f]
  exact (S.exists_lift f (fun _ g => S.fix good g) (good.has f).some).choose_spec

def lift (f : x ⟶ y) : S.obj x ⟶ S.obj y := (S.fix good f).1

lemma over (f : x ⟶ y) :
    π.map (S.lift good f) = S.down f := by
  unfold lift; exact (S.fix good f).2

lemma lift_base (hx : R.Base x) (hy : R.Base y) (f : x ⟶ y) :
    S.lift good f = S.base hx hy f :=
  S.law good f (.base hx hy)

lemma pre (h : R.CanPull x) (g : R.trg h ⟶ y) :
    S.lift good (R.pullStep h ≫ g) = S.c h ≫ S.lift good g :=
  S.law good _ (.pre h g rfl)

lemma post (h : R.CanPush y) (g : x ⟶ R.src h) :
    S.lift good (g ≫ R.pushStep h) = S.lift good g ≫ S.e h :=
  S.law good _ (.post h g rfl)

lemma source (h : R.CanPush x) (f : x ⟶ y) :
    S.e h ≫ S.lift good f = S.lift good (R.pushStep h ≫ f) :=
  S.law good _ (.source h)

lemma target (h : R.CanPull y) (f : x ⟶ y) :
    S.lift good f ≫ S.c h = S.lift good (f ≫ R.pullStep h) :=
  S.law good _ (.target h)

lemma lift_id (x : J) : S.lift good (𝟙 x) = 𝟙 _ := by
  induction x using R.ind with
  | base h => rw [S.lift_base good h h, S.base_id]
  | c h ih =>
    apply (S.cartesian h).ext (by rw [π.map_id, S.over, S.down_id])
    simpa [S.target] using (S.pre good h (𝟙 _)).trans
      (by rw [ih, comp_id, id_comp] : _ = 𝟙 _ ≫ S.c h)
  | e h ih =>
    apply (S.cocartesian h).ext (by rw [π.map_id, S.over, S.down_id])
    simpa [S.source] using (S.post good h (𝟙 _)).trans
      (by rw [ih, comp_id, id_comp] : _ = S.e h ≫ 𝟙 _)

lemma lift_c (h : R.CanPull x) : S.lift good (R.pullStep h) = S.c h := by
  simpa [S.lift_id] using S.pre good h (𝟙 _)

lemma lift_e (h : R.CanPush x) : S.lift good (R.pushStep h) = S.e h := by
  simpa [S.lift_id] using S.post good h (𝟙 _)

lemma lift_comp (f : x ⟶ y) (g : y ⟶ z) :
    S.lift good (f ≫ g) = S.lift good f ≫ S.lift good g := by
  induction n : R.deg x + R.deg y + R.deg z using Nat.strong_induction_on
    generalizing x y z with
  | h n' ih =>
  have over : π.map (S.lift good (f ≫ g)) = π.map (S.lift good f ≫ S.lift good g) := by
    rw [map_comp, S.over, S.over, S.over, S.down_comp]
  by_cases hx : R.CanPush x
  · apply (S.cocartesian hx).ext over
    rw [S.source, ← assoc, ← assoc, S.source]
    exact ih _ (by have := R.push_decreases hx; omega) _ _ rfl
  by_cases hz : R.CanPull z
  · apply (S.cartesian hz).ext over
    rw [S.target, assoc, assoc, S.target]
    exact ih _ (by have := R.pull_decreases hz; omega) _ _ rfl

  suffices (R.CanPull y ∨ (R.Base x ∧ R.Base y)) →
      S.lift good (f ≫ g) = S.lift good f ≫ S.lift good g by
    cases (good.has f).some with
    | base bx by' => exact this (.inr ⟨bx, by'⟩)
    | target h => exact this (.inl h)
    | source h => cases hx h
    | pre h k w =>
      rw [← w, assoc, S.pre, S.pre, assoc, ih _ _ k g rfl]
      have := R.pull_decreases h; omega
    | post h k w =>
      rw [← w, assoc, S.post, assoc, S.source]
      exact ih _ (by have := R.push_decreases h; omega) _ _ rfl
  intro h
  cases (good.has g).some with
  | base by' bz =>
    have bx : R.Base x := (h.resolve_left by'.1).1
    rw [S.lift_base good bx bz, S.lift_base good bx by', S.lift_base good by' bz]
    exact S.base_comp bx by' bz f g
  | target hz' => cases hz hz'
  | source hy =>
    cases h with
    | inl c => cases R.apart c hy
    | inr b => cases b.2.2 hy
  | pre c k w =>
    rw [← w, ← assoc, S.pre, ← assoc, S.target]
    exact ih _ (by have := R.pull_decreases c; omega) _ _ rfl
  | post e k w =>
    rw [← w, ← assoc, S.post, S.post, ← assoc, ih _ _ f k rfl]
    have := R.push_decreases e; omega

end LiftData

variable (R π)

def HasRules := ∀ {x y : J} (f : x ⟶ y), Nonempty (R.Rule f)

def PullCartesian (Y : J ⥤ D) : Prop := ∀ {x} (h : R.CanPull x), Cartesian π (Y.map (R.pullStep h))

def PushCocartesian (X : J ⥤ D) : Prop :=
  ∀ {x} (h : R.CanPush x), Cocartesian π (X.map (R.pushStep h))

variable {R π}
variable {X Y : J ⥤ D}

lemma hom_ext (hx : R.PushCocartesian π X) (hy : R.PullCartesian π Y)
    (a b : X ⟶ Y)
    (over : ∀ x, π.map (a.app x) = π.map (b.app x))
    (base : ∀ {x}, R.Base x → a.app x = b.app x) : a = b := by
  apply NatTrans.ext
  funext x
  induction x using R.ind with
  | base h => exact base h
  | c h ih =>
    apply (hy h).ext (over _)
    rw [← a.naturality, ← b.naturality, ih]
  | e h ih =>
    apply (hx h).ext (over _)
    rw [a.naturality, b.naturality, ih]

private lemma natural (rules : R.HasRules) (hx : R.PushCocartesian π X) (hy : R.PullCartesian π Y)
    (a : ∀ x, X.obj x ⟶ Y.obj x)
    (over : ∀ {x y : J} (f : x ⟶ y),
      π.map (X.map f) ≫ π.map (a y) = π.map (a x) ≫ π.map (Y.map f))
    (base : ∀ {x y : J}, R.Base x → R.Base y → ∀ f : x ⟶ y,
      X.map f ≫ a y = a x ≫ Y.map f)
    (c : ∀ {x} (h : R.CanPull x), X.map (R.pullStep h) ≫ a _ = a _ ≫ Y.map (R.pullStep h))
    (e : ∀ {x} (h : R.CanPush x), X.map (R.pushStep h) ≫ a _ = a _ ≫ Y.map (R.pushStep h))
    (f : x ⟶ y) : X.map f ≫ a y = a x ≫ Y.map f := by
  induction n : R.deg x + R.deg y using Nat.strong_induction_on generalizing x y with
  | h n' ih =>
    cases (rules f).some with
    | base bx by' => exact base bx by' _
    | pre h g w =>
      rw [← w, map_comp, map_comp, assoc, ih _ _ g rfl, ← assoc, c, assoc]
      have := R.pull_decreases h; omega
    | post h g w =>
      rw [← w, map_comp, map_comp, assoc, e, ← assoc, ih _ _ g rfl, assoc]
      have := R.push_decreases h; omega

    | source h =>
      apply (hx h).ext (by rw [map_comp, map_comp, over])
      rw [← assoc, ← map_comp, ← assoc, e, assoc, ← map_comp]
      exact ih _ (by have := R.push_decreases h; omega) _ rfl
    | target h =>
      apply (hy h).ext (by rw [map_comp, map_comp, over])
      rw [assoc, ← c, ← assoc, ← map_comp, assoc, ← map_comp]
      exact ih _ (by have := R.pull_decreases h; omega) _ rfl

lemma exists_hom (rules : R.HasRules) (hx : R.PushCocartesian π X) (hy : R.PullCartesian π Y)
    (d : ∀ x, π.obj (X.obj x) ⟶ π.obj (Y.obj x))
    (natural_d : ∀ {x y : J} (f : x ⟶ y),
      π.map (X.map f) ≫ d y = d x ≫ π.map (Y.map f))
    (b : ∀ {x}, R.Base x → (X.obj x ⟶ Y.obj x))
    (over_b : ∀ {x} (h : R.Base x), π.map (b h) = d x)
    (natural_b : ∀ {x y : J} (hx : R.Base x) (hy : R.Base y) (f : x ⟶ y),
      X.map f ≫ b hy = b hx ≫ Y.map f) :
    ∃ a : X ⟶ Y, (∀ x, π.map (a.app x) = d x) ∧ ∀ {x} (h : R.Base x), a.app x = b h := by
  let P x := { u : X.obj x ⟶ Y.obj x // π.map u = d x }

  have down {x} (h : R.CanPull x) (v : P (R.trg h)) :
      ∃ u : P x, X.map (R.pullStep h) ≫ v.1 = u.1 ≫ Y.map (R.pullStep h) := by
    obtain ⟨u, hu, he⟩ := (hy h (X.map _ ≫ v.1) (d x)
      (by rw [map_comp, v.2, natural_d])).exists
    exact ⟨⟨u, hu⟩, he.symm⟩
  have up {x} (h : R.CanPush x) (v : P (R.src h)) :
      ∃ u : P x, X.map (R.pushStep h) ≫ u.1 = v.1 ≫ Y.map (R.pushStep h) := by
    obtain ⟨u, hu, he⟩ := (hx h (v.1 ≫ Y.map _) (d x)
      (by rw [map_comp, v.2, natural_d])).exists
    exact ⟨⟨u, hu⟩, he⟩
  obtain ⟨a, ba, ca, ea⟩ := R.build (P := P) (fun h => ⟨b h, over_b h⟩)
    (fun h v => (down h v).choose) (fun h v => (up h v).choose)
  refine ⟨⟨fun x => (a x).1, fun _ _ => natural rules hx hy (fun x => (a x).1) ?_ ?_ ?_ ?_⟩,
      fun _ => (a _).2,
    fun h => congrArg Subtype.val (ba h)⟩
  · intros; rw [(a _).2, (a _).2, natural_d]
  · intro x y bx by' f; rw [ba bx, ba by']; exact natural_b ..
  · intro x h; rw [ca h]; exact (down h _).choose_spec
  · intro x h; rw [ea h]; exact (up h _).choose_spec

end Recursion

structure SetPresheaf (J : Type u) [Category.{v} J] where
  P : J → Type t
  pull {x y : J} : (x ⟶ y) → P y → P x
  pull_id {x} (a : P x) : pull (𝟙 _) a = a
  pull_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) (a : P z) :
    pull (f ≫ g) a = pull f (pull g a)

namespace SetPresheaf
variable (A : SetPresheaf.{v, u, t} J)

structure Elements where
  obj : J
  element : A.P obj

variable {A}

@[ext] structure Hom (x y : A.Elements) where
  un : x.obj ⟶ y.obj
  eqn : A.pull un y.element = x.element

instance : Category A.Elements where
  Hom := Hom
  id x := ⟨𝟙 _, A.pull_id x.element⟩
  comp f g := ⟨f.un ≫ g.un, by rw [A.pull_comp, g.eqn, f.eqn]⟩
  id_comp _ := Hom.ext (id_comp _)
  comp_id _ := Hom.ext (comp_id _)
  assoc _ _ _ := Hom.ext (assoc ..)

abbrev forget (A : SetPresheaf.{v, u, t} J) : A.Elements ⥤ J where
  obj := Elements.obj
  map := Hom.un

variable (A)

def InvertsPull (R : Recursion J) : Prop :=
  ∀ ⦃x⦄ (h : R.CanPull x), Function.Bijective (A.pull (R.pullStep h))

variable {A} {R : Recursion J} (m : A.InvertsPull R)

def InvertsPull.recursion : Recursion A.Elements where
  CanPull x := R.CanPull x.obj
  CanPush x := R.CanPush x.obj
  apart h := R.apart h
  trg {x} h := ⟨R.trg h, ((m h).2 x.element).choose⟩
  src {x} h := ⟨R.src h, A.pull (R.pushStep h) x.element⟩
  pullStep {x} h := ⟨R.pullStep h, ((m h).2 x.element).choose_spec⟩
  pushStep h := ⟨R.pushStep h, rfl⟩
  deg x := R.deg x.obj
  pull_decreases h := R.pull_decreases h
  push_decreases h := R.push_decreases h

lemma InvertsPull.rules (q : R.HasRules) : m.recursion.HasRules := by
  intro x y f
  cases (q f.un).some with
  | base hx hy => exact ⟨.base hx hy⟩
  | source h => exact ⟨.source h⟩
  | target h => exact ⟨.target h⟩
  | pre h g w =>
    have e : A.pull g y.element = (m.recursion.trg (x := x) h).element := by
      apply (m h).1
      rw [← A.pull_comp, w, f.eqn]
      exact (m.recursion.pullStep (x := x) h).eqn.symm
    exact ⟨.pre h ⟨g, e⟩ (Hom.ext w)⟩
  | post h g w =>
    have e : A.pull g (A.pull (R.pushStep h) y.element) = x.element := by
      rw [← A.pull_comp, w, f.eqn]
    exact ⟨.post h ⟨g, e⟩ (Hom.ext w)⟩

end SetPresheaf

end

end OAI.CategoryTheory.DG.RepLift

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace RepLift

section
variable {T : Type*} [Category* T]

inductive Recursion.PullClosure (R : Recursion T) : {x y : T} → (x ⟶ y) → Prop
  | c {x} (h : R.CanPull x) : R.PullClosure (R.pullStep h)
  | iso {x y : T} (f : x ⟶ y) [IsIso f] : R.PullClosure f
  | comp {x y z : T} {f : x ⟶ y} {g : y ⟶ z} :
    R.PullClosure f → R.PullClosure g → R.PullClosure (f ≫ g)

inductive Recursion.PushClosure (R : Recursion T) : {x y : T} → (x ⟶ y) → Prop
  | e {x} (h : R.CanPush x) : R.PushClosure (R.pushStep h)
  | iso {x y : T} (f : x ⟶ y) [IsIso f] : R.PushClosure f
  | comp {x y z : T} {f : x ⟶ y} {g : y ⟶ z} :
    R.PushClosure f → R.PushClosure g → R.PushClosure (f ≫ g)

end

variable {J : Type*} [Category* J] [HasProjections J]

/-- Projection whisker relation. -/
def ProjectsOnto {x y a b : ActiveCat J} (f : x ⟶ y) (g : a ⟶ b) : Prop :=
  ∃ (p : x.underlying ⟶ a.underlying) (q : y.underlying ⟶ b.underlying), Projects p ∧ Projects q ∧
    f.underlying ≫ q = p ≫ g.underlying

structure Recursion.RespectsProjections (R : Recursion (ActiveCat J)) : Prop where
  uniqueRules : R.UniqueRules
  base (x) : R.Base x ↔ IsEmpty (Slot x.underlying)
  inert {x} (h : R.CanPull x) : Inert (R.pullStep h).underlying
  section_e {x} (h : R.CanPush x) : ∃ r, (R.pushStep h).underlying ≫ r = 𝟙 _
  projectsOnto_c {x} (h : R.CanPull x) {a b : ActiveCat J} {g : a ⟶ b} :
    ProjectsOnto (R.pullStep h) g → R.PullClosure g
  projectsOnto_e {x} (h : R.CanPush x) {a b : ActiveCat J} {g : a ⟶ b} :
    ProjectsOnto (R.pushStep h) g → R.PushClosure g

end RepLift

end

end OAI.CategoryTheory.DG
