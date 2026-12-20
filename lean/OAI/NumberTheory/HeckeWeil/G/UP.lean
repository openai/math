module
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open Filter

/-!
# Ultraproduct including partial sections

Important for gates defined at ultrafilter-almost every index.
-/

variable {ι : Type*}

/-- Condition at ultrafilter-most indices. -/
structure Patch (U : Ultrafilter ι) where
  on : ι → Prop
  often : ∀ᶠ i in U, on i

variable {U : Ultrafilter ι}

instance : CoeFun (Patch U) (fun _ => ι → Prop) := ⟨Patch.on⟩

instance : Top (Patch U) := ⟨⟨fun _ => True, Eventually.of_forall fun _ => trivial⟩⟩

instance : Min (Patch U) :=
  ⟨fun p q => ⟨fun i => p i ∧ q i, p.often.and q.often⟩⟩

/-- Sections over a patch. -/
abbrev Patch.Sec (p : Patch U) (X : ι → Type*) := ∀ i, p i → X i

namespace UP

def rel (U : Ultrafilter ι) (X : ι → Type*) :
    Setoid (Σ p : Patch U, p.Sec X) where
  r a b := ∀ᶠ i in U, ∀ h k, a.2 i h = b.2 i k
  iseqv := {
    refl := fun _ => Eventually.of_forall fun _ _ _ => rfl
    symm := fun h => h.mono fun _ h _ _ => (h _ _).symm
    trans := fun {_ b _} h k =>
      (b.1.often.and (h.and k)).mono fun _ ⟨z, e, f⟩ _ _ => (e _ z).trans (f z _)
  }

end UP

/-- Ultraproduct with partial sections. -/
def UP (U : Ultrafilter ι) (X : ι → Type*) := Quotient (UP.rel U X)

namespace UP

variable {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*}

def mk (p : Patch U) (x : p.Sec X) : UP U X :=
  Quotient.mk (rel U X) ⟨p, x⟩

def all (U : Ultrafilter ι) (x : ∀ i, X i) : UP U X :=
  mk ⊤ fun i _ => x i

instance [∀ i, Nonempty (X i)] : Nonempty (UP U X) :=
  ⟨all U (fun _ => Classical.choice inferInstance)⟩

variable {p q : Patch U}

lemma mk_eq {x : p.Sec X} {y : q.Sec X} :
    mk p x = mk q y ↔ ∀ᶠ i in U, ∀ h k, x i h = y i k :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

lemma all_mk (p : Patch U) (x : ∀ i, X i) :
    all U x = mk p (fun i _ => x i) :=
  mk_eq.mpr (Eventually.of_forall fun _ _ _ => rfl)

lemma all_eq {x y : ∀ i, X i} :
    all U x = all U y ↔ ∀ᶠ i in U, x i = y i :=
  ⟨fun h => (mk_eq.mp h).mono fun _ e => e trivial trivial,
    fun h => mk_eq.mpr (h.mono fun _ e _ _ => e)⟩

@[elab_as_elim, cases_eliminator]
lemma cases {P : UP U X → Prop} (a : UP U X) (h : ∀ p x, P (mk p x)) : P a :=
  Quotient.inductionOn a (fun _ => h _ _)

@[elab_as_elim]
lemma cases₂ {P : UP U X → UP U Y → Prop} (a : UP U X) (b : UP U Y)
    (h : ∀ p x y, P (mk p x) (mk p y)) : P a b := by
  cases a; cases b; rename_i p x q y
  have ea : mk p x = mk (p ⊓ q) (fun i h => x i h.1) :=
    mk_eq.mpr (Eventually.of_forall fun _ _ _ => rfl)
  have eb : mk q y = mk (p ⊓ q) (fun i h => y i h.2) :=
    mk_eq.mpr (Eventually.of_forall fun _ _ _ => rfl)
  rw [ea, eb]
  exact h ..

lemma all_surjective [∀ i, Nonempty (X i)] :
    Function.Surjective (all U : _ → UP U X) := by
  classical
  intro a; cases a; rename_i p x
  refine ⟨fun i => if h : p i then x i h else Classical.choice inferInstance, ?_⟩
  exact mk_eq.mpr (Eventually.of_forall fun _ _ h => dite_eq_left h)

lemma mk_surjective [∀ i, Nonempty (X i)] (p : Patch U) :
    Function.Surjective (mk p : _ → UP U X) := by
  intro a
  obtain ⟨x, rfl⟩ := all_surjective a
  exact ⟨_, (all_mk p x).symm⟩

instance [∀ i, Subsingleton (X i)] : Subsingleton (UP U X) where
  allEq a b := by
    cases a; cases b
    exact mk_eq.mpr (Eventually.of_forall fun _ _ _ => Subsingleton.elim ..)

def map (f : ∀ i, X i → Y i) : UP U X → UP U Y :=
  Quotient.lift
    (fun a => mk a.1 fun i h => f i (a.2 i h))
    (fun _ _ h => mk_eq.mpr ((show ∀ᶠ _ in (U : Filter ι), _ from h).mono
      (fun i e _ _ => congrArg (f i) (e ..))))

@[simp] lemma map_mk (f : ∀ i, X i → Y i) (p : Patch U) (x : p.Sec X) :
    map f (mk p x) = mk p (fun i h => f i (x i h)) := rfl

@[simp] lemma map_all (f : ∀ i, X i → Y i) (x : ∀ i, X i) :
    map f (all U x) = all U (fun i => f i (x i)) := rfl

def map₂ (f : ∀ i, X i → Y i → Z i) : UP U X → UP U Y → UP U Z :=
  Quotient.lift₂
    (fun a b => mk (a.1 ⊓ b.1) fun i h => f i (a.2 i h.1) (b.2 i h.2))
    (by
      intro a b a' b' h k
      refine mk_eq.mpr ?_
      change ∀ᶠ i in (U : Filter ι), _ at h k
      filter_upwards [h, k] with i hi ki
      intro s t
      rw [hi _ t.1, ki _ t.2])

@[simp] lemma map₂_mk (f : ∀ i, X i → Y i → Z i) (p : Patch U)
    (x : p.Sec X) (y : p.Sec Y) :
    map₂ f (mk p x) (mk p y) = mk p (fun i h => f i (x i h) (y i h)) := by
  change mk (p ⊓ p) _ = _
  exact mk_eq.mpr (Eventually.of_forall fun _ _ _ => rfl)

@[simp] lemma map₂_all (f : ∀ i, X i → Y i → Z i) (x : ∀ i, X i) (y : ∀ i, Y i) :
    map₂ f (all U x) (all U y) = all U (fun i => f i (x i) (y i)) :=
  map₂_mk ..

/-- Ultraproduct commutes with a fixed finite product. -/
def project {J : Type*} (a : UP U (fun i => J → X i)) : J → UP U X :=
  fun j => map (fun _ x => x j) a

lemma project_mk {J : Type*} (p : Patch U) (x : ∀ i, p i → J → X i) :
    project (mk p x) = fun j => mk p (fun i h => x i h j) := rfl

variable {J : Type*} [Finite J]

lemma project_bijective :
    Function.Bijective (project : UP U (fun i => J → X i) → _) := by
  constructor
  · intro a b
    cases a; cases b
    rename_i p x q y
    rw [project_mk, project_mk, funext_iff]
    simp only [mk_eq]
    intro h
    filter_upwards [eventually_all.mpr h] with i hi
    intro s t
    funext j
    exact hi j s t
  · intro g
    have mkable (a : UP U X) : ∃ p x, mk p x = a := by cases a; exact ⟨_, _, rfl⟩
    choose p x h using fun j => mkable (g j)
    let q : Patch U := ⟨fun i => ∀ j, p j i, eventually_all.mpr fun j => (p j).often⟩
    refine ⟨mk q (fun i h j => x j i (h j)), ?_⟩
    rw [project_mk]
    funext j
    rw [← h j]
    exact mk_eq.mpr (Eventually.of_forall fun _ _ _ => rfl)

def collect : (J → UP U X) → UP U (fun i => J → X i) :=
  (Equiv.ofBijective project project_bijective).symm

@[simp] lemma collect_mk (p : Patch U) (x : J → p.Sec X) :
    collect (fun j => mk p (x j)) = mk p (fun i h j => x j i h) :=
  (Equiv.symm_apply_eq _).mpr rfl

lemma exists_batch (g : J → UP U X) :
    ∃ (p : Patch U) (x : J → p.Sec X), g = fun j => mk p (x j) := by
  obtain ⟨z, rfl⟩ := project_bijective.2 g
  cases z
  rename_i p x
  exact ⟨p, fun j i h => x i h j, rfl⟩

end OAI.NumberTheory.HeckeWeil.G.UP
