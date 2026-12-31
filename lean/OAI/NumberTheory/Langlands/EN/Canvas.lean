module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Canvas: commutative tensor calculus

A syntactic canvas for finite tensors in entropy geometry. We have states
on labels and two operations on them: tensor (on product labels) and
transport (along gates between labels). Often we want to present the state
on a fixed label `I` as a tensor in coordinates, then group some coordinates,
change them by gates and calculate states in them, ... Doing so literally
would involve writing down gates for all kinds of rebracketings (and a lot of
binary products, with large dependent types).

Here is a device to avoid most rebracketings. Think of `tile f x` as a canvas
with state `x` on the coordinate `f : I → A`. We impose equivalence by
gates (change `f` and push `x`). For syntax we don't care whether the
coordinate is meaningful or if `I` is even a label. All tiles are in the same
type regardless of label. Pairing coordinates and tensoring states gives an
honest **commutative monoid** operation. Thus ordinary multiplication and
`Finset.prod` can express tensor computations to be permuted with `ac_rfl`.

This syntax is faithful on actual states on a label: `x ↦ tile id x` is
injective. See `tile_eq_tile` for the general criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit}

namespace Canvas

structure Raw (G : Geo K) (I : Type*) where
  A : Lab K
  f : I → A
  x : State G A


def rel (G : Geo K) (I : Type*) : Setoid (Raw G I) where
  r u v := ∃ e : Gate u.A v.A, (∀ i, e (u.f i) = v.f i) ∧ push e u.x = v.x
  iseqv := {
    refl u := ⟨.refl _, fun _ => rfl, G.act_refl _⟩
    symm := by
      rintro u v ⟨e, h, h'⟩
      refine ⟨e.symm, fun i => by rw [← h i]; exact e.symm_apply_apply _, ?_⟩
      have he : e.trans e.symm = .refl _ := Gate.ext fun _ => e.symm_apply_apply _
      rw [← h']
      exact (G.act_trans ..).symm.trans ((congrArg (G.act · u.x) he).trans (G.act_refl _))
    trans := by
      rintro u v w ⟨e, h, h'⟩ ⟨d, k, k'⟩
      refine ⟨e.trans d, fun i => (congrArg d (h i)).trans (k i), ?_⟩
      exact (G.act_trans ..).trans ((congrArg (push d) h').trans k')
  }

end Canvas

/-- A coordinate tile with state, up to gates. -/
def Canvas (G : Geo K) (I : Type*) := Quotient (Canvas.rel G I)

variable {G : Geo K} {I : Type*} {A B : Lab K}

/-- Put a state on a coordinate in the canvas syntax. -/
def tile (f : I → A) (x : State G A) : Canvas G I :=
  Quotient.mk _ ⟨_, f, x⟩

lemma tile_eq_tile {f : I → A} {x : State G A} {g : I → B} {y : State G B} :
    tile f x = tile g y ↔ ∃ e : Gate A B, (∀ i, e (f i) = g i) ∧ push e x = y :=
  Quotient.eq


lemma tile_gen (f : I → A) (e : Gate A B) (x : State G A) :
    tile f x = tile (fun i => e (f i)) (push e x) :=
  tile_eq_tile.mpr ⟨e, fun _ => rfl, rfl⟩

lemma tile_push (f : I → B) (e : Gate A B) (x : State G A) :
    tile f (push e x) = tile (fun i => e.symm (f i)) x :=
  (tile_eq_tile.mpr ⟨e, fun _ => e.apply_symm_apply _, rfl⟩).symm

lemma tile_injective {f : I → A} (h : Function.Surjective f) :
    Function.Injective (tile (G := G) (A := A) f) := by
  intro x y hxy
  obtain ⟨e, he, he'⟩ := tile_eq_tile.mp hxy
  have : e = .refl _ := Gate.ext (h.forall.mpr he)
  subst e
  exact (G.act_refl _).symm.trans he'

@[simp] lemma tile_id_eq {x y : State G A} :
    tile id x = tile id y ↔ x = y :=
  (tile_injective Function.surjective_id).eq_iff

@[elab_as_elim, cases_eliminator]
lemma Canvas.ind {P : Canvas G I → Prop}
    (tile : ∀ A (f : I → A.carrier) (x : State G A), P (tile f x)) (c) : P c :=
  Quotient.inductionOn c fun _ => tile _ _ _

instance : Mul (Canvas G I) where
  mul := Quotient.lift₂
    (fun u v => tile (fun i => (u.f i, v.f i)) (u.x ⊗ₑ v.x)) (by
      rintro u v w z ⟨e, h, h'⟩ ⟨d, k, k'⟩
      refine tile_eq_tile.mpr ⟨e.prod d, fun i => Prod.ext (h i) (k i), ?_⟩
      rw [← h', ← k']
      exact G.act_prod ..)

instance : One (Canvas G I) where
  one := tile (fun _ => ()) (0 : State G K.unit)

lemma tile_mul (f : I → A) (x : State G A) (g : I → B) (y : State G B) :
    tile f x * tile g y = tile (fun i => (f i, g i)) (x ⊗ₑ y) := rfl

lemma tile_tens (f : I → A × B) (x : State G A) (y : State G B) :
    tile f (x ⊗ₑ y) = tile (fun i => (f i).1) x * tile (fun i => (f i).2) y := rfl

lemma tile_unit_zero : tile (fun _ : I => ()) (0 : State G K.unit) = 1 := rfl

instance : CommMonoid (Canvas G I) := by
  have h (a b : Canvas G I) : a * b = b * a := by
    cases a; cases b
    exact tile_eq_tile.mpr ⟨.swap .., fun _ => rfl, G.act_swap ..⟩
  have h1 (a : Canvas G I) : a * 1 = a := by
    cases a
    exact tile_eq_tile.mpr ⟨.prodUnit _, fun _ => rfl, G.act_unit ..⟩
  exact {
    mul_comm := h
    mul_one := h1
    one_mul := fun a => (h ..).trans (h1 a)
    mul_assoc := by
      intro a b c
      cases a; cases b; cases c
      exact tile_eq_tile.mpr ⟨.assoc .., fun _ => rfl, G.act_assoc ..⟩
  }

namespace Canvas

/-- Pull back the coordinates (no gate hypothesis needed). -/
def pre {J : Type*} (f : J → I) : Canvas G I →* Canvas G J where
  toFun := Quotient.lift
    (fun u => tile (fun j => u.f (f j)) u.x) (by
      rintro u v ⟨e, h, h'⟩
      exact tile_eq_tile.mpr ⟨e, fun _ => h _, h'⟩)
  map_one' := rfl
  map_mul' := by intro a b; cases a; cases b; rfl

@[simp] lemma pre_tile {J : Type*} (f : J → I) (g : I → A) (x : State G A) :
    pre f (tile g x) = tile (fun j => g (f j)) x := rfl

@[simp] lemma pre_id (c : Canvas G I) : pre id c = c := by cases c; rfl

lemma pre_pre {J L : Type*} (f : J → I) (g : L → J) (c : Canvas G I) :
    pre g (pre f c) = pre (fun l => f (g l)) c := by cases c; rfl

lemma pre_injective {J : Type*} {f : J → I} (hf : Function.Surjective f) :
    Function.Injective (pre (G := G) f) := by
  intro a b
  cases a
  cases b
  rw [pre_tile, pre_tile, tile_eq_tile, tile_eq_tile]
  rintro ⟨e, h, h'⟩
  exact ⟨e, hf.forall.mpr h, h'⟩

/-- Reset the state to zero; encodes just the coordinates, up to gates. -/
def shape : Canvas G I →* Canvas G I where
  toFun := Quotient.lift
    (fun u => tile u.f (0 : State G u.A)) (by
      rintro u v ⟨e, h, _⟩
      exact tile_eq_tile.mpr ⟨e, h, G.act_zero ..⟩)
  map_one' := rfl
  map_mul' := by
    intro a b; cases a; cases b
    exact congrArg (tile _) (G.prod_zero ..).symm

@[simp] lemma shape_tile (f : I → A) (x : State G A) :
    shape (tile f x) = tile f (0 : State G A) := rfl

/-- Valid syntax representing a state on L without extra factors. -/
def Valid (L : Lab K) (c : Canvas G L) : Prop :=
  shape c = tile id (0 : State G L)


variable {L : Lab K}

lemma valid_iff {c : Canvas G L} : Valid L c ↔ ∃ x : State G L, tile id x = c := by
  refine ⟨?_, by rintro ⟨x, rfl⟩; rfl⟩
  cases c with
  | tile A f x =>
    rw [Valid, shape_tile, tile_eq_tile]
    rintro ⟨e, h, _⟩
    exact ⟨push e x, (tile_eq_tile.mpr ⟨e, h, rfl⟩).symm⟩

lemma valid_tile_iff {f : L → A} {x : State G A} :
    Valid L (tile f x) ↔ ∃ e : Gate L A, ∀ l, e l = f l := by
  rw [Valid, shape_tile, eq_comm, tile_eq_tile]
  constructor
  · rintro ⟨e, h, _⟩
    exact ⟨e, h⟩
  · rintro ⟨e, h⟩
    exact ⟨e, h, G.act_zero ..⟩

lemma valid_tile_of_bijective {f : L → A} (hf : L.IsMap A f)
    (bij : Function.Bijective f) (x : State G A) : Valid L (tile f x) :=
  valid_tile_iff.mpr ⟨⟨Equiv.ofBijective _ bij, hf⟩, fun _ => rfl⟩

/-- Evaluate the syntax, defaulting to zero if not valid. -/
def eval (L : Lab K) (c : Canvas G L) : State G L := by
  classical
  exact if h : Valid L c then Classical.choose (valid_iff.mp h) else 0


lemma Valid.tile_eval {c : Canvas G L} (h : Valid L c) :
    tile id (eval L c) = c := by
  rw [eval, dite_eq_left h]
  exact Classical.choose_spec (valid_iff.mp h)

@[simp] lemma eval_tile_id (x : State G L) :
    eval L (tile id x) = x :=
  tile_id_eq.mp (Valid.tile_eval rfl)

end Canvas
end OAI.NumberTheory.Langlands.EN
