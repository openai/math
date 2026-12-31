module

public import OAI.NumberTheory.Langlands.HorizontalCategory

/-!
# Tracking horizontal arrows (P7)

The category of families of horizontal arrows with a uniformity
requirement on graphs (window by window). Closed under composition,
addition, inversion. We will use this for path-internal families.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Windows

open scoped Ac

variable {C : Ac.{0}} {S : Scene C} (W : S.Windows) {X Y : C}

/-- Uniformity of predicate families. -/
structure Tracks (M : Type) where
  Good (h : ℝ) {X : C} : (M → Sb (W.dual h X)) → Prop
  fixed (h) {X : C} (u : Sb (W.dual h X)) : Good h (fun _ => u)
  inf (h) {X : C} {u v : M → Sb (W.dual h X)} :
    Good h u → Good h v → Good h (fun p => u p ⊓ v p)
  sup (h) {X : C} {u v : M → Sb (W.dual h X)} :
    Good h u → Good h v → Good h (fun p => u p ⊔ v p)
  prod_iff (h) {X Y : C} (u : M → Sb (W.dual h X)) (v : M → Sb (W.dual h Y)) :
    Good h (fun p => (W.dual h).prodSb (u p) (v p)) ↔ Good h u ∧ Good h v

namespace Tracks

variable {W} {M : Type} (T : W.Tracks M)

def gp (h : ℝ) : GP (fun _ : M => W.dual h) where
  Good := T.Good h
  bot _ := T.fixed h _
  top _ := T.fixed h _
  inf := T.inf h
  sup := T.sup h
  prod_iff := T.prod_iff h
  graph _ := T.fixed h _

section
variable {X Y Z : W.HC}

def Arrow (f : M → Mor X Y) : Prop :=
  ∀ h, (T.gp h).Arrow (X := W.row X) (Y := W.row Y) fun p => (W.eval h).map (f p)

theorem arrow_fixed (f : Mor X Y) : T.Arrow (fun _ => f) := fun h => T.fixed h _

variable {T}

theorem Arrow.seq {f : M → Mor X Y} {g : M → Mor Y Z}
    (hf : T.Arrow f) (hg : T.Arrow g) : T.Arrow (fun p => f p ≫ₐ g p) := by
  intro h
  simp only [AF.map_seq]
  exact (T.gp h).seq (hf h) (hg h)

theorem Arrow.add {f g : M → Mor X Y}
    (hf : T.Arrow f) (hg : T.Arrow g) : T.Arrow (fun p => f p + g p) := by
  intro h
  simp only [AF.map_add]
  exact (T.gp h).add (hf h) (hg h)

theorem Arrow.neg {f : M → Mor X Y} (hf : T.Arrow f) : T.Arrow (fun p => -f p) := by
  intro h
  simp only [AF.map_neg]
  exact (T.gp h).neg (hf h)

theorem arrow_inv (e : M → IsoA X Y) (he : T.Arrow (fun p => (e p).hom)) :
    T.Arrow (fun p => (e p).inv) :=
  fun h => (T.gp h).inv (fun p => (W.eval h).iso (e p)) (he h)

end

theorem arrow_iff (f : M → Mor (W.inc X) (W.inc Y)) :
    T.Arrow f ↔
      ∀ h, T.Good h (X := bip X Y) (fun p => (W.dual h).graphSb ((W.eval h).map (f p))) :=
  .rfl

def arrows (X Y : W.HC) : AddSubgroup (M → Mor X Y) where
  carrier := {f | T.Arrow f}
  zero_mem' := T.arrow_fixed 0
  add_mem' := Arrow.add
  neg_mem' := Arrow.neg

def data : Serre.Data W.HC where
  Hom X Y := T.arrows X Y
  seq f g := ⟨_, Arrow.seq f.property g.property⟩
  map f := ⟨_, T.arrow_fixed f⟩
  map_seq _ _ := rfl
  map_add _ _ := rfl
  id_seq f := Subtype.ext (funext fun p => Mor.aid_seq (f.1 p))
  seq_id f := Subtype.ext (funext fun p => Mor.seq_aid (f.1 p))
  seq_assoc f g k := Subtype.ext (funext fun p => Mor.seq_assoc (f.1 p) (g.1 p) (k.1 p))
  add_seq f g k := Subtype.ext (funext fun p => Mor.add_seq (f.1 p) (g.1 p) (k.1 p))
  seq_add f g k := Subtype.ext (funext fun p => Mor.seq_add (f.1 p) (g.1 p) (k.1 p))

/-- Category of tracked arrows. -/
@[implicit_reducible] def cat : Ac := T.data.boxed

@[implicit_reducible] def const : AF W.HC T.cat := T.data.box

@[implicit_reducible] def base (X : T.cat) : W.HC := T.data.unbox X

@[simp] theorem base_const (X : W.HC) : T.base (T.const X) = X := rfl
@[simp] theorem const_base (X : T.cat) : T.const (T.base X) = X := rfl

/-- Evaluation at a path. -/
@[implicit_reducible] def path (p : M) : AF T.cat W.HC where
  obj := T.base
  map f := f.1 p
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem path_const (p : M) (X : W.HC) : T.path p (T.const X) = X := rfl

@[simp] theorem path_map_const (p : M) {X Y : W.HC} (f : Mor X Y) :
    (T.path p).map (T.const.map f) = f := rfl

theorem arrow {X Y : T.cat} (f : Mor X Y) :
    T.Arrow (X := T.base X) (Y := T.base Y) fun p => (T.path p).map f := f.2

def mkMor {X Y : W.HC} (f : M → Mor X Y) (hf : T.Arrow f) :
    Mor (T.const X) (T.const Y) :=
  ⟨f, hf⟩

@[simp] theorem path_map_mkMor (p : M) {X Y : W.HC} (f : M → Mor X Y) (hf : T.Arrow f) :
    (T.path p).map (T.mkMor f hf) = f p := rfl

theorem mor_ext {X Y : T.cat} {f g : Mor X Y}
    (h : ∀ p, (T.path p).map f = (T.path p).map g) : f = g :=
  Subtype.ext (funext h)

theorem reflects {X Y : T.cat} (f : Mor X Y)
    (h : ∀ p, ((T.path p).map f).IsIso) : f.IsIso := by
  let e (p : M) : IsoA (T.base X) (T.base Y) := (h p).iso
  let g := T.mkMor _ (arrow_inv e (T.arrow f))
  refine ⟨g, T.mor_ext (fun p => ?_), T.mor_ext (fun p => ?_)⟩
  · exact (e p).hom_inv
  · exact (e p).inv_hom

variable (h : ℝ) (f : Mor (T.const (W.inc X)) (T.const (W.inc Y)))

theorem good_graph :
    T.Good h (X := bip X Y) fun p =>
      (W.dual h).graphSb ((W.eval h).map ((T.path p).map f)) :=
  T.arrow f h

theorem good_range :
    T.Good h (X := Y) fun p => ((W.eval h).map ((T.path p).map f)).range :=
  (T.gp h).range (T.arrow f h)

theorem good_ker :
    T.Good h (X := X) fun p => ((W.eval h).map ((T.path p).map f)).ker :=
  (T.gp h).ker (T.arrow f h)

theorem good_push {u} (hu : T.Good h (X := X) u) :
    T.Good h (X := Y) fun p => ((W.eval h).map ((T.path p).map f)).push (u p) :=
  (T.gp h).push (T.arrow f h) hu

theorem good_pull {u} (hu : T.Good h (X := Y) u) :
    T.Good h (X := X) fun p => ((W.eval h).map ((T.path p).map f)).pull (u p) :=
  (T.gp h).pull (T.arrow f h) hu

end Tracks
end OAI.NumberTheory.Langlands.Arrows.Scene.Windows
