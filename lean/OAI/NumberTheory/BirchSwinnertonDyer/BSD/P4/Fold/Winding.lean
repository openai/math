module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Folds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.FastPair

/-!
# The winding of a static paired complex

With bounded-depth propagation a static pair can have an analytic
fold on a level. We formulate the correspondence in terms of the
`Folds` relation of the parity estimates, including a version for
perturbations that certifies they are Fast after folding. Then
`Winding` adds ThinLanes on depth lanes and FastPair on the fold.

All at one speed; we will only change speed for the rectangle comparison
and not for the graph or shear calculations.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Fold
open Depth P3.Paired P3.Vol P3.Dyad

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
  {X Y Z : ℤ → PropCat (Ban 𝕜 P)} {s t : Speed} {k l : Offset}

variable (X Y s k) in
def Fleeting (f : ∀ n, X n ⟶ Y (k.l n)) : Prop :=
  ∃ g, Folds X Y s s k f g ∧ ∀ i, Fast (g i)

namespace Fleeting

variable {f f' : ∀ n, X n ⟶ Y (k.l n)}

lemma foldable (h : Fleeting X Y s k f) : Foldable X Y s s k f :=
  h.choose_spec.1.foldable

lemma fast (h : Fleeting X Y s k f)
    {g : ∀ i, stacked X i ⟶ stacked Y (k.p i)}
    (hg : Folds X Y s s k f g) (i) : Fast (g i) := by
  rw [← hg.folded_eq, h.choose_spec.1.folded_eq]
  exact h.choose_spec.2 i

lemma of_finite_source (h : Foldable X Y s s k f)
    (hx : ∀ i, (stacked X i).Finite) :
    Fleeting X Y s k f :=
  ⟨_, h, fun i => .finite_source (hx i)⟩

lemma congr (h : Fleeting X Y s k f) (e : ∀ n, f n = f' n) :
    Fleeting X Y s k f' := funext e ▸ h

lemma cast (h : Fleeting X Y s k f) (e : k = l) :
    Fleeting X Y s l (fun n => f n ≫ eqToHom (by rw [e])) := by
  subst l; simpa

lemma zero (X Y : ℤ → PropCat (Ban 𝕜 P)) (s : Speed) (k : Offset) :
    Fleeting X Y s k (fun _ => 0) :=
  ⟨_, .zero .., fun _ => .zero⟩

lemma add (h : Fleeting X Y s k f) (h' : Fleeting X Y s k f') :
    Fleeting X Y s k (fun n => f n + f' n) :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'
  ⟨_, a.add c, fun _ => (b _).add (d _)⟩

lemma neg (h : Fleeting X Y s k f) : Fleeting X Y s k (fun n => -f n) :=
  let ⟨_, a, b⟩ := h
  ⟨_, a.neg, fun _ => (b _).neg⟩

lemma sub (h : Fleeting X Y s k f) (h' : Fleeting X Y s k f') :
    Fleeting X Y s k (fun n => f n - f' n) :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'
  ⟨_, a.sub c, fun _ => (b _).sub (d _)⟩

lemma comp {m : ∀ n, Y n ⟶ Z (l.l n)} (h : Fleeting X Y s k f)
    (h' : Foldable Y Z s s l m) :
    Fleeting X Z s (k.trans l) (fun n => f n ≫ m _) :=
  let ⟨_, a, b⟩ := h
  ⟨_, a.comp h', fun _ => (b _).comp_right _⟩

lemma pre {m : ∀ n, Y n ⟶ Z (l.l n)} (h : Fleeting Y Z s l m)
    (h' : Foldable X Y s s k f) :
    Fleeting X Z s (k.trans l) (fun n => f n ≫ m _) :=
  let ⟨_, a, b⟩ := h
  ⟨_, h'.comp a, fun _ => (b _).comp_left _⟩

end Fleeting

lemma Folds.transfer_zero
    {f : ∀ n, X n ⟶ Y (k.l n)} {g : ∀ i, stacked X i ⟶ stacked Y (k.p i)}
    (h : Folds X Y s t k f g) (e : ∀ n, f n = 0) (i) :
    g i = 0 :=
  h.transfer (.zero ..) e i

def Wraps (s : Speed) (x : Blocks X) (a : Blocks (stacked X)) : Prop :=
  ∀ t, Folds X X s s (.tag t) (x.get t) (a.get t)

namespace Wraps

variable {x x' : Blocks X} {co co' : Blocks (stacked X)}

lemma unique (h : Wraps s x co) (h' : Wraps s x co') : co = co' :=
  Blocks.get_ext fun t => (h t).transfer (h' t) fun _ => rfl

lemma zero (X : ℤ → PropCat (Ban 𝕜 P)) (s : Speed) :
    Wraps (X := X) s 0 0 := by
  rintro (_|_|_|_) <;> exact .zero ..

lemma basic (X : ℤ → PropCat (Ban 𝕜 P)) (s : Speed) :
    Wraps s (.basic X) (.basic _) := by
  rintro (_|_|_|_)
  · exact .zero ..
  · exact .zero ..
  · exact .zero ..
  · exact .id ..

lemma add (h : Wraps s x co) (h' : Wraps s x' co') :
    Wraps s (x + x') (co + co') := fun t =>
  ((h t).add (h' t)).congr (fun _ => by cases t <;> rfl) (fun _ => by cases t <;> rfl)

lemma sub (h : Wraps s x co) (h' : Wraps s x' co') :
    Wraps s (x - x') (co - co') := fun t =>
  ((h t).sub (h' t)).congr (fun _ => by cases t <;> rfl) (fun _ => by cases t <;> rfl)

lemma inter {y : Blocks Y} {b : Blocks (stacked Y)}
    {f : ∀ n, X n ⟶ Y n} {g : ∀ i, stacked X i ⟶ stacked Y i}
    (h : Wraps s x co) (h' : Wraps t y b) (hf : Folds X Y s t .id f g)
    (hi : Inter x y f) : Inter co b g :=
  .of_get fun w => (hf.comp (h' w)).transfer ((h w).comp hf) (hi.get w)

lemma a (h : Wraps s x co) : Folds X X s s .suc x.a co.a := h .a
lemma b (h : Wraps s x co) : Folds X X s s (.trans .suc .suc) x.b co.b := h .b
lemma c (h : Wraps s x co) : Folds X X s s .suc x.c co.c := h .c
lemma p (h : Wraps s x co) : Folds X X s s .id x.p co.p := h .p

lemma isDiff (h : Wraps s x co) (hx : IsDiff x) : IsDiff co where
  aa := ((h.a.comp h.a).add (h.b.comp h.p)).transfer_zero hx.aa
  ab := ((h.a.comp h.b).add (h.b.comp h.c)).transfer_zero hx.ab
  pa := ((h.p.comp h.a).add (h.c.comp h.p)).transfer_zero hx.pa
  pb := ((h.p.comp h.b).add (h.c.comp h.c)).transfer_zero hx.pb

lemma of_foldable (h : ∀ w, Foldable X X s s (.tag w) (x.get w)) :
    ∃ co, Wraps s x co :=
  ⟨.of (fun w => folded X X s s (.tag w) (x.get w)), fun w =>
    (h w).congr (fun _ => rfl) (fun _ => by cases w <;> rfl)⟩

end Wraps

/-- Analytic fold of a sparse pair, with a fast deviation on the fold. -/
structure Winding (x : Pair (PropCat (Ban 𝕜 P)) ℤ) (s : Speed) where
  blocks : Blocks (stacked x.R)
  sparse : Sparse x.R
  wraps : Wraps s x.blocks blocks
  fast : ∀ t i, Fast ((blocks - .basic _).get t i)

namespace Winding

variable {x : Pair (PropCat (Ban 𝕜 P)) ℤ} (w : Winding x s)

@[instance_reducible]
def pair : Pair (Ban 𝕜 P) (ZMod 2) :=
  ⟨_, w.blocks, w.wraps.isDiff x.isDiff⟩

lemma fastPair : FastPair w.pair := w.fast

instance : Subsingleton (Winding x s) where
  allEq
    | ⟨_, _, h, _⟩, ⟨_, _, h', _⟩ => by cases h.unique h'; rfl

lemma of_fleeting (hx : Sparse x.R)
    (h : ∀ t, Fleeting x.R x.R s (.tag t) ((x.blocks - .basic _).get t)) :
    Nonempty (Winding x s) := by
  obtain ⟨a, ha⟩ := Wraps.of_foldable fun t => (h t).foldable
  refine ⟨a + .basic _, hx, ?_, ?_⟩
  · simpa using ha.add (.basic _ _)
  · simpa using fun t => (h t).fast (ha t)

lemma fleeting (w : Winding x s) (t) :
    Fleeting x.R x.R s (.tag t) ((x.blocks - .basic _).get t) :=
  ⟨_, w.wraps.sub (.basic _ _) t, w.fast t⟩

end Winding

end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer
