module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Itinerary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Advance

/-!
# Padding advances on steps

The resolution of changing-center clocks in moment estimates is relative
to a positive width with tame reciprocal. We may widen a changing
step on the upper side to have width at least 1/2. Rope-word bounds continue to have
constant (in arity) upper delays since the number of changes is bounded.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open P3.Stars

variable {ι M : Type} [DecidableEq ι]
    {p : Aster ι Unit → Prop} {W : M → Window}

namespace Pond.Step

variable {a b : Slice.Test p}

def upper (e : Step p W a b) : ℝ :=
  if a.center = b.center then 0 else max e.hi (e.lo + 1/2)

lemma upper_move (e : Step p W a b) (h : a.center ≠ b.center) : e.upper = max e.hi (e.lo + 1/2) :=
  _root_.ite_eq_right h

lemma upper_same (e : Step p W a b) (h : a.center = b.center) : e.upper = 0 :=
  _root_.ite_eq_left h

lemma hi_le_upper (e : Step p W a b) : e.hi ≤ e.upper := by
  unfold upper
  split
  · rename_i h; exact (e.hi_same h).le
  · exact le_max_left ..

lemma lo_le_upper (e : Step p W a b) : e.lo ≤ e.upper :=
  e.lo_le_hi.trans e.hi_le_upper

@[simp] lemma rename_upper {κ : Type} [DecidableEq κ] {q : Aster κ Unit → Prop}
    (R : Renaming p q) (e : Step p W a b) :
    (e.rename R).upper = e.upper := by simp [upper]

@[simp] lemma restrict_upper {q : Aster ι Unit → Prop}
    (R : p ≤ q) (e : Step p W a b) :
    (e.restrict R).upper = e.upper := rfl

@[simp] lemma relabel_upper {N : Type} (s : N → M) (e : Step p (W ∘ s) a b) :
    (e.relabel s).upper = e.upper := rfl

end Pond.Step

lemma Pond.fixed_bounds {x y : Slice.Test p} (w : Word (Pond.Step p W) x y)
    (h : w.All (fun {x y} _ => x.center = y.center)) :
    w.Bounds Step.lo Step.upper w.length 0 0 0 :=
  Word.fixed_bounds (h.imp fun e he => ⟨e.lo_same he, e.upper_same he⟩)

namespace Rope

variable {P : Config} {a b : Test P}

def Step.upper (e : Step P a b) : ℝ :=
  if a.center = b.center then 0 else max e.hi (e.lo + 1/2)

lemma Step.upper_same (e : Step P a b) (h : a.center = b.center) : e.upper = 0 :=
  _root_.ite_eq_left h

lemma Step.upper_le (e : Step P a b) : e.upper ≤ e.hi + e.changes := by
  unfold upper changes
  split
  · rename_i h; simp [e.hi_eq_zero h]
  · exact max_le (by push_cast; linarith) (by push_cast; linarith [e.lo_le_hi])

lemma Step.lo_le_upper (e : Step P a b) : e.lo ≤ e.upper := by
  unfold upper
  split
  · rename_i h; exact (e.lo_eq_zero h).le
  · exact e.lo_le_hi.trans (le_max_left ..)

private lemma weight_upper (w : Word (Step P) a b) :
    w.weight Step.upper ≤ w.weight Step.hi + w.weight Step.changes := by
  induction w with
  | nil => simp
  | snoc w e ih =>
    simp only [Word.weight,Nat.cast_add]
    exact (add_le_add ih e.upper_le).trans (add_add_add_comm ..).le

private lemma weight_neg (w : Word (Step P) a b) (h : w.All (fun e => -0.1 ≤ e.lo)) :
    w.weight (fun e => max (-e.lo) 0) ≤ w.weight Step.slow := by
  induction w with
  | nil => simp
  | snoc w e ih =>
    simp only [Word.weight, Nat.cast_add]
    exact add_le_add (ih h.1) (max_le (by linarith [e.lo_add_slow_nonneg h.2]) (by positivity))

variable {S S' : Set Window} {l N k : ℕ} {d D : ℝ}

lemma GoodWord.bounds {w : Word (Step P) a b} (h : GoodWord S l N k d D w) :
    w.Bounds Step.lo Step.upper l k d (D+(D+4.1*k)/4) where
  length := h.length
  neg := (weight_neg w h.stable_lo).trans (Nat.cast_le.mpr h.slow)
  lo := h.lo
  hi := (weight_upper _).trans (add_le_add h.hi (by linarith [h.changes_bound]))

lemma GoodExpr.bounds {w : Expr (Step P) a b} (h : GoodExpr S l N k d D w) :
    w.Bounds Step.lo Step.upper l k d (D+(D+4.1*k)/4) :=
  ⟨h.card,h.all.imp fun _ => GoodWord.bounds⟩

namespace Bridge

variable {R : Renaming (short P) p} {B : Bridge P R W}

/-- Word estimates transferring a Rope step. -/
structure Passage {a b : Test P} (s : Set Window) (n : ℕ) (e : Step P a b)
    (w : Word (Pond.Step p W) (a.rename R) (b.rename R)) : Prop where
  bounds : w.Bounds Pond.Step.lo Pond.Step.upper 4 (max (-e.lo) 0) e.lo e.upper
  simple : w.All Pond.Step.Simple
  windows : w.On (fun x => x.ColoredBy s)
  card : w.On (fun x => x.face.card ≤ n + 1)

lemma Short.passage {w : Word (Pond.Step p W) (a.rename R) (b.rename R)}
    (h : Short S (a.face.card + 1) w)
    (e : Step P a b) (hc : a.center = b.center)
    (ha : a.face.card ≤ N) :
    Passage S N e w where
  bounds := by
    rw [e.lo_eq_zero hc, e.upper_same hc, neg_zero, max_self]
    exact (Pond.fixed_bounds _ h.center).weaken h.length le_rfl le_rfl le_rfl
  simple := h.simple
  windows := h.windows
  card := h.card.imp fun _ hx => hx.trans (Nat.succ_le_succ ha)

private lemma passage_rename (e : Step P a b)
    (e' : Pond.Step (short P) W a b) (h : e'.Simple)
    (ha : a.ColoredBy S) (hb : b.ColoredBy S)
    (na : a.face.card ≤ N) (nb : b.face.card ≤ N) :
    Passage S N e (.single (e'.rename R)) where
  bounds := by
    have hw := Word.Bounds.single (E := Pond.Step p W)
      (low := Pond.Step.lo) (high := Pond.Step.upper) (e'.rename R)
    rw [Pond.Step.rename_lo, Pond.Step.rename_upper] at hw
    exact hw.weaken (by decide) le_rfl le_rfl le_rfl
  simple := (Word.all_single ..).mpr (h.rename R)
  windows := (Word.on_single ..).mpr ⟨ha.rename R,hb.rename R⟩
  card := by simpa using And.intro (Nat.le_succ_of_le na) (Nat.le_succ_of_le nb)

lemma ShortOn.passage (h : B.ShortOn S S')
    (e : Step P a b) (hs : e.Simple)
    (ha : a.ColoredBy S) (hb : b.ColoredBy S)
    (na : a.face.card ≤ N) (nb : b.face.card ≤ N) :
    Passage S' N e (B.word e) := by
  cases e with
  | direct _ g => exact (h.direct g hb ha).passage _ g.center na
  | branch _ _ _ g => exact (h.branch g hb ha).passage _ g.center na
  | arr =>
    exact passage_rename _ _ (Pond.Step.simple_arr _) (ha.mono h.sub) (hb.mono h.sub) na nb
  | cut =>
    exact passage_rename _ _ hs (ha.mono h.sub) (hb.mono h.sub) na nb
  | inv _ g =>
    refine passage_rename _ _ ?_ (ha.mono h.sub) (hb.mono h.sub) na nb
    rw [Pond.Step.simple_inv,g.face]
    exact hs

end Bridge
end Rope

end BSD.P4

namespace BSD.P3.Stars.Window.Control

lemma of_palette {I : Type*} {u : I → ℝ} {f : I → Window}
    {S : Set Window} (hS : S.Finite) (h : ∀ i, f i ∈ S) :
    Control u f := by
  induction S, hS using Set.Finite.induction_on generalizing I with
  | empty => exact (zero u).congr fun i => (h i).elim
  | @insert w S _ _ ih =>
    apply split (fun i => f i = w)
    · exact (const _ w).congr fun i => i.property.symm
    · exact ih fun i => (h i.val).resolve_left i.property

end BSD.P3.Stars.Window.Control

namespace BSD.P4

open P3.Stars _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u v : I → ℝ}
variable {ι : Type} {p : I → Aster ι Unit → Prop} {M : I → Type}
    {W : ∀ i, M i → Window}

lemma Slice.Test.Control.of_colored {x : ∀ i, Test (p i)}
    {S : Set Window} (hS : S.Finite) (h : ∀ i, (x i).ColoredBy S)
    {N : I → ℕ} (hN : Poly u (fun i => N i)) (hn : ∀ i, (x i).face.card ≤ N i) :
    Control u v x :=
  of_leaf
    (hN.of_le' fun i => by rw [Nat.abs_cast]; exact_mod_cast hn i)
    (.of_palette hS (fun z => h z.1 _ z.2.property))

lemma Pond.Step.lin_upper [DecidableEq ι] {a b : ∀ i, Slice.Test (p i)}
    (e : ∀ i, Step (p i) (W i) (a i) (b i)) (hb : Slice.Test.Control u v b) :
    Lin v (fun i => (e i).upper) :=
  (Lin.const v 0).ite _ ((lin_range e hb).2.max ((lin_range e hb).1.add (.const ..)))

lemma Rope.Step.lin_range {P : I → Rope.Config} {a b : ∀ i, Rope.Test (P i)}
    (e : ∀ i, Step (P i) (a i) (b i)) (hb : Slice.Test.Control u v b) :
    Lin v (fun i => (e i).lo) ∧ Lin v (fun i => (e i).hi) ∧ Lin v (fun i => (e i).upper) :=
  let e' i := Pond.ropeStep (W := fun _ : Unit => (P i).F) () rfl (e i)
  ⟨(Pond.Step.lin_range e' hb).1, (Pond.Step.lin_range e' hb).2,
    Pond.Step.lin_upper e' hb⟩

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
