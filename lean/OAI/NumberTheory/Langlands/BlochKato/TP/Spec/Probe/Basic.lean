module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Expr
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Probes and quiet fibers

Internal language for both passes of the packet-algebra construction.

Input is a ring (can think of a term model) with interpretations of the letters and cuts,
a palette of priced variable sorts (just subsets of the ring), and a notion of quiet
(interpreting radial confinement at zero).
A probe is a tuple of variables subject to further conditions (retaining the zero tuple).
It has a set of solutions. Each term induces a ring-valued function of solutions.
Arrows are tuples of term functions inducing maps between solution sets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe

structure Palette (T K A : Type) [CommRing A] where
  cut : ℝ → A → A
  atom : T → A
  domain : K → Set A
  price : K → ℝ
  quiet : A → Prop
  zero_mem : ∀ k, 0 ∈ domain k
  nonneg : ∀ k, 0 ≤ price k
  quiet_zero : quiet 0
  quiet_eval : ∀ {σ : Type} (p : Term T σ) (x : σ → A),
    (∀ i, quiet (x i)) → quiet (p.eval cut atom x)

/-- Index finite tuples in a small type, with concatenation. -/
inductive Shape
  | none
  | one
  | pair (l r : Shape)

def Shape.index : Shape → Type
  | none => Empty
  | one => Unit
  | pair l r => l.index ⊕ r.index

instance Shape.fintype : (s : Shape) → Fintype s.index
  | .none => inferInstanceAs (Fintype Empty)
  | .one => inferInstanceAs (Fintype Unit)
  | .pair l r =>
    letI := Shape.fintype l
    letI := Shape.fintype r
    inferInstanceAs (Fintype (_ ⊕ _))

variable {T K A : Type} [CommRing A] {P : Palette T K A}

def Palette.Tested (P : Palette T K A) : Prop :=
  ∀ (s t : Shape) (u : s.index → K) (v : t.index → K)
    (ps : t.index → Term T s.index),
  (∑ j, P.price (v j)) < ∑ i, P.price (u i) →
    ∃ x : s.index → A,
      (∀ i, x i ∈ P.domain (u i)) ∧
      (¬ ∀ i, P.quiet (x i)) ∧
      ∀ j, (ps j).eval P.cut P.atom x ∈ P.domain (v j) →
        P.quiet ((ps j).eval P.cut P.atom x)

structure Obj (P : Palette T K A) where
  shape : Shape
  tag : shape.index → K
  ok : Set (shape.index → A)
  mem : ∀ x ∈ ok, ∀ i, x i ∈ P.domain (tag i)
  zero : (0 : shape.index → A) ∈ ok

namespace Obj

abbrev Sol (U : Obj P) := ↥U.ok

def price (U : Obj P) := ∑ i, P.price (U.tag i)
def Free (U : Obj P) := ∀ x, (∀ i, x i ∈ P.domain (U.tag i)) → x ∈ U.ok
def quiet (U : Obj P) (x : U.Sol) := ∀ i, P.quiet (x.val i)

def empty (P : Palette T K A) : Obj P where
  shape := .none
  tag := Empty.elim
  ok := Set.univ
  mem _ _ i := Empty.elim i
  zero := Set.mem_univ _

def one (P : Palette T K A) (k : K) : Obj P where
  shape := .one
  tag _ := k
  ok := {x | ∀ i, x i ∈ P.domain k}
  mem _ h := h
  zero _ := P.zero_mem k

end Obj

def Obj.prod (U V : Obj P) : Obj P where
  shape := .pair U.shape V.shape
  tag := Sum.elim U.tag V.tag
  ok := {x | x ∘ Sum.inl ∈ U.ok ∧ x ∘ Sum.inr ∈ V.ok}
  mem := by
    intro x hx i
    cases i with
    | inl i => exact U.mem _ hx.1 i
    | inr i => exact V.mem _ hx.2 i
  zero := ⟨U.zero, V.zero⟩

def Obs (U : Obj P) (z : U.Sol → A) : Prop :=
  ∃ t : Term T U.shape.index, ∀ x, t.eval P.cut P.atom x.val = z x

variable {U V W : Obj P}

theorem obs_var (U : Obj P) (i) : Obs U (fun x => x.val i) :=
  ⟨.var i, fun _ => by simp⟩

structure Ar (U V : Obj P) where
  fn : U.Sol → V.Sol
  obs : ∀ i, Obs U (fun x => (fn x).val i)

theorem Ar.quiet (f : Ar U V) {x} (h : U.quiet x) : V.quiet (f.fn x) := by
  intro i
  obtain ⟨t, ht⟩ := f.obs i
  dsimp only at ht
  rw [← ht]
  exact P.quiet_eval _ _ h

theorem obs_int (n : ℤ) : Obs U (fun _ => n) := ⟨.int n, fun _ => by simp⟩
theorem obs_atom (a : T) : Obs U (fun _ => P.atom a) := ⟨.atom a, fun _ => by simp⟩

theorem Obs.add {z w : U.Sol → A} (hz : Obs U z) (hw : Obs U w) :
    Obs U (fun x => z x + w x) := by
  obtain ⟨tz, hz⟩ := hz; obtain ⟨tw, hw⟩ := hw
  exact ⟨.add tz tw, fun x => by simp [hz, hw]⟩

theorem Obs.mul {z w : U.Sol → A} (hz : Obs U z) (hw : Obs U w) :
    Obs U (fun x => z x * w x) := by
  obtain ⟨tz, hz⟩ := hz; obtain ⟨tw, hw⟩ := hw
  exact ⟨.mul tz tw, fun x => by simp [hz, hw]⟩

theorem Obs.cut {z : U.Sol → A} (hz : Obs U z) (b : ℝ) :
    Obs U (fun x => P.cut b (z x)) := by
  obtain ⟨t, hz⟩ := hz
  exact ⟨.cut b t, fun x => by simp [hz]⟩

theorem Obs.comp {z : V.Sol → A} (hz : Obs V z) (f : Ar U V) :
    Obs U (fun x => z (f.fn x)) := by
  obtain ⟨t,h⟩ := hz
  simp_rw [← h]
  clear h
  induction t with
  | var => exact f.obs _
  | atom => exact obs_atom _
  | int => exact obs_int _
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | cut _ _ ih => exact ih.cut _

def Ar.zero (U V : Obj P) : Ar U V where
  fn _ := ⟨0,V.zero⟩
  obs _ := by simpa using obs_int (U := U) 0

def Ar.id (U : Obj P) : Ar U U := ⟨fun x => x, obs_var U⟩

namespace Ar

def comp (g : Ar V W) (f : Ar U V) : Ar U W where
  fn x := g.fn (f.fn x)
  obs i := (g.obs i).comp f

def Reflect (f : Ar U V) : Prop := ∀ x, V.quiet (f.fn x) → U.quiet x

theorem Reflect.comp {g : Ar V W} {f : Ar U V} (hg : g.Reflect) (hf : f.Reflect) :
    (g.comp f).Reflect := fun _ h => hf _ (hg _ h)

def fiber (f : Ar U V) : Obj P where
  shape := U.shape
  tag := U.tag
  ok := {x | ∃ h : x ∈ U.ok, V.quiet (f.fn ⟨x,h⟩)}
  mem x hx := U.mem x hx.choose
  zero := ⟨U.zero, f.quiet (fun _ => P.quiet_zero)⟩

def includeFiber (f : Ar U V) : Ar f.fiber U where
  fn x := ⟨x.val,x.property.choose⟩
  obs i := obs_var f.fiber i

theorem include_quiet (f : Ar U V) (x) : V.quiet (f.fn (f.includeFiber.fn x)) :=
  x.property.choose_spec

def liftFiber (f : Ar U V) (g : Ar W U) (h : ∀ x, V.quiet (f.fn (g.fn x))) :
    Ar W f.fiber where
  fn x := ⟨(g.fn x).val, (g.fn x).property, h x⟩
  obs := g.obs

def pullFiber (f : Ar U V) (g : Ar W U) : Ar (f.comp g).fiber f.fiber :=
  f.liftFiber (g.comp _) (f.comp g).include_quiet

def fst (U V : Obj P) : Ar (U.prod V) U where
  fn x := ⟨_, x.property.1⟩
  obs i := obs_var (U.prod V) (Sum.inl i)

def snd (U V : Obj P) : Ar (U.prod V) V where
  fn x := ⟨_, x.property.2⟩
  obs i := obs_var (U.prod V) (Sum.inr i)

def pair (f : Ar W U) (g : Ar W V) : Ar W (U.prod V) where
  fn x := ⟨Sum.elim (f.fn x).val (g.fn x).val, (f.fn x).property, (g.fn x).property⟩
  obs := by
    rintro (i|i)
    · exact f.obs i
    · exact g.obs i

end Ar

namespace Obj

open Ar

theorem prod_quiet (x : (U.prod V).Sol)
    (h1 : U.quiet ((fst U V).fn x)) (h2 : V.quiet ((snd U V).fn x)) :
    (U.prod V).quiet x := by
  rintro (i|i)
  · exact h1 i
  · exact h2 i

theorem Free.prod (h : U.Free) (l : V.Free) : (U.prod V).Free := by
  intro x hx
  exact ⟨h _ (fun i => hx (.inl i)), l _ (fun i => hx (.inr i))⟩

theorem price_nonneg (U : Obj P) : 0 ≤ U.price :=
  Finset.sum_nonneg (fun _ _ => P.nonneg _)

@[simp] theorem prod_price (U V : Obj P) : (U.prod V).price = U.price + V.price :=
  Fintype.sum_sum_type (fun i => P.price (Sum.elim U.tag V.tag i))

end Obj

/-- A protocol to bring U to a quiet state uses a list of probes as targets.
Each step outputs terms of the required target type and continues under the
hypothesis that this output is quiet. -/
inductive Wins : Obj P → List (Obj P) → Prop
  | nil (U : Obj P) : (∀ x, U.quiet x) → Wins U []
  | step {U V : Obj P} (f : Ar U V) {l} : Wins f.fiber l → Wins U (V :: l)

namespace Wins

open Ar

theorem of_reflect {l} (h : Wins V l) (f : Ar U V) (hf : f.Reflect) : Wins U l := by
  induction h generalizing U with
  | nil _ h => exact .nil U (fun _ => hf _ (h _))
  | step g _ ih =>
    refine .step (g.comp f) (ih (g.pullFiber f) ?_)
    exact fun x hx => hf _ hx

/-- Composition of protocols. -/
theorem run {l} (h : Wins V l) (f : Ar U V) {r} (hr : Wins f.fiber r) : Wins U (l ++ r) := by
  induction h generalizing U with
  | nil _ h =>
    exact hr.of_reflect (f.liftFiber (.id U) (fun _ => h _)) (fun _ hx => hx)
  | step g _ ih =>
    refine .step (g.comp f) (ih (g.pullFiber f) ?_)
    let g' := g.pullFiber f
    exact hr.of_reflect
      (f.liftFiber ((g.comp f).includeFiber.comp g'.includeFiber) g'.include_quiet) (fun _ hx => hx)

theorem id (U : Obj P) : Wins U [U] := .step (.id U) (.nil _ (Ar.id U).include_quiet)

theorem prod {l r} (h : Wins U l) (k : Wins V r) : Wins (U.prod V) (l ++ r) := by
  refine h.run (fst U V) (k.of_reflect ((snd U V).comp (fst U V).includeFiber) ?_)
  exact fun _ hx => Obj.prod_quiet _ ((fst U V).include_quiet _) hx

set_option backward.isDefEq.respectTransparency.types false in
/-- Collect output terms as vanishing tests for the protocol. The target hypotheses may
hold only after earlier outputs have become quiet; this is why we use implications. -/
private theorem tests {l} (h : Wins U l) :
    ∃ (s : Shape) (v : s.index → K) (ps : s.index → Term T U.shape.index),
      ∑ i, P.price (v i) = (l.map Obj.price).sum ∧
      ∀ (x : U.Sol), (∀ j,
        (ps j).eval P.cut P.atom x.val ∈ P.domain (v j) →
          P.quiet ((ps j).eval P.cut P.atom x.val)) → U.quiet x := by
  induction h with
  | nil _ h =>
    refine ⟨.none, Empty.elim, Empty.elim, ?_, fun x _ => h x⟩
    let : IsEmpty Shape.none.index := inferInstanceAs (IsEmpty Empty)
    simp
  | @step U V f l _ ih =>
    obtain ⟨s,v,ps,hp,h⟩ := ih
    choose t ht using f.obs
    refine ⟨.pair V.shape s, Sum.elim V.tag v, Sum.elim t ps, ?_, ?_⟩
    · exact (Fintype.sum_sum_type (fun i => P.price (Sum.elim V.tag v i))).trans
        (by simp [Obj.price, hp])
    intro x hx
    have hf : V.quiet (f.fn x) := by
      intro i
      specialize hx (.inl i)
      simpa [ht, V.mem _ (f.fn x).property] using hx
    exact h ⟨x.val, x.property, hf⟩ (fun j => hx (.inr j))

theorem price_feasible {l} (ht : P.Tested) (h : Wins U l) (hU : U.Free) :
    U.price ≤ (l.map Obj.price).sum := by
  obtain ⟨s,v,ps,hp,r⟩ := h.tests
  rw [← hp]
  by_contra! fail
  obtain ⟨x,hx,hn,hq⟩ := ht U.shape s U.tag v ps fail
  exact hn (r ⟨x,hU x hx⟩ hq)

end Wins

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe
