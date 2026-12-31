module

public import OAI.NumberTheory.Langlands.Palm

/-!
# Stereo

A helper for combining raw annual matches. Over a context of variables
(objects, packets, etc.), specify a type (say, morphisms) over each assignment,
and a relational rule over a row's assignment (usually, compatibility with
given crossings). Operations preserving the relational rule preserve annual
matching, even with loose endpoints (assignments identified only almost
everywhere).

Contexts with valuation: `Console`. Types with rules: `Stereo`. Rules for
operations: `dry` (nullary), `pan` (unary), `mix` (binary). To line up the
contexts use `patch`, which preserves annual matching definitionally.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications PIT Emission Filter
open scoped Ac

variable {K : Ac} [Tensor K] {I J : Type} [Serre.Available.{0}]
    {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U}

structure Day where
  range : Type
  M : Machine range
  i : range

namespace Day
variable (d : Day)

abbrev bench := d.M.bench d.i
abbrev N := d.bench.N
abbrev R := d.M.R d.i
abbrev wire := d.M.wire d.i

end Day

abbrev Cruise.day (x : Cruise K I) (i : I) : Day := ⟨I, x.M, i⟩

abbrev Slat := Day → Type

structure Console (H : Helm x y b) (α : Slat) where
  left (i) : α (x.day i)
  right (j) : α (y.day j)
  near (i) (h : H.Fair i) : α (x.day i)
  far (i) (h : H.Fair i) (j) : α (y.day j)
  hit : ∀ᶠ i in x.U.f, ∀ h,
    near i h = left i ∧ ∀ᶠ j in (b.over i).f, far i h j = right j

variable {H : Helm x y b} {α β : Slat} (D : Console H α)

abbrev Console.zip (E : Console H β) :
    Console H (fun d => α d × β d) where
  left i := (D.left i, E.left i)
  right j := (D.right j, E.right j)
  near i h := (D.near i h, E.near i h)
  far i h j := (D.far i h j, E.far i h j)
  hit := by
    filter_upwards [D.hit, E.hit] with i p q
    exact fun h => ⟨Prod.ext (p h).1 (q h).1,
      ((p h).2.and (q h).2).mono fun _ k => Prod.ext k.1 k.2⟩

abbrev Console.map (f : ∀ d, α d → β d) : Console H β where
  left i := f _ (D.left i)
  right j := f _ (D.right j)
  near i h := f _ (D.near i h)
  far i h j := f _ (D.far i h j)
  hit := by
    filter_upwards [D.hit] with i p
    exact fun h => ⟨congrArg _ (p h).1, (p h).2.mono fun _ => congrArg _⟩

structure Stereo where
  tone (d) : α d → Type
  rel (i h) : tone _ (D.near i h) → (∀ j, tone _ (D.far i h j)) → Prop

/-- Change the context. -/
abbrev Console.patch (f : ∀ d, α d → β d)
    (P : Stereo (D.map f)) : Stereo D where
  tone d u := P.tone d (f d u)
  rel := P.rel

namespace Stereo

variable {D}
variable (P Q R : Stereo D)

abbrev Left := ∀ i, P.tone _ (D.left i)
abbrev Right := ∀ j, P.tone _ (D.right j)

def Plays (u : P.Left) (v : P.Right) : Prop :=
  ∀ᶠ i in x.U.f, ∀ h, ∃ a b', P.rel i h a b' ∧ a ≍ u i ∧ ∀ᶠ j in (b.over i).f, b' j ≍ v j

theorem dry (f : ∀ d u, P.tone d u)
    (hf : ∀ i h, P.rel i h (f _ _) (fun _ => f _ _)) :
    P.Plays (fun _ => f _ _) (fun _ => f _ _) := by
  have hc d u v (h : u = v) : f d u ≍ f d v := by subst u; rfl
  filter_upwards [D.hit] with i e
  exact fun h => ⟨_, _, hf i h, hc _ _ _ (e h).1, (e h).2.mono fun _ => hc _ _ _⟩

theorem mix {p : P.Left} {q : Q.Left} {p' : P.Right} {q' : Q.Right}
    (hp : P.Plays p p') (hq : Q.Plays q q')
    (f : ∀ d u, P.tone d u → Q.tone d u → R.tone d u)
    (hf : ∀ {i h a b' c e}, P.rel i h a b' → Q.rel i h c e →
      R.rel i h (f _ _ a c) (fun j => f _ _ (b' j) (e j))) :
    R.Plays (fun i => f _ _ (p i) (q i)) (fun j => f _ _ (p' j) (q' j)) := by
  have hc d {u v} (h : u = v) {a b c e} (ha : a ≍ b) (hc : c ≍ e) :
      f d u a c ≍ f d v b e := by subst v ha hc; rfl
  filter_upwards [D.hit, hp, hq] with i e tp tq
  intro h
  obtain ⟨_, _, r, l, k⟩ := tp h
  obtain ⟨_, _, s, m, n⟩ := tq h
  refine ⟨_, _, hf r s, hc _ (e h).1 l m, ?_⟩
  filter_upwards [(e h).2, k, n] with j a
  exact hc _ a

theorem pan {p : P.Left} {p' : P.Right} (hp : P.Plays p p')
    (f : ∀ d u, P.tone d u → Q.tone d u)
    (hf : ∀ {i h a b'}, P.rel i h a b' →
      Q.rel i h (f _ _ a) (fun j => f _ _ (b' j))) :
    Q.Plays (fun i => f _ _ (p i)) (fun j => f _ _ (p' j)) :=
  mix P P Q hp hp (fun d u t _ => f d u t) (fun h _ => hf h)

theorem Plays.congr {P : Stereo D} {p q : P.Left} {p' q' : P.Right} (h : P.Plays p p')
    (l : ∀ᶠ i in x.U.f, p i = q i)
    (r : ∀ᶠ j in y.U.f, p' j = q' j) : P.Plays q q' := by
  filter_upwards [h, l, b.eventually_iff.mp r] with i s e h
  intro a
  obtain ⟨_, _, t, k, u⟩ := s a
  exact ⟨_, _, t, k.trans (heq_of_eq e), (u.and h).mono fun _ g => g.1.trans (heq_of_eq g.2)⟩

end Stereo

section channels

variable {X Y : x.Cables} {X' Y' : y.Cables}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}
variable {a c : Grain x.M.N} {a' c' : Grain y.M.N}

abbrev Palm.console (r : Palm H X X') : Console H (fun d => d.N) :=
  ⟨X, X', fun i h => (r.row i h).left, fun i h => (r.row i h).right, r.hit⟩

abbrev Palm.channel (r : Palm H X X') (s : Palm H Y Y') :
    Stereo (r.console.zip s.console) :=
  ⟨fun d u => d.bench.Arr u.1 u.2, fun i h =>
    (H.foot i h).lens.Rel (r.row i h).cross (s.row i h).cross⟩

abbrev Bud.console (r : Bud H a a') :
    Console H (fun d => Atom d.N Grade) :=
  ⟨a.atom, a'.atom, fun i h => (r.row i h).left, fun i h => (r.row i h).right, r.hit⟩

abbrev Bud.channel (r : Bud H a a') (s : Bud H c c') :
    Stereo (r.console.zip s.console) :=
  ⟨fun d u => Ent d.R d.bench.A u.1 u.2, fun i h =>
    (H.foot i h).grade.EntRel (r.row i h) (s.row i h)⟩

abbrev Folio.console (r : Folio H p p') :
    Console H (fun d => Pkt d.N Grade) :=
  ⟨p, p', fun i h => (r.row i h).left, fun i h => (r.row i h).right, r.hit⟩

abbrev Folio.channel (r : Folio H p p') (s : Folio H q q') :
    Stereo (r.console.zip s.console) :=
  ⟨fun d u => Mat d.R d.bench.A u.1 u.2, fun i h =>
    (H.foot i h).grade.MatRel (r.row i h) (s.row i h)⟩

end channels
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
