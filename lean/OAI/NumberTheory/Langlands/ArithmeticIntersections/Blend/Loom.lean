module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Lens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Mix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws

/-!
# Tape bundle transport structure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open scoped Ac

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}

variable (R) in
abbrev Bundles := ∀ i, (R i).Bundle

abbrev Arr (A B : Bundles R) := ∀ i, Mor (A i).obj (B i).obj

variable (P) in
abbrev Win (z : Lens) (p a b) (A : Bundles R) (i : ι) :=
  (P i).reduce p (z.time a) (z.time b) (A i).obj

variable (P) in
abbrev Loc (z : Lens) (p a b) (A B : Bundles R) :=
  ∀ i, Mor (Win P z p a b A i) (Win P z p a b B i)

variable (P Q) in
/-- Tickets are witnesses that a family of bundles maps to a target bundle.
Arrows carried forward using the tickets, also in each local window.
Rank averaged according to `mix`; old degree averaged yields `lens.k` times
new degree (matches duration scaling). -/
structure Loom where
  lens : Lens
  mix : Mix ι
  ticket : Bundles R → S.Bundle → Type
  send {A B A' B'} : ticket A A' → ticket B B' → Arr A B → Mor A'.obj B'.obj
  loc {A B A' B'} (p : Nat.Primes) (a b : ℝ) :
    ticket A A' → ticket B B' → Loc P lens p a b A B →
      Mor (Q.reduce p a b A'.obj) (Q.reduce p a b B'.obj)

namespace Loom

variable (M : Loom P Q)

/-- Basic functoriality and degrees. -/
structure Rules : Prop where
  add {A B A' B'} (x : M.ticket A A') (y : M.ticket B B') (f g : Arr A B) :
    M.send x y (fun i => f i + g i) = M.send x y f + M.send x y g
  deg {A A'} (x : M.ticket A A') : M.mix.has (fun i => (A i).deg) (A'.deg * M.lens.k)
  neutral {A A'} (x : M.ticket A A') : (∀ i, (A i).Neutral) → A'.Neutral
  aid {A A'} (x : M.ticket A A') : M.send x x (fun _ => aid _) = aid _
  seq {A B C A' B' C'} (x : M.ticket A A') (y : M.ticket B B') (z : M.ticket C C')
      (f : Arr A B) (g : Arr B C) :
    M.send x y f ≫ₐ M.send y z g = M.send x z (fun i => f i ≫ₐ g i)
  reduce {A B A' B'} (p) {a b} (x : M.ticket A A') (y : M.ticket B B') (f : Arr A B) :
    a ≤ b → (Q.reduce p a b).map (M.send x y f) =
      M.loc p a b x y (fun i => ((P i).reduce ..).map (f i))
  zero {A B A' B'} (p) {a b} (x : M.ticket A A') (y : M.ticket B B') :
    a ≤ b → M.loc p a b x y (fun _ => 0) = 0
  loc_seq {A B C A' B' C'} (p) {a b} (x : M.ticket A A') (y : M.ticket B B') (z : M.ticket C C')
      (f : Loc P M.lens p a b A B) (g : Loc P M.lens p a b B C) :
    a ≤ b → M.loc p a b x y f ≫ₐ M.loc p a b y z g =
      M.loc p a b x z (fun i => f i ≫ₐ g i)

/-- Properties needed to pass emitter tape laws, except for saturation. -/
structure Laws : Prop extends M.Rules where
  rank {A A'} (x : M.ticket A A') : M.mix.has (fun i => (A i).rank) A'.rank
  pair {A B C A' B' C'} (x : M.ticket A A') (y : M.ticket B B') (z : M.ticket C C')
      (f : Arr A B) (g : Arr A C) :
    (∀ i, (bip.lift (f i) (g i)).IsIso) →
      (bip.lift (M.send x y f) (M.send x z g)).IsIso
  gen {A B A' B'} (x : M.ticket A A') (y : M.ticket B B') (f : Arr A B) :
    (∀ i, ((R i).η.map (f i)).IsIso) → (S.η.map (M.send x y f)).IsIso
  ker {A B A' B'} (p) {a b} (x : M.ticket A A') (y : M.ticket B B')
      (f : Loc P M.lens p a b A B) :
    a ≤ b → M.mix.has (fun i => (R i).deg (f i).ker.obj)
      (S.deg (M.loc p a b x y f).ker.obj * M.lens.k)
  span {J : Type} (s : Finset J) {A : J → _} {A' : J → _} {B B'} (p) {a b}
      (x : ∀ j, M.ticket (A j) (A' j)) (y : M.ticket B B')
      (f : ∀ j, Loc P M.lens p a b (A j) B) :
    a ≤ b → (∀ i, s.sup (fun j => (f j i).range) = ⊤) →
      s.sup (fun j => (M.loc p a b (x j) y (f j)).range) = ⊤

/-- Saturated maps carry forward (for deterministic operations).
For limits we check saturation separately, using uniform integrability. -/
def Sat : Prop :=
  ∀ {A B A' B'} (x : M.ticket A A') (y : M.ticket B B') (f : Arr A B),
    (∀ i, (f i).SatMono) → (M.send x y f).SatMono

variable {L : ℝ}

/-- The new tape is built by transport from old tapes (tickets designated). -/
structure Route (t : ∀ i, ETape (P i) L) (s : ETape Q L) where
  mult : M.mix.has (fun i => (t i).mult * M.lens.b) s.mult
  slot (B w) : M.ticket (fun i => (t i).S (M.lens.box B) (M.lens.width w)) (s.S B w)
  tape {w} : 0 ≤ w → M.ticket (fun i => (t i).T (M.lens.width w)) (s.T w)
  ev (B) {w} (hw : 0 ≤ w) :
    s.ev B w = M.send (slot B w) (tape hw) (fun i => (t i).ev _ _)
  res (B C w) :
    s.res B C w = M.send (slot C w) (slot B w) (fun i => (t i).res _ _ _)
  radT (p) {u w} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    s.radT p u w = M.send (tape hw) (tape hu) (fun i => (t i).radT p _ _)
  radS (p B u w) :
    s.radS p B u w = M.send (slot B w) (slot B u) (fun i => (t i).radS p _ _ _)
  cross (p B C w) {a b} (hab : a ≤ b) :
    s.cross p B C w a b = M.loc p a b (slot C w) (slot B w)
      (fun i => (t i).cross p _ _ _ _ _)

/-- All data needed to produce the tape: multiplier and bundle transport. -/
structure Factory (t : ∀ i, ETape (P i) L) where
  r : ℝ
  mult : M.mix.has (fun i => (t i).mult * M.lens.b) r
  base : ℝ → S.Bundle
  fiber : Box L → ℝ → S.Bundle
  slot (B w) : M.ticket (fun i => (t i).S (M.lens.box B) (M.lens.width w)) (fiber B w)
  tape {w} : 0 ≤ w → M.ticket (fun i => (t i).T (M.lens.width w)) (base w)

namespace Factory

variable {M} {t : ∀ i, ETape (P i) L} (f : M.Factory t)

/-- Tape produced by a factory. -/
@[implicit_reducible]
def output : ETape Q L where
  mult := f.r
  T := f.base
  S := f.fiber
  ev B w := if hw : 0 ≤ w then M.send (f.slot B w) (f.tape hw) (fun i => (t i).ev _ _) else 0
  res B C w := M.send (f.slot C w) (f.slot B w) (fun i => (t i).res _ _ _)
  radT p u w :=
    if h : 0 ≤ u ∧ 0 ≤ w then M.send (f.tape h.2) (f.tape h.1) (fun i => (t i).radT p _ _) else 0
  radS p B u w := M.send (f.slot B w) (f.slot B u) (fun i => (t i).radS p _ _ _)
  cross p B C w a b :=
    M.loc p a b (f.slot C w) (f.slot B w) (fun i => (t i).cross p _ _ _ _ _)

@[implicit_reducible]
def route : M.Route t f.output where
  mult := f.mult
  tape := f.tape
  slot := f.slot
  ev B {w} hw := dite_eq_left hw
  res := by intros; rfl
  radT p {u w} hu hw := dite_eq_left ⟨hu, hw⟩
  radS := by intros; rfl
  cross := by intros; rfl

end Factory

/-- Family of bundles eligible for transport. -/
def Can (A : Bundles R) : Prop := ∃ A', Nonempty (M.ticket A A')

lemma can_route (t : ∀ i, ETape (P i) L) {r : ℝ}
    (hr : M.mix.has (fun i => (t i).mult * M.lens.b) r)
    (ht : ∀ w, 0 ≤ w → M.Can (fun i => (t i).T w))
    (hs : ∀ B w, M.Can (fun i => (t i).S B w)) :
    ∃ s : ETape Q L, s.mult = r ∧ Nonempty (M.Route t s) := by
  have h (w) : ∃ D, 0 ≤ w → Nonempty (M.ticket (fun i => (t i).T (M.lens.width w)) D) := by
    by_cases hw : 0 ≤ w
    · obtain ⟨D, hD⟩ := ht _ (M.lens.width_nonneg hw)
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => (hw h).elim⟩
  let f : M.Factory t :=
    { r := r
      mult := hr
      base := fun w => (h w).choose
      tape := fun {w} hw => ((h w).choose_spec hw).some
      fiber := fun B w => (hs (M.lens.box B) (M.lens.width w)).choose
      slot := fun _ _ => (hs _ _).choose_spec.some }
  exact ⟨f.output, rfl, ⟨f.route⟩⟩

end Loom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
