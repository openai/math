module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Loom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Tape cut transport structure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Filter

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q}

abbrev Cuts (A : Bundles R) := ∀ i, (A i).Cut

abbrev Loom.Local (M : Loom P Q) (p : Nat.Primes) (a b : ℝ) (A : Bundles R) :=
  ∀ i, Sb (Win P M.lens p a b A i)

/-- Generic cut transport (partial because of trimming), local cut transport (total). -/
structure Warp (M : Loom P Q) where
  cut {A A'} : M.ticket A A' → Cuts A → A'.Cut → Prop
  win {A A'} (p a b) : M.ticket A A' → M.Local p a b A → Sb (Q.reduce p a b A'.obj)

/-- Tightness of a cut family. -/
def Loom.Tight (M : Loom P Q) {A : Bundles R} (x : Cuts A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ᶠ i in M.mix.support, ∃ y : (A i).Cut,
    dist (x i) y ≤ ε ∧ c ≤ (A i).d y

namespace Warp

variable (w : Warp M)

/-- Cut diagram and length transport rules. -/
structure Exact : Prop extends M.Rules where
  bot {A A'} (x : M.ticket A A') : w.cut x (fun _ => ⊥) ⊥
  top {A A'} (x : M.ticket A A') : w.cut x (fun _ => ⊤) ⊤
  sup {A A'} {x : M.ticket A A'} {r r' s s'} : w.cut x r r' → w.cut x s s' →
    w.cut x (fun i => r i ⊔ s i) (r' ⊔ s')
  inf {A A'} {x : M.ticket A A'} {r r' s s'} : w.cut x r r' → w.cut x s s' →
    w.cut x (fun i => r i ⊓ s i) (r' ⊓ s')
  push {A B A' B'} {x : M.ticket A A'} (y : M.ticket B B') (f : Arr A B) {r r'} :
    w.cut x r r' → w.cut y (fun i => ((A i).map (B i) (f i)).push (r i))
      ((A'.map B' (M.send x y f)).push r')
  pull {A B A' B'} (x : M.ticket A A') {y : M.ticket B B'} (f : Arr A B) {r r'} :
    w.cut y r r' → w.cut x (fun i => ((A i).map (B i) (f i)).pull (r i))
      ((A'.map B' (M.send x y f)).pull r')
  rank {A A'} {x : M.ticket A A'} {r r'} : w.cut x r r' → M.mix.has (fun i => rk (r i)) (rk r')
  win_bot {A A'} (p) {a b} (h : a ≤ b) (x : M.ticket A A') : w.win p a b x (fun _ => ⊥) = ⊥
  win_top {A A'} (p) {a b} (h : a ≤ b) (x : M.ticket A A') : w.win p a b x (fun _ => ⊤) = ⊤
  win_sup {A A'} (p) {a b} (h : a ≤ b) (x : M.ticket A A') (r s : M.Local p a b A) :
    w.win p a b x (fun i => r i ⊔ s i) = w.win p a b x r ⊔ w.win p a b x s
  win_inf {A A'} (p) {a b} (h : a ≤ b) (x : M.ticket A A') (r s : M.Local p a b A) :
    w.win p a b x (fun i => r i ⊓ s i) = w.win p a b x r ⊓ w.win p a b x s
  win_push {A B A' B'} (p) {a b} (h : a ≤ b) (x : M.ticket A A') (y : M.ticket B B')
      (f : Loc P M.lens p a b A B) (r : M.Local p a b A) :
    w.win p a b y (fun i => (f i).push (r i)) = (M.loc p a b x y f).push (w.win p a b x r)
  win_pull {A B A' B'} (p) {a b} (h : a ≤ b) (x : M.ticket A A') (y : M.ticket B B')
      (f : Loc P M.lens p a b A B) (r : M.Local p a b B) :
    w.win p a b x (fun i => (f i).pull (r i)) = (M.loc p a b x y f).pull (w.win p a b y r)
  win_deg {A A'} (p) {a b} (h : a ≤ b) (x : M.ticket A A') (r : M.Local p a b A) :
    M.mix.has (fun i => (R i).deg (r i).obj) (S.deg (w.win p a b x r).obj * M.lens.k)

structure Slide : Prop where
  win_pre {A A'} (p) {a b c} (x : M.ticket A A') (r : M.Local p a c A) :
    a ≤ b → b ≤ c →
    w.win p a b x (fun i => (((P i).place p).slide ..).pull (r i)) =
      ((Q.place p).slide ..).pull (w.win p a c x r)
  win_suf {A A'} (p) {a b c} (x : M.ticket A A') (r : M.Local p a c A) :
    a ≤ b → b ≤ c →
    w.win p b c x (fun i => (((P i).place p).slide ..).push (r i)) =
      ((Q.place p).slide ..).push (w.win p a c x r)

/-- Total transport through finite operations. -/
structure Total : Prop extends w.Exact where
  maps {A A'} (x : M.ticket A A') (r : Cuts A) : ∃ r', w.cut x r r'
  support : M.mix.support = ⊤
  sat : M.Sat
  can (A : Bundles R) : M.Can A

/-- Additional rules for transporting glyphs. -/
structure Good : Prop extends w.Exact, w.Slide where
  congr {A A'} {x : M.ticket A A'} {r s : Cuts A} {r'} :
    w.cut x r r' → (∀ᶠ i in M.mix.support, r i = s i) → w.cut x s r'
  tight {A A'} (x : M.ticket A A') {r} : M.Tight r → ∃ r', w.cut x r r'
  cut_le {A A'} {x : M.ticket A A'} {r r'} {f d} : w.cut x r r' →
    M.mix.has f (d * M.lens.k) → (∀ᶠ i in M.mix.support, f i ≤ (A i).d (r i)) →
    d ≤ A'.d r'
  sp {A A'} {x : M.ticket A A'} (p) {a b} (h : a ≤ b) {r r'} : w.cut x r r' →
    w.win p a b x (fun i => (P i).sp p _ _ (A i) (r i)) = Q.sp p a b A' r'

end Warp

/-- Can vary a ticket by composing with any target isomorphism. -/
def Loom.Vary (M : Loom P Q) : Prop :=
  ∀ {A A'} (x : M.ticket A A') {B' : S.Bundle} (e : IsoA A'.obj B'.obj),
    ∃ y : M.ticket A B', M.send x y (fun _ => aid _) = e.hom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
