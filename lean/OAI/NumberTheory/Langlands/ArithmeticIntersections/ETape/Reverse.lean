module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

/-!
# Reversal of an emitter tape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace ETape

open scoped Ac
open Arith

variable {R S : Arith} {P : PrimePlaces R} {L : ℝ}

namespace RevAux

/-- Preliminary reversal (no crossings). -/
@[instance_reducible] def skeleton (t : ETape P L) (r : Reversal R S) (Q : PrimePlaces S) :
    Tape Q L where
  mult := t.mult
  T w := r.bundle (t.T w)
  uses := Set.univ
  S B w := r.bundle (t.S B w)
  ev B w := r.map _ _ (t.ev B w)
  res B C w := r.map _ _ (t.res B C w)
  radT p u w := r.map _ _ (t.radT p u w)
  radS p B u w := r.map _ _ (t.radS p B u w)
  cross _ _ _ _ _ _ := 0

variable {Q : PrimePlaces S} (t : Tape Q L) (p : Nat.Primes) (B C : Box L) (a b : ℝ)

abbrev Maps :=
  (w : ℝ) → Mor (Q.reduce p a b (t.S B w).obj) (Q.reduce p a b (t.S C w).obj)

structure Good (f : Maps t p B C a b) : Prop where
  ev {w} : 0 ≤ w →
    (Q.reduce p a b).map (t.ev B w) ≫ₐ f w = (Q.reduce p a b).map (t.ev C w)
  rad (q) {u w} : u ≤ w →
    (Q.reduce p a b).map (t.radS q B u w) ≫ₐ f w =
      f u ≫ₐ (Q.reduce p a b).map (t.radS q C u w)

open Classical in
def choose : Maps t p B C a b :=
  if h : ∃ f, Good t p B C a b f then h.choose else fun _ => 0

end RevAux

/-- Reversed primal tape. Crossings are chosen using their characterization
by evaluation and radix compatibility. No proofs relating the places are
required to construct the data. -/
@[instance_reducible] def rev (t : ETape P L) (r : Reversal R S) (Q : PrimePlaces S) :
    Tape Q L where
  __ := RevAux.skeleton t r Q
  cross p B C w a b := RevAux.choose (RevAux.skeleton t r Q) p B C a b w

variable (t : ETape P L) (r : Reversal R S) (Q : PrimePlaces S)

@[simp] theorem rev_mult : (t.rev r Q).mult = t.mult := rfl
@[simp] theorem rev_uses : (t.rev r Q).uses = Set.univ := rfl

theorem rev_T (w) : (t.rev r Q).T w = r.bundle (t.T w) := rfl
theorem rev_S (B w) : (t.rev r Q).S B w = r.bundle (t.S B w) := rfl

theorem rev_ev (B w) :
    (t.rev r Q).ev B w = r.map (t.S B w) (t.T w) (t.ev B w) := rfl

theorem rev_res (B C w) :
    (t.rev r Q).res B C w = r.map (t.S C w) (t.S B w) (t.res B C w) := rfl

theorem rev_radT (p u w) :
    (t.rev r Q).radT p u w = r.map (t.T w) (t.T u) (t.radT p u w) := rfl

theorem rev_radS (p B u w) :
    (t.rev r Q).radS p B u w = r.map (t.S B w) (t.S B u) (t.radS p B u w) := rfl

theorem rev_evG (B w) :
    (t.rev r Q).evG B w = r.g.map (t.evG B w) := r.map_map _ _ _

theorem rev_resG (B C w) :
    (t.rev r Q).resG B C w = r.g.map (t.resG B C w) := r.map_map _ _ _

theorem rev_radTG (p u w) :
    (t.rev r Q).radTG p u w = r.g.map (t.radTG p u w) := r.map_map _ _ _

theorem rev_radSG (p B u w) :
    (t.rev r Q).radSG p B u w = r.g.map (t.radSG p B u w) := r.map_map _ _ _

end ETape

end OAI.NumberTheory.Langlands.ArithmeticIntersections
