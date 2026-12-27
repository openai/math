module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WaltzCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Melody

/-!
# Column laws for unary movement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Log Pack

open scoped _root_.Matrix ComplexConjugate

variable {C : Context} {W : WX C} (w : W.Waltz) {V : Primary} (j : w.Ticket V) (i : W.α)
local notation "A" => w.a.bead i
local notation "B" => w.b.bead i

lemma jet_move (p : Nat.Primes) (x : V.dR p) :
    (w.moveMatrix j i).map (C.R.af p) *
      mkron (((A).jetD V p w.a.n).col x).matrix (((B).S w.b.n).finite p).proj =
    mkron (((A).S w.a.n).finite p).proj (((B).jetD V p w.b.n).col x).matrix := by
  exact (w.fits i j).col p x

lemma period_move (ha : w.a.n = 1 ∨ w.a.n = 2) (hb : w.b.n = 1 ∨ w.b.n = 2)
    (x : V.obj.ι → ℂ) (hx : V.obj.conj.castInt ℂ *ᵥ x = fun k => conj (x k)) :
    (w.moveMatrix j i).map C.R.W.archAQ *
      mkron ((A).cCol V x w.a.n).matrix ((B).S w.b.n).real.proj =
    mkron ((A).S w.a.n).real.proj ((B).cCol V x w.b.n).matrix := by
  rw [← w.twin_move i j]; exact (w.twin i).hop_cc ha hb V hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
