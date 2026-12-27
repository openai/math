module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WaltzSpot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Duet

/-!
# Flight on two legs at light budgets: finite law

From matching gauges at spots we deduce the finite law via the bounded
flight identity.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Spool Ward Bead

variable {C : Context} {W : WX C}

lemma Dance.lettering (a : W.Dance) (t : W.b.Bounded) (V : Primary) (i : W.α) (p : Nat.Primes) (u) :
    (a.tag.ward t).lettering .solo V a.scalar (a.player V) i p u =
      (((a.bead i).jetD V p a.n).row u).matrix := by
  rw [Ward.lettering_eq]
  exact congrArg (fun e => (e.row u).matrix) (a.L.wx.read_bead t a.x a.s V a.n i p)

namespace Waltz
variable (w : W.Waltz) {V : Primary}

lemma duet : Duet (L := w.a.L) (M := w.b.L) w.a.ps w.a.x w.a.c w.b.ps w.b.x w.b.c :=
  ⟨w.a.tag,w.b.tag,w.apart,w.disj⟩

lemma move_as_flight (j : w.Ticket V) :
    w.moveVP j = w.duet.fly .solo w.a.scalar (w.a.player V) w.b.scalar (w.b.player V) j := by
  rw [as_ink]
  rfl

lemma square_bounded (t : W.b.Bounded) (j : w.Ticket V) (i : W.α) (p : Nat.Primes)
    (u : Module.Dual ℚ_[p] (V.dR p)) :
    mkron (((w.a.bead i).S w.a.n).finite p).proj
        (((w.b.bead i).jetD V p w.b.n).row u).matrix *
      ((w.moveMatrix j i).map (C.R.af p)) =
    mkron (((w.a.bead i).jetD V p w.a.n).row u).matrix
      (((w.b.bead i).S w.b.n).finite p).proj := by
  rw [moveMatrix,move_as_flight,← w.a.lettering t, ← w.b.lettering t]
  exact w.duet.square .solo w.a.scalar (w.a.player V) w.b.scalar (w.b.player V) j t i p u

lemma square_light (j : w.Ticket V) (i : W.α) (p : Nat.Primes)
    (u : Module.Dual ℚ_[p] (V.dR p)) :
    mkron (((w.a.bead i).S w.a.n).finite p).proj
        (((w.b.bead i).jetD V p w.b.n).row u).matrix *
      ((w.moveMatrix j i).map (C.R.af p)) =
    mkron (((w.a.bead i).jetD V p w.a.n).row u).matrix
      (((w.b.bead i).S w.b.n).finite p).proj := by
  have e : (w.pull (W.spotReprise i)).moveMatrix (w.pull_ticket (W.spotReprise i) j) () =
      w.moveMatrix j i := w.pull_matrix (W.spotReprise i) j ()
  rw [← e]
  exact (w.pull (W.spotReprise i)).square_bounded (spot_bounded i) (w.pull_ticket (W.spotReprise i) j) () p u

end Waltz
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
