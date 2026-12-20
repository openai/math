module
public import OAI.NumberTheory.EllipticRank.LEX.Bounce

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env} {τ : E.Trace} {A B : Exact E.Ω}
variable {F G : Type} {f : E.Ω → F} {g : E.Ω → G}

lemma H_bounce {W : Type} {fuel : Station E.C W} {w : E.Seat fuel} {err : ℝ}
    (b : Bounce w f g 0 0 err)
    (n : w.root ∉ τ.roots)
    (h : τ.Good A) (l : τ.Live A f)
    (m : (τ.enlarge {w.root}).Live (A + tap w.sym) g) :
    τ.H A f ≤ (τ.enlarge {w.root}).H (A + tap w.sym) g + err := by
  have i := b τ n _ (h.read l 0)
  have j := w.add_good h n 0
  have lf := l.enlarge_left {w.root} (tap w.sym)
  have k := (j.H_bid m).free (lf.at_depth 0) Test.fst_le
  have t := (j.read lf 0).add ((m.tap 1).trans
    (Knows.stamp_r.mpr .refl |>.up Test.fst_le))
  have k' := (k.down (by skim)).cold t
  rw [Test.add_stamp,show (tap w.sym).stamp 0 = tap w.sym from rfl,
    add_right_comm _ (tap w.sym)] at k'
  rw [add_zero,zero_mul,add_zero] at i
  exact i.trans (add_le_add k' le_rfl)
