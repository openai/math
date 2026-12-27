module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.LiftAndTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiExit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardReach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.EffectiveAvail

/-!
# Étale columns

Effective insertion β on any holster **at p**,
with probe formula and restriction.
For the comparison with jet columns, see `beta_jet` in `WardMist`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.beta {R : Realization} [R.World]
    {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes}
    (S : Sense R p I) (ps : List (Cut (STw p I))) (x : I) (c : ℝ)
    (V : Primary) (i : V.obj.ι) :
    S.slot 1 ps ⟶ S.slot (.ins (.plus V) x c) ps :=
  (((WAtom.effective V x c i).op.eval S ps).relax (by simp)).nat

variable {C : Context} {W : WX C}
variable {ps qs : List (Cut W.T)}

abbrev stageFi (W : WX C) (p : Nat.Primes) (ps) (w) := W.stage (.towerIntPlus _ p) ps w
abbrev stageF (W : WX C) (p : Nat.Primes) (ps) (w) := W.stage (.towerPlus _ p) ps w

namespace Holster

variable (h : W.Holster ps) (x : W.I) (c : ℝ) (V : Primary) (p : Nat.Primes)

include h in
theorem solid {w} (hw : W.Valid w) : (W.shelf ps w).Solid := h.orderly hw

noncomputable def betaFi (h : W.Holster ps) (x : W.I) (c : ℝ)
    (V : Primary) (p : Nat.Primes) (a : V.obj.ι) :
    W.stageFi p ps 1 ⟶ W.stageFi p ps (W.voice V x c) := by
  exact (W.eff_keys V x c a).lift (h.solid W.one_ok)
    (h.solid (W.voice_ok V x c h.light)) p

theorem test_betaFi (a : V.obj.ι) (i : W.α) (n : ℕ) :
    ((h.solid W.one_ok).testFi p i n).NatRel
      ((h.solid (W.voice_ok V x c h.light)).testFi p i n)
      (h.betaFi x c V p a)
      ((probe% W p i n).sense.beta ((probe% W p i n).cuts W.dial ps) x c V a) := by
  exact (W.eff_keys V x c a).trace_lift (h.solid W.one_ok)
    (h.solid (W.voice_ok V x c h.light)) p i n

@[expose] noncomputable def beta (a : V.obj.ι) :
    W.stageF p ps 1 ⟶ W.stageF p ps (W.voice V x c) :=
  (W.shelf ps 1).out (W.shelf ps _) p (h.betaFi x c V p a)

lemma rel_beta (a : V.obj.ι) :
    ((W.shelf ps 1).exitFi p).NatRel ((W.shelf ps (W.voice V x c)).exitFi p)
      (h.betaFi x c V p a) (h.beta x c V p a) :=
  Tray.rel_out _ _ _ _

lemma res_beta (k : W.Holster qs) (r : W.station.Restr ps qs) (a : V.obj.ι) :
    h.beta x c V p a ≫
      QSlot.res _ _ _ (k.orderly.restrG r (W.voice_ok V x c h.light) (.towerPlus _ p)) =
      QSlot.res _ _ _ (k.orderly.restrG r W.one_ok (.towerPlus _ p)) ≫
      k.beta x c V p a := by
  exact (W.eff_keys V x c a).restrict (h.solid W.one_ok)
    (h.solid (W.voice_ok V x c h.light))
    (hx' := k.solid W.one_ok) (hy' := k.solid (W.voice_ok V x c k.light))
    (a := h.beta x c V p a) (b := k.beta x c V p a)
    ⟨_, h.rel_beta x c V p a, h.test_betaFi x c V p a⟩
    ⟨_, k.rel_beta x c V p a, k.test_betaFi x c V p a⟩ r

end Holster
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
