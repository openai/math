module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpProbe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.License
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.WarpCap

/-!
# License API for warp probes

Paying for modification factors capwise on uncut slots (`Lever`);
the coefficient-compatible caps of a compatible family of taut operators;
and licensed probes at all levels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

open Function Fabric DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {X Y : Warp R D} {e : ℝ →+o D} {b : ℕ → ℝ} {K L : Set D} {d t : D} {m n : ℕ}

namespace Roll

structure Lever (P : X.Roll X e) (b : ℕ → ℝ) : Prop where
  ok : P.OK
  level (n : ℕ) : (P n).Lever (b n)

open scoped LiftChain

/-- On caps guarded by the pin. -/
def extend (P : X.Roll Y e) (ok : P.OK) {S K}
    (g : ∀ n, (Y.F n).CapGuard e S K) (d) :
    X.cap S K d ⟶l Y.cap S K d where
  f n := (P n).extend (g n) d
  down_f {m n} h x := by
    apply (Y.F m).cap_ext
    intro t ht
    obtain ⟨a, ha, i⟩ := g n t ht
    obtain ⟨b, hb, j⟩ := g m t ht
    have hm := ha.trans (le_max_left _ b)
    have i' := ((Y.F n).short_cover e ha (le_max_left _ b)).trans i
    have j' := ((Y.F m).short_cover e hb (le_max_right a _)).trans j
    rw [capEval_down, Taut.eval_extend _ _ _ ht hm i', Taut.eval_extend _ _ _ ht hm j',
      capEval_down]
    exact ok.restrict h hm i' j' _ _

abbrev cap (P : X.Roll Y e) (ok : P.OK) (K : Set D) (d : D) :
    X.cap [e] K d ⟶l Y.cap [e] K d :=
  P.extend ok (fun n ↦ (Y.F n).capGuard_one e K) d

theorem OK.cap_down {P : X.Roll Y e} (ok : P.OK) (h : m ≤ n)
    (K : Set D) (d : D) (x : (X.F n).cap [e] K d) :
    ((Y.cap [e] K d).down h).f (((P n).cap K d).f x)
      = ((P m).cap K d).f (((X.cap [e] K d).down h).f x) :=
  (P.cap ok K d).down_f h x

end Roll

namespace Probe

structure Licensed (w : X.Probe Y e b) (P Q : X.Roll X e) : Prop extends w.OK where
  level (n : ℕ) : (w n).Licensed (P n) (Q n)

open scoped LiftChain

/-- Read at all precisions. -/
def read (w : X.Probe Y e b) (s : w.OK) (K : Set D) (d : D) :
    Y.slot K d ⟶l X.cap [e] K d :=
  (w.dec.cap s.dec K d).comp (Y.slotCap _ _ _)

theorem OK.read_down {w : X.Probe Y e b} (s : w.OK) (h : m ≤ n) (x : (Y.F n).slot K d) :
    ((X.cap [e] K d).down h).f (((w n).read K d).f x)
      = ((w m).read K d).f (((Y.goes h).map _ _).f x) :=
  (w.read s K d).down_f h x

end Probe

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

