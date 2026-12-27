module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OverFiniteImpl

/-!
# Packing in a finite tower

Over refined plus support on live axes.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log _root_.CategoryTheory CategoryTheory Pack

namespace Pool

variable (C : Context) (p : Nat.Primes)

theorem armedFinite :
    Armed (C.R.plotF p) (C.R.paletteFPlus p).live
      (fun P : Pool C => P.win.finite p) := by
  exact armedF C p

variable {C}

theorem closed_fi (P : Pool C) (p : Nat.Primes) :
    ∀ t, ((P.win.finite p).cut t).Closed (C.R.fi p) := by
  exact fun t => closedFi P t p

end Pool

namespace Pack

variable {C : Context}

theorem Aligned.finite {W : Pool C → Window C.R.A}
    {x : Pool C → ℕ → Raw C.R.A} {X : Pool C → Raw C.R.A}
    {q : ∀ P, Patch (W P) (x P) (X P)}
    (hq : Aligned C.R.W.plotA C.R.palette.live W x X q)
    (p : Nat.Primes) :
    Aligned (C.R.plotF p) (C.R.paletteFPlus p).live (fun P => (W P).finite p)
      (fun P n => (x P n).finite p) (fun P => (X P).finite p)
      (fun P => (q P).finite p) :=
  hq.rational.baseChange (C.R.afHom p) fun _ _ h =>
    C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr h)

private theorem afi_mem {R : P2.Realization} (p : Nat.Primes) (x : R.A) :
    R.af p (R.W.aAQ x) ∈ R.fi p := by
  rw [R.af_aAQ]
  exact (R.afi p x).property

variable {P : Pool C} {x y : ℕ → Raw C.R.A} {X Y : Raw C.R.A}
    {q : Patch P.win x X} {r : Patch P.win y Y} {p : Nat.Primes}

theorem Patch.Has.over_fi
    {f : ∀ n, (x n).finite p ⟶ (y n).finite p} {F : X.finite p ⟶ Y.finite p}
    (h : (q.finite p).Has (r.finite p) f F) (hf : ∀ n, (f n).over (C.R.fi p)) :
    F.over (C.R.fi p) := by
  apply h.over (P.closed_fi p) (fun _ _ => afi_mem p _) _ _ hf
  all_goals constructor <;> exact fun _ _ _ => afi_mem p _

end Pack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
