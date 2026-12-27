module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.OverImpl

/-!
# Rational and archimedean packing

Formulas are uniform also after base change. This file includes
finite tower notation only; actual packing over plus supports
(tower palette) separately.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log _root_.CategoryTheory CategoryTheory Pack

namespace Pack
variable {R : P2.Realization}

section

variable {w : Window R.A} {x : ℕ → Raw R.A} {X : Raw R.A}

abbrev Window.rational (w : Window R.A) := w.map R.W.aAQ

abbrev Patch.rational (p : Patch w x X) :
    Patch w.rational (fun n => (x n).rational) X.rational :=
  p.map R.W.aAQ

end

section

variable {w : Window R.W.AQ} {x : ℕ → Raw R.W.AQ} {X : Raw R.W.AQ}

abbrev Window.toReal (w : Window R.W.AQ) := w.map R.W.archAQ

abbrev Patch.toReal (p : Patch w x X) :
    Patch w.toReal (fun n => (x n).toReal) X.toReal :=
  p.map R.W.archAQ

abbrev Window.toFinite (w : Window R.W.AQ) (ℓ : Nat.Primes) := w.map (R.af ℓ)

abbrev Patch.toFinite (p : Patch w x X) (ℓ : Nat.Primes) :
    Patch (w.toFinite ℓ) (fun n => (x n).toFinite ℓ) (X.toFinite ℓ) :=
  p.map (R.af ℓ)

end

variable {w : Window R.A} {x : ℕ → Raw R.A} {X : Raw R.A}

abbrev Window.real (w : Window R.A) := w.rational.toReal

abbrev Patch.real (p : Patch w x X) :
    Patch w.real (fun n => (x n).real) X.real :=
  p.rational.toReal

abbrev Window.finite (w : Window R.A) (ℓ : Nat.Primes) := w.rational.toFinite ℓ

abbrev Patch.finite (p : Patch w x X) (ℓ : Nat.Primes) :
    Patch (w.finite ℓ) (fun n => (x n).finite ℓ) (X.finite ℓ) :=
  p.rational.toFinite ℓ

variable {y : ℕ → Raw R.A} {Y : Raw R.A}
    {p : Patch w x X} {q : Patch w y Y}
    {f : ∀ n, x n ⟶ y n} {F : X ⟶ Y}

lemma Patch.Has.rational (h : p.Has q f F) :
    p.rational.Has q.rational (fun n => (f n).rational) F.rational :=
  h.map _

lemma Patch.Has.real (h : p.Has q f F) :
    p.real.Has q.real (fun n => (f n).real) F.real :=
  h.rational.map _

lemma Patch.Has.finite (h : p.Has q f F) (ℓ : Nat.Primes) :
    (p.finite ℓ).Has (q.finite ℓ) (fun n => (f n).finite ℓ) (F.finite ℓ) :=
  h.rational.map _

end Pack

namespace Pool

variable (C : Context)

theorem armedRational :
    Armed C.R.W.plotAQ C.R.paletteAQ.live (fun P : Pool C => P.win.rational) := by
  exact armedAQ C

theorem armedReal :
    Armed (P3.Vol.archPlot C.R.W.arch) C.R.paletteReal.live (fun P : Pool C => P.win.real) := by
  exact armedArch C

end Pool

namespace Pack.Aligned

variable {C : Context} {W : Pool C → Window C.R.A}
    {x : Pool C → ℕ → Raw C.R.A} {X : Pool C → Raw C.R.A}
    {p : ∀ P, Patch (W P) (x P) (X P)}
    (hp : Aligned C.R.W.plotA C.R.palette.live W x X p)
include hp

theorem rational :
    Aligned C.R.W.plotAQ C.R.paletteAQ.live (fun P => (W P).rational)
      (fun P n => (x P n).rational) (fun P => (X P).rational)
      (fun P => (p P).rational) :=
  hp.baseChange C.R.W.aAQHom (fun _ _ => C.R.aAQ_mem_aqSupport.mpr)

theorem real :
    Aligned (P3.Vol.archPlot C.R.W.arch) C.R.paletteReal.live (fun P => (W P).real)
      (fun P n => (x P n).real) (fun P => (X P).real)
      (fun P => (p P).real) :=
  hp.rational.baseChange C.R.W.archAQHom (fun _ _ => C.R.mem_aqSupport.mp)

end Pack.Aligned
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
