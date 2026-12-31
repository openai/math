module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Symbols on X

Assembly and slicing. In particular `Fits.xcons` builds a Fits when
transporting estimates with different spatial and temporal costs; it
doesn't have to divide by them. `Sym.xcons`, `Drift.xcons` are for a
common size (see also est rules).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

public section

variable {P : Gauge} {k : ℕ∞} {s : ℋ ℝ}
  {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {d : ℋ (Fin (n+1) → ℝ)}

section

variable [Axes E ι]
  {x : ℋ E} {c : ℋ (ι → ℝ)} {m : Mask ι}
  {f : ℋ (E → ℝ)} {g : ℋ (E → X n)}

theorem Sym.xcons (hf : P.Sym k f x c s m) (hg : P.Sym k g x c s m) :
    P.Sym k (fun y => X.cons (f y) (g y)) x c s m := /-impl-/
  (hf.prodMk hg).clm (X.consEquiv _).toContinuousLinearEquiv.toContinuousLinearMap

theorem Drift.xcons (hf : P.Drift k f x c s m) (hg : P.Drift k g x c s m) :
    P.Drift k (fun y => X.cons (f y) (g y)) x c s m := /-impl-/
  (hf.prodMk hg).clm (X.consEquiv _).toContinuousLinearEquiv.toContinuousLinearMap

section
variable {F κ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
  {a : ℋ (κ → ℝ)}

theorem Fits.coord {u : ℋ (E → F)} (h : P.Fits k u x c a m) (j : κ) :
    P.Fits k (fun y => Axes.coord j (u y)) x c (fun _ => a j) m := /-impl-/
  .of_scaled (h.uc.clm _) (fun _ => h.scaled j)

theorem Fits.pi [Fintype κ] [DecidableEq κ] {u : ℋ (E → κ → ℝ)}
    (h : ∀ j, P.Fits k (fun y => u y j) x c (fun _ => a j) m) :
    P.Fits k u x c a m := /-impl-/
  .of_scaled (.pi fun j => (h j).uc) (fun j => (h j).scaled ())

end

theorem Fits.xcons (hf : P.Fits k f x c (fun _ => d 0) m)
    (hg : P.Fits k g x c (X.tail d) m) :
    P.Fits k (fun y => X.cons (f y) (g y)) x c d m := /-impl-/ by
  refine .pi (Fin.cases ?_ ?_)
  · simpa only [X.cons_zero] using hf
  · intro i; simpa only [X.cons_succ] using! hg.coord i

theorem Fits.xtail {u : ℋ (E → X (n+1))} (h : P.Fits k u x c d m) :
    P.Fits k (fun y => X.tail (u y)) x c (X.tail d) m := /-impl-/
  .pi fun j => h.coord j.succ

end

variable {y : ℋ (X n)}

theorem Fits.xslice (t : ℋ ℝ) : P.Fits k (X.cons t) y (X.tail d) d := /-impl-/
  .xcons (.const t) .id

theorem Sym.xslice {t : ℋ ℝ} {f : ℋ (X (n+1) → E)} (hf : P.Sym k f (X.cons t y) d s) :
    P.Sym k (f ∘ X.cons t) y (X.tail d) s := /-impl-/
  hf.comp (.xslice _)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
