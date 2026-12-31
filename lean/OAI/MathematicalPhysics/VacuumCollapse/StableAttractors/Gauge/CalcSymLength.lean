module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

-- internal

/-!
# Length as a symbol

Given a vector-valued symbol, at a point where a positive length controls its size,
the Euclidean length is a symbol at that size. As with `Drift.sqrt`, we can omit
the order zero bound on input and return a bound in terms of the length itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

public section

variable {E ι J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype J]
  {P : Gauge} {k : ℕ∞} {f : ℋ (E → J → ℝ)} {x : ℋ E} {c : ℋ (ι → ℝ)}
  {s : ℋ ℝ} {m : Mask ι}

theorem Sym.length_sq (hf : P.Sym k f x c s m) :
    P.Sym k (fun y => len (f y)^2) x c (s ^ 2) m := /-impl-/ by
  simp only [len_sq]
  exact .sum _ fun i _ => (hf.apply i).pow 2

theorem Drift.length (hf : P.Drift k f x c s m) (h : P.Dom s (len (f x)))
    (hp : Ev (0 < len (f x))) :
    P.Sym k (fun y => len (f y)) x c (len (f x)) m := /-impl-/ by
  have u := (hf.mono h).sym (.of_le (Ev.all ((norm_le_len _).trans (le_abs_self _))))
  simpa only [Real.sqrt_sq (len_nonneg _)] using
    u.length_sq.drift.sqrt .refl (hp.mono fun h => pow_pos h 2)

theorem Sym.length (hf : P.Sym k f x c s m) (h : P.Dom s (len (f x)))
    (hp : Ev (0 < len (f x))) :
    P.Sym k (fun y => len (f y)) x c s m := /-impl-/
  (hf.drift.length h hp).mono hf.val.len

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
