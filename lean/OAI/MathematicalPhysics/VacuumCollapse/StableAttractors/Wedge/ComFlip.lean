module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcFlip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym

-- internal

/-!
# Passing derivatives through comoving coordinates

Flip (coordinate change) and row-costed Jacobian estimate.
For instance, in a shell (depth ≤ 1), take row costs to be inverse
physical scales. If each row cost times corresponding comoving
derivative cost is at most L, then via the Flip calculus, one aligned
derivative costs at most L (while keeping comoving symbol bounds).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

public section
noncomputable section

open scoped EvRW

open Gauge Filter

variable {o : ℋ (X 3)} {b : ℋ Cyl.Rates} {c : ℋ ℝ} {x : ℋ (X 4)}
  {G : Gauge} {cap β : ℋ (Fin 4 → ℝ)}

theorem com_flip {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : ℋ P} :
    Flip p x (fun _ => com o b c) (fun _ => uncom o b c) := /-impl-/
  ⟨UCAt.of_ev (Ev.all ((com_reg _ _ _ _).comp _ contDiffAt_snd)),
   UCAt.of_ev (Ev.all ((uncom_reg _ _ _ _).comp _ contDiffAt_snd)),
   Ev.all (Eventually.of_forall fun _ => uncom_com ..),
   Ev.all (Eventually.of_forall fun _ => com_uncom ..)⟩

/-- For Jacobian row costs β dominating inverse expansion factors,
comoving prices `cap`, both dominating 1. Assume spatial position
bounded in comoving; fixed rates. -/
theorem sym_pd_uncom
    (hb : ∃ r : Cyl.Rates, Ev (b = r)) (hx : G.Dom (X.tail x) 1)
    (hc : ∀ i, G.Dom (1 : ℋ ℝ) (cap i))
    (hone : ∀ i, G.Dom (1 : ℋ ℝ) (β i))
    (hscale : ∀ i, G.Dom (depth b c (x 0) ^ (-wt b i)) (β i.succ))
    (i j : Fin 4) :
    G.Sym ⊤ (fun y => pd i (uncom o b c) (com o b c y) j) x cap (β j) := /-impl-/ by
  obtain ⟨r, hr⟩ := hb
  cases i using Fin.cases with
  | zero =>
    apply Sym.mono (s := 1) _ (hone j)
    simp only [pd_uncom_time, uncom_com]
    cases j using Fin.cases with
    | zero => exact .fixed 1
    | succ i =>
      have hs : G.Sym ⊤ (fun y => y i.succ) x cap 1 :=
        (Drift.coord_self i.succ (by simpa using hc i.succ)).sym (hx.clm (.proj i))
      have hk := (Sym.fixed (-r.κ)).mul ((Sym.fixed (wt r i)).mul hs)
      evrw [← hr] at hk
      simpa only [one_mul] using! hk
  | succ i =>
    simp only [pd_uncom_succ, time_com]
    by_cases e : j = i.succ
    · subst j
      simp only [Pi.single_eq_same]
      have hk := sym_depth_first G r c x (-wt r i)
      evrw [← hr] at hk
      exact (hk.cost (fun j => (Dom.const _).trans (hc j))).mono (hscale i)
    · simp only [Pi.single_eq_of_ne e]
      exact .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
