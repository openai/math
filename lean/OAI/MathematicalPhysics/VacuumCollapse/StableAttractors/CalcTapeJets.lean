module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Jets and estimates on the tape

`tape n f` packages all partial derivatives up to order n.
Here we record how it transforms under translation, limits,
and isotropic symbol estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open Filter Topology

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma tape_comp_add_right (n : ℕ) (f : E → F) (a x : E) :
    tape n (fun y => f (y + a)) x = tape n f (x + a) := /-impl-/
  funext fun _ => congrFun (pds_comp_add_right ..) x

lemma Extensions.Function.Periodic.tape_jet {f : E → F} {a : E} (h : Function.Periodic f a)
    (n : ℕ) : Function.Periodic (tape n f) a := /-impl-/ by
  intro x
  rw [← tape_comp_add_right, funext h]

variable {f : ℋ (E → F)} {x : ℋ E} {k l : ℕ∞} {n : ℕ}

namespace CvJet
variable {g : E → F} {y : E}

lemma tape_lim_of_le (h : CvJet k f x g y) (hn : n ≤ k) :
    Cv (tape n f x) (tape n g y) := /-impl-/
  tendsto_pi_nhds.mpr fun w => h.cv w.1 ((Nat.cast_le.mpr w.2).trans hn)

variable [Fintype ι]

lemma tape_dist_le {p : ℋ (E → F)} {z : ℋ E} {ε : ℝ}
    (h : CvJet n f x g y) (hp : CvJet n p z g y) (he : 0 < ε) :
    Ev (dist (tape n f x) (tape n p z) ≤ ε) := /-impl-/
  ((h.tape_lim_of_le le_rfl).dist (hp.tape_lim_of_le le_rfl)).eventually
    (ge_mem_nhds (by rwa [dist_self]))

lemma tape_jet (h : CvJet k f x g y) (hn : l+n ≤ k) :
    CvJet l (tape n f) x (tape n g) y := /-impl-/
  pi fun w => h.pds w.1 ((add_le_add le_rfl (Nat.cast_le.mpr w.2)).trans hn)

end CvJet

namespace Gauge.Sym
open scoped Dominance
variable [Fintype ι] {G : Gauge} {R s : ℋ ℝ}

/-- Tape of length n costs at most n derivatives. -/
lemma tape_iso (h : G.Sym k f x (fun _ => R) s) (hR : G.Dom (1 : ℋ ℝ) R)
    (hn : l+n ≤ k) :
    G.Sym l (tape n f) x (fun _ => R) (s * R^n) := /-impl-/ by
  apply pi
  rintro ⟨w, hw⟩
  refine (h.pds w ((add_le_add le_rfl (Nat.cast_le.mpr hw)).trans hn)).mono ?_
  simp only [List.map_const', List.prod_replicate]
  dominance only [hR, hw]

lemma tape_unit_cost (h : G.Sym k f x 1 s) (hn : l+n ≤ k) :
    G.Sym l (tape n f) x 1 s := /-impl-/ by
  simpa only [one_pow, mul_one] using! tape_iso (R := 1) h .refl hn

end Gauge.Sym

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
