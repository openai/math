module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.RepeatedWeight
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.LocalTrace
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# The physical envelope on a periodic cover

A period gap of four times the lab cap suffices. Within the ball used for
measurements in any epoch, the weight agrees exactly with the one-center
weight. At other copies one uses translation invariance.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery

open Set
open scoped FastVector

open OAI.Analysis.Calculus.JetBounds

/-- The period group used throughout the run. -/
structure Cover (p : Param) where
  periods : AddSubgroup R3
  gap : Separated periods (4 * p.R)

namespace Cover

variable {p : Param} (L : Cover p)

/-- Trivial period group for the whole-space problem. -/
def whole (p : Param) : Cover p := ⟨⊥, .bot _⟩

def weight (e : Epoch) := (p.weightRadius e).repeatedWeight L.gap
def core := p.core.repeatedWeight L.gap

/-- An initial test over all translates of the seed. -/
structure Start (u : R3 → R3) : Prop where
  jet : ∀ x, JetBoundAt p.k 1 (L.core x) u x (p.P / L.core x)
  sharp : ∀ x, JetBoundAt 1 1 (L.core x) u x (p.Q / 2 / L.core x)

/-- Periodicity under all our translations. -/
def Periodic {α : Type*} (f : R3 → α) := ∀ (g : L.periods) x, f (x - g) = f x

theorem whole_periodic {α : Type*} (f : R3 → α) : (whole p).Periodic f := by
  intro g x
  rw [AddSubgroup.mem_bot.mp g.property, sub_zero]

theorem repeated_bot (r : Radius) (x) : r.repeated ⊥ x = r x := by
  rw [Radius.repeated, AddSubgroup.mem_bot.mp (r.index ⊥ x).property, sub_zero]

theorem whole_weight (e) (x) : (whole p).weight e x = p.weightRadius e x :=
  repeated_bot _ _

theorem whole_core (x) : (whole p).core x = p.core x := repeated_bot _ _

theorem start_whole {u} (h : p.Start u) : (whole p).Start u where
  jet x := by rw [whole_core]; exact h.jet x
  sharp x := by rw [whole_core]; exact h.sharp x

theorem half_gap : Separated L.periods (2 * p.R) :=
  L.gap.mono (by linarith [p.one_le_R])

/-- Every jet bound at a translate holds with the same constant. -/
theorem Periodic.jet {L : Cover p} {u : R3 → R3} (h : L.Periodic u)
    {k r M x} (g : L.periods) (j : JetBoundAt k 1 r u (x - g) M) :
    JetBoundAt k 1 r u x M := by
  rw [sub_eq_neg_add] at j
  have eq : (fun y => u (-(g : R3) + y)) = u := by
    simpa only [sub_eq_neg_add] using funext (h g)
  rw [← eq]
  exact j.shift

/-- Lift a comparison of one-center radii to a comparison of repeated weights. -/
theorem weight_mono {a b : Radius} (cap : a.cap = p.R) (h : ∀ x, a x ≤ b x) (x) :
    a.repeated L.periods x ≤ b.repeated L.periods x :=
  b.le_repeated _ fun g => (a.repeated_le (by rw [cap]; exact L.half_gap) x g).trans (h _)

theorem initial (x) : L.weight .initial x = L.core x := by
  have h y : p.weightRadius .initial y = p.core y := by
    simp [Param.weight_eq, Epoch.initial, Param.core_eq, Param.hill]
  exact le_antisymm (L.weight_mono rfl (fun y => (h y).le) x)
    (L.weight_mono rfl (fun y => (h y).ge) x)

theorem local_weight {e : Epoch} (len : e.f.l ≤ 1) {x} (hx : d x ≤ p.R) :
    L.weight e (e.f.space x) = min p.R (e.f.l * p.hill x) := by
  rw [← Param.weight_space]
  apply (p.weightRadius e).repeated_eq_self L.half_gap le_rfl
  change ‖e.f.space x - e.f.c‖ + p.R ≤ 2 * p.R
  rw [← dist_eq_norm, Frame.dist_space_center, two_mul]
  gcongr
  exact (mul_le_of_le_one_left (norm_nonneg _) len).trans
    ((le_add_of_nonneg_left zero_le_one).trans hx)

theorem core_fits {e : Epoch} (len : e.f.l ≤ 1) {x} (hx : d x ≤ p.R) :
    e.f.l * p.core x ≤ L.weight e (e.f.space x) := by
  rw [L.local_weight len hx]
  have a := mul_le_of_le_one_left (p.core.pos x).le len
  exact le_min (a.trans (p.core.le_cap x))
    (mul_le_mul_of_nonneg_left (by rw [p.core_eq]; exact min_le_right ..) e.f.pos.le)

end Cover

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery
