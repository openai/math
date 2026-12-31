module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Swim

/-!
# Riding a slow cycle in physical coordinates

`Ride` is the analog of `Swim` in physical coordinates; windows use dilations
rather than translations. In addition to `Base`, weak comparison and
regularity, we keep an auxiliary metric. This is a technical input for
porting the correction from the physical chart to the chambers.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

namespace Bichar

/-- Dilation in physical coordinates. -/
def dilate {E : Sort*} (r : ℝ) (f : V 4 → E) (z : V 4) : E := f (r • z)

def Corr.dilate (c : Corr) (r : ℝ) : Corr :=
  ⟨Bichar.dilate r c.fwd, Bichar.dilate r c.bwd⟩

end Bichar

namespace Sphere
open Cyl Bichar Ultra Real Filter
open scoped Topology Matrix.Norms.Elementwise

/-- Physical tracking. As for `Swim`, optionally pass the slow cycle
length `q` as a last parameter (default one cycle per period). -/
structure Ride (n : ℕ) (p : Hy ℕ) (g gb : Hy Fabric) (c : Hy Corr)
    (seed : ℝ → Fabric) (q : Hy ℕ := @p) : Prop
    extends Looping (Cyl.shift p) (Cyl.shift q) where
  periodic : Ev (Echo p g)
  periodic_aux : Ev (Echo p gb)
  periodic_corr : Ev (c.dilate (exp (Cyl.shift p)) = c)
  base_seed (u : ℝ) : Base (seed u)
  even (u : ℝ) : seed (-u) = seed u
  regular : Ev (∀ z ∈ X, ContDiffAt ℝ n g z ∧ ContDiffAt ℝ n gb z ∧ c.Regular n z)
  plus {a : Hy ℝ} {u : ℝ} : Tick (Cyl.shift q) a u →
    Plus uf (fun _ => met (dilate (exp a) g)) (fun _ => c.dilate (exp a)) (met (seed u)) X
  aux {a : Hy ℝ} {u : ℝ} : Tick (Cyl.shift q) a u →
    TendsCOn n uf (fun _ => dilate (exp a) gb) (seed u) X

variable {n : ℕ} {p r : Hy ℕ} {g gb : Hy Fabric} {c : Hy Corr}
  {seed : ℝ → Fabric}

theorem Ride.of_le {m : ℕ} (h : Ride n p g gb c seed r) (hm : m ≤ n) :
    Ride m p g gb c seed r := by
  have hmn : (m : WithTop ℕ∞) ≤ n := by exact_mod_cast hm
  refine { h with regular := ?_, aux := fun ht z hz => (h.aux ht z hz).of_le hmn }
  filter_upwards [h.regular] with i hi z hz
  obtain ⟨hg, hb, hc⟩ := hi z hz
  refine ⟨hg.of_le hmn, hb.of_le hmn, ?_⟩
  filter_upwards [hc] with w hw
  exact ⟨hw.1, fun q hq => ⟨(hw.2 q hq).1.of_le hmn, (hw.2 q hq).2.of_le hmn⟩⟩

end Sphere

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
