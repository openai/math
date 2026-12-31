module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.EffDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Config
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.ParadeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear

-- internal

/-!
# Cycles as reduction backgrounds

Anchor and gas hypotheses for the solver (`Troupe`) and for reduction
at the macro family. Supports the `Circuit` setup in Troupe.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

public section
noncomputable section

open scoped Price

open Red
open scoped FastGear -- internal

lemma lip_range : 0 < lip ∧ lip < 1 := /-impl-/ by
  unfold lip
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))⟩

theorem Cyclic.stable {n m : ℕ} {k : ℋ ℕ} {D : Set (X 4)}
    {x : ℋ (X 4 → Frame)} {t : ℋ (X 4)} {e d : ℝ}
    (h : Cyclic n k D x) (hk : Ev (0 < k)) (ht : Ev (t ∈ D))
    (lo : 20 ≤ m) (hi : m ≤ n + 500)
    (pos : 0 < e) (gap : e < d) (lt : d < 1) :
    Gear.Bounded k m (x t) ∧ Roomy m k (x t).g ∧ Moored m k ⟨e, d, (x t).g⟩ := /-impl-/ by
  have b := h.bounded t ht
  have sy : Ev (x t).g.Symm := by
    evt [h.reg, ht] with r ht
    exact (r t ht).2.1.1
  have strip (i : ℋ ℤ) {s : ℝ} (l : s ≤ 10 * n + 50000) :
      ∃ u, Usable n u ∧ Gear.Has 1 s u.g ∧
        Gear.StripLim s (Gear.scale (2 ^ i) (x t).g) u.g := by
    obtain ⟨u, a, f⟩ := h.lim t ht i
    exact ⟨u, a, (a.has 1).fst.fst.lower l,
      (f.lower (b.has.mono fun c => (c.patch i).punc) (a.has 0) l).fst.fst⟩
  have l : (m : ℝ) + 1 ≤ 10 * n + 50000 := by price only [hi]
  have z : (fuel m : ℝ) ≤ 10 * n + 50000 := by unfold fuel; price only [hi]
  refine ⟨b.lower (by price only [hi]), Roomy.of_strip lo hk (b.fst.fst.lower l).has sy ?_,
    Moored.of_strip pos gap lt hk (b.fst.fst.lower z).has sy ?_⟩
  · intro i
    obtain ⟨_, a, r, f⟩ := strip i l
    exact ⟨_, r, a.temporal, gentle_lower a.gentle (by price only [hi]), f⟩
  · intro i
    obtain ⟨_, a, r, f⟩ := strip i z
    exact ⟨_, r, a.temporal, a.pole, f⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
