module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs

/-! # Instance for width calculus with phase variables -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

instance [TorusTheory] : KModel Phase where
  dist := by
    obtain ⟨g, ⟨r,hr⟩, h⟩ := Phase.exists_size
    refine ⟨fun x => g (x.1 - x.2),
      ⟨fun x => r (x.1 - x.2), fun _ _ _ hx => hr (Set.mem_univ _) (hx.fst.sub hx.snd)⟩,
      ?_, fun _ _ _ => h _ _⟩
    intro x y
    change g (x-y) = 0 ↔ _
    constructor
    · intro e
      exact eq_of_price fun p => (h _ p).mp (e.symm ▸ Price.zero)
    · rintro rfl
      exact zero_of_price fun p => (h _ p).mpr (by rw [sub_self]; exact Price.zero)
  crop p s hs := by
    obtain ⟨q,hq⟩ := Phase.exists_price_compact hs
    obtain ⟨t,ht,ht'⟩ := Phase.exists_compact (min p q)
    refine ⟨t,ht,?_⟩
    rintro y ⟨x,hx,h⟩
    have h' : High p (y-x) := h
    refine ht' _ ?_
    exact sub_add_cancel y x ▸
      (h'.price.mono (min_le_left ..)).add ((hq _ hx).mono (min_le_right ..))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
