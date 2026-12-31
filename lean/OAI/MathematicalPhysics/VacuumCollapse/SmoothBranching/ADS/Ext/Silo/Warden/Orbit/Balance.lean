module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit.Dot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI

/-!
# Exact symmetry for continuous realizations
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit

set_option autoImplicit false

noncomputable section

open ZoomCalc
open Ultra

open scoped Matrix Matrix.Norms.Elementwise
local notation "Raw" => V 4 → Mat 4 4
local notation "Symb" => KV 4 → KMat 4 4
variable [AxK.Theory] [FilterTheory]

lemma balance [Zoom] {f m : K} {fr mr : Hy ℝ}
    (hf : 0 < f) (hm : 0 < m) (r : Reads f fr) (s : Reads m mr)
    (hn : Ev (∃ n : ℕ, (mr : ℝ) = n)) {g : Symb} (l : Lifts g) (t : RepeatsK f g) (a : AxesK m g) :
    ∃ G : Hy (V 4 → Mat 4 4), Models g G ∧
      Ev (Continuous (G : Raw) ∧ Repeats fr G ∧ Axes mr G) := by
  obtain ⟨G, h, c⟩ := l.exists_continuous
  refine ⟨average mr (wrap fr G), models_average hm s hn (models_wrap hf r h t) a, ?_⟩
  exact ((c.and hn).and (s.ev_pos hm)).mono fun he =>
    ⟨continuous_average _ _ (continuous_wrap _ _ he.1.1.1),
      repeats_average _ _ _ (repeats_wrap _ _), axes_average _ he.2 he.1.2⟩

public theorem theory : BalanceTheory where
  cloth := @balance _ _
  scalar := by
    intro _ f m fr mr hf hm r s hn g l t a
    have lift : Lifts (fun x => dot (g x)) := by
      obtain ⟨G, h⟩ := l
      exact ⟨fun x => dot (G x), fun _ hx _ hy => dot_reads (h hx hy)⟩
    obtain ⟨G, h, e⟩ := balance hf hm r s hn lift
      (fun z hz x => congrArg dot (t z hz x)) (dot_axesK a)
    refine ⟨fun x => G x 0 0, ?_, ?_⟩
    · intro x hx y hy
      rw [← dot_zero_zero (g x)]
      exact (h hx hy).entry _ _
    exact e.mono fun d => ⟨d.1.matrix_elem 0 0, fun t ht x =>
      congrArg (fun v : Mat 4 4 => v 0 0) (d.2.1 t ht x),
      fun z hz x => (congrArg (fun v : Mat 4 4 => v 0 0) (d.2.2 z hz x)).trans
        (rot_zero_zero ..)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Warden.Orbit.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit
