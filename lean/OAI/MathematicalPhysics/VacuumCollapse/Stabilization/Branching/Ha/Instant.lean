module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Instant

open scoped Names

open_stabilization_methods

/-! Locality of the physical acceleration and Sobolev prerequisites. -/

set_option autoImplicit false

public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {l : Machine I} {c : Shop} {T : Set ℝ} {r t : ℝ}
  {u : Ground (I → ℝ)}

variable (I) in
def re : LC I ℂ →L[ℝ] LC I ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun x := (x.1, fun i => (x.2.1 i).map Complex.re, x.2.2.map Complex.re)
    map_add' _ _ := rfl
    map_smul' a x := by
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_) <;>
        exact Matrix.ext fun _ _ => Complex.smul_re _ _
  }

theorem re_w (l : Machine I) (t : ℝ) : re I ∘ l.w t = l.lc t := by rfl

theorem lc_mem (h : l.Ready c r T) (ht : t ∈ T) : (torGauge (sob 6)).mem (l.lc t) := by
  obtain ⟨_, h⟩ := h
  have hr : 6 ≤ r := le_trans (by norm_num [Machine.threshold]) h.reg
  rw [← re_w]
  exact ⟨_, ((h.path.tor t ht).wmono (Phase.sob_mono hr)).clm _⟩

theorem jet_mem [RegAPI] (hu : u.Class 2 T)
    (hw : (Wave 20 T).mem u) (ht : t ∈ T) :
    (torGauge (sob 6)).mem (u.j2x t) := by
  obtain ⟨_, hw⟩ := hw
  obtain ⟨ha, hb⟩ := Phase.gauge_of_le (hw.pair _ ht) (show (6 : ℝ) + 2 ≤ 20 by norm_num)
  rw [show (6 : ℝ)+2-1 = 6+1 by norm_num] at hb
  exact ⟨_, tor_j2x ha hb hu ht⟩

variable [ParaPhysAPI] {O : Set (V 3)}
open SmoothBranching.Micro.WaveChoice Branching.Micro.WaveChoice

theorem term_local
    {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : Option (ParaCfg 3)} {a : V 3 → G} {f : V 3 → E}
    (h : ∀ c, m = some c → c.stencil.Inward O)
    (L : G →L[ℝ] E →L[ℝ] F) (p : E →ₗ[ℝ] E)
    (ha : (torGauge (sob 6)).mem a) (hf : (torGauge (sob 6)).mem f)
    (hz : EqOn a 0 O ∨ EqOn f 0 O) :
    EqOn (physMul m (L ∘ a) (p ∘ f)) 0 O := by
  have hz' : EqOn (L ∘ a) 0 O ∨ EqOn (p ∘ f) 0 O := by
    refine hz.imp ?_ ?_ <;> intro h x hx <;> rw [Function.comp_apply, h hx, Pi.zero_apply, map_zero]
    all_goals rfl
  cases m with
  | none =>
    intro x hx
    change (L ∘ a) x ((p ∘ f) x) = 0
    rcases hz' with ha | hf
    · rw [ha hx]; rfl
    · rw [hf hx, Pi.zero_apply, map_zero]
  | some c =>
    obtain ⟨_, ha : TorBall ..⟩ := ha
    obtain ⟨_, hf : TorBall ..⟩ := hf
    have hi := h c rfl
    exact ParaPhysAPI.phys_local c (hi.mono subset_closure) hi.torOpen
      (by norm_num) (by norm_num)
      ⟨_, ha.clm L⟩ ⟨_, hf.clm p.toContinuousLinearMap⟩ hz'

theorem accel_local {w : WaveChoice 3} {a : V 3 → LC I ℝ} {f : V 3 → Jet2 (I → ℝ)}
    (h : ∀ c d, w = .para c d → c.stencil.Inward O ∧ d.stencil.Inward O)
    (ha : (torGauge (sob 6)).mem a) (hf : (torGauge (sob 6)).mem f)
    (hz : EqOn a 0 O ∨ EqOn f 0 O) :
    EqOn (w.physAccel a f) 0 O := by
  have hm : ∀ c, w.mainT = some c → c.stencil.Inward O := by
    cases w with
    | actual => rintro _ ⟨⟩
    | para c d => rintro _ ⟨⟩; exact (h _ _ rfl).1
  have hp : ∀ c, w.potT = some c → c.stencil.Inward O := by
    cases w with
    | actual => rintro _ ⟨⟩
    | para c d => rintro _ ⟨⟩; exact (h _ _ rfl).2
  intro x hx
  rw [physAccel_apply, Pi.neg_apply, Pi.add_apply,
    term_local hm _ _ ha hf hz hx, term_local hp _ _ ha hf hz hx,
    Pi.zero_apply, add_zero, neg_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Instant
