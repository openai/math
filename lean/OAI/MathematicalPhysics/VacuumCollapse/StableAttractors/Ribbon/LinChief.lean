module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinConditions
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinDiffraction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.FlowCongr -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinElementary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinStage

-- internal

/-!
# Further estimates on the propagated waist profile

Diffraction (ERays) and exact locality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

public noncomputable section

open Filter
open scoped Topology

-- begin internal

open MeasureTheory LImpl.Para

private lemma evolve_congr {q q' : Quad} {B h u r t : ℝ} {f g : X 2 → ℂ}
    (hq : ∀ τ ∈ Set.uIcc r t, ∀ᶠ σ in 𝓝 τ,
      q.M (u, σ) = q'.M (u, σ) ∧ q.L (u, σ) = q'.L (u, σ) ∧ q.N (u, σ) = q'.N (u, σ))
    (hf : ∀ y, ‖y‖ ≤ B^2 + 2 → f y = g y) (Y : X 2) :
    evolve q B h u r t f Y = evolve q' B h u r t g Y := by
  have hs (s : ℝ) (hs : s ∈ Set.uIcc r t) : q.S u r s = q'.S u r s := by
    apply Ode.prop_restrict
    intro τ hτ
    filter_upwards [hq τ (Set.uIcc_subset_uIcc_left hs hτ)] with σ hσ
    apply ContinuousLinearMap.ext
    intro v
    simp only [Quad.ham_apply, hσ.1, hσ.2.1, hσ.2.2]
  have ha : amp q h u r t = amp q' h u r t := by
    unfold amp
    apply congrArg
    apply intervalIntegral.integral_congr
    intro τ hτ
    obtain ⟨hm, hl, _⟩ := (hq τ hτ).self_of_nhds
    rw [logRate, logRate, hs τ hτ, hm, hl]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro a ha'
  have hl : localize f a = localize g a := by
    funext x
    unfold localize
    by_cases hx : 2 ≤ ‖x‖
    · rw [window_zero hx]; simp
    · rw [hf _ ((norm_add_le a x).trans
        (add_le_add (mem_closedBall_zero_iff.mp ha') (le_of_not_ge hx)))]
  simp only [term, packet, hs t Set.right_mem_uIcc, ha, hl]

-- end internal

/-- Depends only on a germ along the axial segment and a transverse disk around the axis. -/
theorem Lead.chief_congr {h h' : Lead ℂ} (s : Span) (r : ℝ) (x : X 4)
    {b b' : X 3 → ℂ}
    (hh : ∀ t ∈ Set.uIcc r (x 3), ∀ᶠ τ in 𝓝 t,
      let z := (x 0, τ)
      h.M z = h'.M z ∧ h.L z = h'.L z ∧ h.N z = h'.N z ∧ h.D z = h'.D z)
    (hb : ∀ y : X 2, ‖y‖ ≤ s.B ^ 2 + 2 →
      b (Fin.cons (x 0) (s.ℓ • y)) = b' (Fin.cons (x 0) (s.ℓ • y))) :
    h.chief s r b x = h'.chief s r b' x := /-impl-/ by
  have ht : h.trans (x 0) r (x 3) = h'.trans (x 0) r (x 3) := by
    apply Ode.prop_restrict
    intro τ hτ
    filter_upwards [hh τ hτ] with σ hσ
    rw [Lead.transGen, Lead.transGen, hσ.2.1, hσ.2.2.2]
  unfold Lead.chief LImpl.Para.chief
  rw [ht]
  apply congrArg
  unfold evolveTube
  exact evolve_congr (fun τ hτ ↦ (hh τ hτ).mono fun _ hz ↦
    ⟨hz.1, hz.2.1, hz.2.2.1⟩) hb _

theorem Lead.chief_zero (h : Lead ℂ) (s : Span) (r : ℝ) (x : X 4)
    {b : X 3 → ℂ}
    (hb : ∀ y : X 2, ‖y‖ ≤ s.B ^ 2 + 2 → b (Fin.cons (x 0) (s.ℓ • y)) = 0) :
    h.chief s r b x = 0 := /-impl-/ by
  rw [Lead.chief_congr (h' := h) (b' := fun _ ↦ 0) s r x
    (fun _ _ ↦ .of_forall fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩) hb]
  simp [Lead.chief, LImpl.Para.chief, evolveTube, evolve, term, Torus.ft, localize]

namespace Test
open scoped Dominance Est EvRW

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {T : Test ι} {p : ℋ P} {H : ℋ (P → Lead ℂ)}

/-- Dispersive bound. After scaling and removing the scalar transport, `waist_profile`
gives a thin direction and intensity decay with gain equal to area scale
`‖det P‖`; `Ellipse.dispersion` lower bounds that scale in terms of Jacobi fields. -/
theorem Ready.diffraction (h : T.Ready p H) (hv : T.Valid)
    {b : ℋ (X 3 → ℂ)} {A W u r t : ℋ ℝ}
    (hr : T.In (axisPt (u, r))) (ht : T.In (axisPt (u, t)))
    (hw : T.K.g.Dom ((H p).trans u r t) W)
    (hb : ∀ y : ℋ (X 2), ∀ n : ℕ, T.K.g.Sym ⊤
      (fun z : X 2 ↦ b (Fin.cons u (T.s.ℓ • z))) y (fun _ ↦ 1) (A / (1 + ‖y‖)^n)) :
    Diffraction T.K T.s.B ((H p).jacobi u r t) (A * W)
      (fun y ↦ (H p).chief T.s r b (ixt u (T.s.ℓ • y) t)) := /-impl-/ by
  change Diffraction _ _ _ _ (fun y ↦ chief (H p) T.s r b (waist T.s u t y))
  have g := goodRay hv h hr ht
  have e : Ellipse T.K.g T.s.B ((H p).S u r t) :=
    ⟨by dominance only [hv.B_wide], h.ray hr ht, g.mono fun g ↦ g.frame⟩
  obtain ⟨n, a, c, d⟩ := waist_profile (f := fun y ↦ b (cross T.s u y)) hb e g
  refine ⟨_, n, e.nz.mono (fun h ↦ norm_pos_iff.mpr h), e.dispersion,
    by dominance only [e.det], a, c, fun y _ ↦ ?_⟩
  have w' : T.K.g.Dom ((H p).trans u r t 1) W := by
    est_core
    dominance only
  have eq := hv.ℓ_pos.mono (fun h ↦ chief_waist h.ne' (H p) r b u t y)
  evrw [eq]
  dominance +defeq only [w', d y]

end Test

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
