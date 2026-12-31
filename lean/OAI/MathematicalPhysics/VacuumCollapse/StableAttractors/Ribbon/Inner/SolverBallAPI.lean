module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverApprox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverApprox -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverEvolution -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid

-- internal

/-!
# Invariance of the ball

Interface between the invariant ball estimates (see Evolution et al.) and
the fixed point construction (GraphAPI). Besides invariance we get a power
gain `R0^(−.02)` around the center (the chief TT wave).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false

public noncomputable section

open ER

open scoped Dominance

lemma approx_eq (n : ℕ) (s : Span) (g : Tube) (b : Incoming) :
    approx n s g b = (iterate s g b n).toFields := /-impl-/ by exact rfl

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [fι : Fintype ι]
  {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {b : ℋ (P → Incoming)} {q : ℋ (P → State)}

omit fι in
theorem center_clean (_k : Kit T p g b) : Ev (∀ v, Clean (center T g b v)) := /-impl-/
  Ev.all fun _ => initial_clean ..

include fι

theorem center_bounds (k : Kit T p g b) :
    T.Bounds p (fun v => (center T g b v).toFields) := /-impl-/ by
  constructor
  · refine h_mono (h_clm k.chief_h onlyTTL) ?_
    intro _ _
    unfold carrier Test.hRad
    dominance +defeq only [k.valid.sep]
  · simp only [center, initial, defect_onlyTT]
    exact fun _ _ _ _ => Gauge.Sym.zero
  · simp only [center, initial, nn_defect, defect_onlyTT, Pi.zero_apply]
    exact fun _ _ _ _ => Gauge.Sym.zero
  · exact fun _ _ _ _ => Gauge.Sym.zero
  · exact fun _ _ _ => Gauge.Sym.zero

theorem one_step (k : Kit T p g b) (h : Trial T p g b q) :
    Ev (∀ v, Clean (nextState T g b q v)) ∧
      Close T p (nextState T g b q) (center T g b) (T.s.R0 ^ (-0.02 : ℝ)) := /-impl-/ by
  have c : Crew T p g b q := ⟨k, h⟩
  exact ⟨c.next_clean, c.step_close⟩

omit fι

/-! ## Angle slices

For interpolation and patching we use actual (not totalized-default)
vanishing of angular means, available from cleanliness and carrier bounds.
-/

open Filter Topology

lemma initial_continuous (s : Span) (g : Tube) (b : Incoming) (x : X 4) :
    Continuous (fun ψ => (initial s g b).h (x, ψ)) := /-impl-/ by
  exact onlyTTL.continuous.comp (chief_cont s g b x)

lemma tone_near_of_h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f d : ℋ (P → X 4 × ℝ → E)} {size : ℋ (X 4 → ℝ)} {x : ℋ (X 4)}
    (h : T.H p (fun a y => f a y - d a y) size)
    (hd : ∀ [Cur] a x, Continuous (fun ψ => d a (x, ψ)))
    (hm : Ev (∀ a, Cyc.mean (f a) = 0))
    (hx : T.In x) :
    Ev (∀ᶠ z in 𝓝 (p, x), Cyc.Tone (f z.1) z.2) := /-impl-/ by
  evt [(h_iff.mp h x hx 0).integrable, hm] with hi hm
  filter_upwards [hi] with z hi
  refine ⟨?_, congrFun (hm _) _⟩
  simpa only [sub_add_cancel] using hi.add ((hd z.1 z.2).intervalIntegrable ..)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
