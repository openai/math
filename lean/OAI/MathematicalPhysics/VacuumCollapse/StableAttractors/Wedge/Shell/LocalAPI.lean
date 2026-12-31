module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalProof

-- internal

/-!
# Local residual estimates

ESlow.2–4 building blocks. Facade over `LocalProof`, useful to see just
the shell-facing results and to keep the larger toolkit out of public imports.

Given a regular background B with exact slots (crib hypotheses), at a
cold shell:

* Control cusp and its residual under linearization at B (`quiet`).
* One power of depth lost in applying the linearized operator to a
  general test field (`linF`, via scaled wave bounds). Here we can
  linearize at any g with small controlled deviation from B.
* Quadratic errors, via cruder derivative losses (`shifts`, `quad`).

Also estimates for applying the C-wave operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

set_option autoImplicit false

public section
noncomputable section
open scoped Accelerate

open ER Cyl

variable {n : ℕ} {T : Shell n}

/-- Can spend R/d per derivative to get bounds on the aligned 2-jet. -/
theorem Cradle.shifts (h : T.Cradle)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℋ (X n → X 4 → E)} {s : ℋ ℝ} {k : ℕ∞}
    (hu : T.At (k+2) u s) :
    T.Shifts k u (s * (T.R / T.d)^2) := /-impl-/
  h.shifts' hu

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u f : ℋ (X n → X 4 → E)} {k : ℕ∞} {s w : ℋ ℝ}

/-- Regularity back in aligned variables. -/
theorem At.aligned (h : T.At k u s) : UCAt k (Function.uncurry u) (T.p, T.y) := /-impl-/
  h.aligned'

theorem Shifts.monoSize (h : T.Shifts k u s) (hs : T.G.Dom s w) :
    T.Shifts k u w := /-impl-/
  h.monoSize' hs

/-- To use the perturbative estimates on the regular part itself. -/
theorem Shifts.refl : T.Shifts k (f-f) s := /-impl-/ by
  simp only [sub_self]
  refine ⟨.const _, fun w _ ↦ Gauge.Sym.zero.congr ?_⟩
  exact Ev.all (Filter.Eventually.of_forall fun _ ↦ pds_zero w)

end

namespace Cribs

variable {D : ℋ (X n → Desk T.c)} {B : ℋ (X n → TenF)}
  (h : T.Cribs D B) (hT : T.Cradle)
include h hT

/-- Crib hypotheses give all shell tests on the regular aligned geometry. -/
theorem main : T.Main (fun p ↦ (D p).geom (B p)) := /-impl-/
  h.main' hT

/-- Residual under regular costs at the aligned point. -/
theorem regular_F :
    T.G.Sym ⊤ (fun z : X n × X 4 => (D z.1).F (B z.1) z.2)
      (T.p, T.y) (Sum.elim T.pc (fun _ => T.R)) 1 T.M.left := /-impl-/
  (h.ready hT T.on_y.probe).F.view

/-- Test on a parameter-independent field under regular costs. -/
theorem regular_cF {u : ℋ VecF} {s : ℋ ℝ}
    (hu : T.G.Sym ⊤ u T.y (fun _ => T.R) s) :
    T.G.Sym ⊤ (fun z : X n × X 4 => (D z.1).cF (B z.1) u z.2)
      (T.p, T.y) (Sum.elim T.pc (fun _ => T.R)) (s * T.R^2) T.M.left := /-impl-/ by
  apply (h.ready hT T.on_y.probe).cF (v := fun _ => u)
  constructor
  · evt [hu.uc 2 le_top] with hx
    exact continuousAt_snd.eventually hx.ev_nat
  intro w hw
  apply sym_lift
  apply (hu.pds w le_top).mono
  simpa [Pi.one_def] using (dom_pow_mono hT.reg hw).mul_left s

section Cusp
variable {L : ℋ ℝ} {φ : ℋ (X n → Source.Profile)}
    (hx : T.Lit) (hp : T.Plays L φ)
include hx hp

/-- Incoming cusp of order m, with fixed loss R^W. -/
theorem cusp :
    T.At ⊤ (fun p ↦ (D p).cusp (B p) T.b L (φ p))
      (T.R ^ T.c.W * T.d ^ Source.m T.b) := /-impl-/
  h.cusp' hT hx hp

/-- Its local linearized residual gains much more depth, still fixed loss. -/
theorem quiet :
    T.At ⊤ (fun p ↦ (D p).linF (B p) ((D p).cusp (B p) T.b L (φ p)))
      (T.R ^ (2*T.c.W) * T.d ^ (Source.m T.b + T.c.α * T.c.D / 20)) := /-impl-/
  h.quiet' hT hx hp

end Cusp
variable {g : ℋ (X n → TenF)}

/-- Full quadratic charge on the residual via 2-jet bounds; allows finite order. -/
theorem quad {k : ℕ∞} {s : ℋ ℝ}
    (hg : T.Shifts k (g - B) s) (hs : T.G.Dom s (T.d^2)) :
    T.At k (fun p ↦ (D p).F (g p) - (D p).F (B p) -
      (D p).linF (B p) (g p - B p)) (s^2) := /-impl-/
  h.quad' hT hg hs

/-- Cusp-cancelled nonlinear residue. Charge the quadratic and quiet terms;
the linear term on the noncusp deviation r is left for separate treatment. -/
theorem residue {L : ℋ ℝ} {φ : ℋ (X n → Source.Profile)}
    (hx : T.Lit) (hp : T.Plays L φ)
    {k : ℕ∞} {s t : ℋ ℝ}
    (hg : T.Shifts k (g - B) s) (hs : T.G.Dom s (T.d^2))
    {r : ℋ (X n → TenF)}
    (hr : Ev (∀ p, g p - B p = (D p).cusp (B p) T.b L (φ p) + r p))
    (hquad : T.G.Dom (s^2) t)
    (hquiet : T.G.Dom (T.R ^ (2*T.c.W) * T.d ^ (Source.m T.b + T.c.α * T.c.D / 20)) t) :
    T.At k (fun p ↦ (D p).F (g p) - (D p).F (B p) -
      (D p).linF (B p) (r p)) t := /-impl-/ by
  have ready := h.ready hT (hT.probe (k := k))
  have cusp := hT.shifts (k := ⊤) (h.cusp hT hx hp)
  refine (((h.quad hT hg hs).mono hquad).add
    (((h.quiet hT hx hp).mono hquiet).lower le_top)).congr ?_
  evt [hr, ready.aligned, ready.temporal_germ, hg.jet.reg, cusp.jet.reg] with e a b d u
  filter_upwards [a, b, d, u] with z a b d u
  have ez : r z.1 = (g-B) z.1 - (D z.1).cusp (B z.1) T.b L (φ z.1) := by
    rw [Pi.sub_apply, e, add_sub_cancel_left]
  dsimp only [Function.uncurry, Pi.sub_apply]
  rw [ez, a.linF_sub b d u]
  exact (sub_add ..).symm

/-- Changing background in a C-wave check. -/
theorem diff_cF {s w : ℋ ℝ} {u : ℋ (X n → VecF)}
    (hg : T.Shifts ⊤ (g - B) s) (hs : T.G.Dom s (T.d^2))
    (hu : T.Shifts ⊤ u w) :
    T.At ⊤ (fun p ↦ (D p).cF (g p) (u p) -
      (D p).cF (B p) (u p)) (s * w) := /-impl-/
  h.diff_cF' hT hg hs hu

variable (hg : T.Shifts ⊤ (g - B) (T.d^2))
include hg

/-- WaveInput for local linearization at g, with B axis coefficients. -/
theorem eWave :
    T.WaveInput (fun p ↦ (D p).geom (g p))
      (fun p ↦ (D p).geom (B p))
      (fun p ↦ (D p).eWave (g p)) (fun p ↦ (D p).eAxis (B p)) := /-impl-/
  h.eWave' hT hg

/-- Applying that linearization costs just R²/d, not (R/d)². -/
theorem linF {s : ℋ ℝ} {u : ℋ (X n → TenF)} (hu : T.At ⊤ u s) :
    T.At ⊤ (fun p ↦ (D p).linF (g p) (u p)) (s * T.R^2 / T.d) := /-impl-/
  h.linF' hT hg hu

/-- Likewise for C-wave. -/
theorem cWave :
    T.WaveInput (fun p ↦ (D p).geom (g p))
      (fun p ↦ (D p).geom (B p))
      (fun p ↦ (D p).cWave (g p)) (fun p ↦ (D p).cAxis (B p)) := /-impl-/
  h.cWave' hT hg

theorem cF {s : ℋ ℝ} {u : ℋ (X n → VecF)} (hu : T.At ⊤ u s) :
    T.At ⊤ (fun p ↦ (D p).cF (g p) (u p)) (s * T.R^2 / T.d) := /-impl-/
  h.cF' hT hg hu

end Cribs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
