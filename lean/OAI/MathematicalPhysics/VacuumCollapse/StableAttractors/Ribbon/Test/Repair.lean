module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinConditions
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCyc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.LinTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonLinOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinBox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Auxiliary linear repair

EAux: auxiliary wave solve in one ribbon. Use a scalar Edge step (trivial grading)
on the mean, and the paraxial solver on oscillations. Both gain the same small
factor, and we use a common size envelope for them. Neumann iteration and saturation
leave arbitrarily small residual and one slow remainder (`solve`).

Used on local operator-change forcings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.Repair

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

open scoped Dominance Sat.Tactic

open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (T : Test (Fin 0))

/-- Forcing split. Only ask pointwise vanishing of the zero mode. -/
structure Input (A : ℋ (X 4 → ℝ)) (f : ℋ (X 4 → E)) (g : ℋ (X 4 × ℝ → E)) : Prop where
  steady : T.Edg (0 : ℋ (X 0)) (fun _ ↦ f) (fun x ↦ A x * T.s.V T.R x ^ 2)
  swing : T.H (0 : ℋ (X 0)) (fun _ ↦ g) (fun x ↦ A x / T.s.ℓ ^ 2)
  per : Ev (Cyc.Per g)
  zero {x : ℋ (X 4)} : T.In x → Ev (Cyc.mean g x = 0)

def soft (A : ℋ (X 4 → ℝ)) : ℋ (X 4 → ℝ) :=
  fun x ↦ A x * (T.R / T.s.d (x 3)) ^ 100

/-- Response m + o and slow remainder q. -/
def Output (A : ℋ (X 4 → ℝ)) (m : ℋ (X 4 → E)) (o : ℋ (X 4 × ℝ → E)) (q : ℋ (X 4 → E)) : Prop :=
  T.Edg (0 : ℋ (X 0)) (fun _ ↦ m) (soft T A) ∧
  T.H (0 : ℋ (X 0)) (fun _ ↦ o) (soft T A) ∧ Ev (Cyc.Per o) ∧
  T.Slow (0 : ℋ (X 0)) (fun _ ↦ q) (soft T A)

/-- Pointwise equation, with error relative to the output budget. -/
def Error (L : ℋ (Lin E)) (A : ℋ (X 4 → ℝ)) (f : ℋ (X 4 → E)) (g : ℋ (X 4 × ℝ → E))
    (m : ℋ (X 4 → E)) (o : ℋ (X 4 × ℝ → E)) (q : ℋ (X 4 → E)) (δ : ℋ ℝ) : Prop :=
  ∀ x : ℋ (X 4), T.In x → ∀ ψ : ℋ ℝ,
    T.K.g.Dom (L.apply m x + L.circle T.s o (x, ψ) - f x - g (x, ψ) - q x)
      (soft T A x * δ)

local notation "θ" => T.s.R0 ^ (-0.5 : ℝ)
local notation "δ" n:max => (θ ^ n / T.s.ℓ ^ 2)

variable {T} {A : ℋ (X 4 → ℝ)} {f : ℋ (X 4 → E)} {g : ℋ (X 4 × ℝ → E)} {x : ℋ (X 4)}

private lemma regular (h : T.H (0 : ℋ (X 0)) (fun _ ↦ g) A) (hx : T.In x) :
    Ev (∀ ψ, CAt 2 g (x, ψ)) :=
  Ev.forall_iff.mpr fun ψ ↦ (h x hx ψ 0).onFiber.uc 2 le_top

private lemma continuous (h : T.H (0 : ℋ (X 0)) (fun _ ↦ g) A) (hx : T.In x) :
    Ev (Continuous (fun ψ ↦ g (x, ψ))) :=
  (regular h hx).mono fun k ↦ continuous_iff_continuousAt.mpr fun ψ ↦
    (k ψ).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

variable [FiniteDimensional ℝ E] {L : ℋ (Lin E)} (v : T.Valid)
  (hL : T.Wave (0 : ℋ (X 0)) (fun _ ↦ L)) (ha : T.EdgeSize A) (hw : T.Forward L.lead A)
include v hL ha hw

private theorem step (h : Input T A f g) (n : ℕ) :
    ∃ m o q f' g', Output T A m o q ∧
      Input T (fun x ↦ A x * θ) f' g' ∧
      Error T L A (fun x ↦ f x + f' x) (fun y ↦ g y + g' y) m o q (δ n) := by
  -- Mean: specialize to trivial grading.
  let w : Grades E := {
    cut := fun i ↦ if i = 0 then .id ℝ E else 0
    sum_eq := by simp
    comp_zero := by
      intro i j hij
      by_cases hi : i = 0
      · subst i; simp [Ne.symm hij]
      · simp [hi] }
  have ht : T.Tangential (0 : ℋ (X 0)) w (fun _ ↦ L) :=
    fun _ _ ↦ Ev.all (Eventually.of_forall (by simp [w]))
  have hf : T.Rhs (0 : ℋ (X 0)) w (fun _ ↦ f) A := by
    intro i x hx j
    by_cases hi : i = 0
    · subst i; simpa [w] using h.steady x hx j
    · simp only [w, ite_eq_right hi, zero_apply]; exact .zero
  obtain ⟨dm, dq, de, err⟩ := hL.step v ht ha hf
  -- Oscillations: zero initial data.
  let o : ℋ (X 4 × ℝ → E) := L.lead.solve T.s (fun _ ↦ 0) g
  let g' : ℋ (X 4 × ℝ → E) := fun y ↦ L.circle T.s o y - Cyc.osc g y
  obtain ⟨ho, _, rem⟩ := (hL.ready v).solve v ha.axial hw (h0 := fun _ _ ↦ 0)
    (.all (Eventually.of_forall fun _ _ _ ↦ rfl))
    (h.per.mono fun hp ↦ Eventually.of_forall fun _ ↦ hp)
    (fun _ _ _ _ ↦ .zero) h.swing
  have po : Ev (Cyc.Per o) := .all (solve_exact ..).1
  obtain ⟨hc, d⟩ := hL.parax v ho
  refine ⟨(L.step T.s w f).1, o, (L.step T.s w f).2.1, (L.step T.s w f).2.2, g', ?_, ?_, ?_⟩
  · -- Response estimate.
    refine ⟨?_, ?_, po, dq⟩
    · unfold soft; simpa [w] using dm 0
    · intro x hx ψ j
      exact (ho x hx ψ j).mono (by unfold soft; dominance +defeq only [v.d_size hx.time])
  · -- Gain on the next input.
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [w] using de 0
    · intro x hx ψ j
      -- Lᶜ o - osc g = (Lᶜ o - Lᵖ o) + (Lᵖ o - osc g).
      refine ((d x hx ψ j).mono ?_ |>.add ((rem 0 x hx ψ j).mono ?_)).congr ?_
      · dominance only [v.sep]
      · dominance only [v.sep]
      exact .all (Eventually.of_forall fun _ ↦ (sub_add_sub_cancel ..).symm)
    · evt [po, h.per] with po pg
      exact fun x ψ ↦ congrArg₂ (· - ·) (L.per_circle T.s po x ψ) (pg.osc x ψ)
    · intro x hx
      evt [po, regular ho hx, continuous hc hx, continuous h.swing hx] with po hr hc hg
      have zo : Cyc.mean o = (fun _ ↦ 0) := funext (solve_exact ..).2
      have k : Continuous (fun ψ ↦ Cyc.osc g (x, ψ)) :=
        hg.sub (continuous_const (y := Cyc.mean g x))
      unfold g'
      rw [Cyc.mean_sub hc k, L.mean_circle T.s po _ hr, zo, L.apply_zero, Cyc.mean_osc]
      exact sub_zero _
  · -- Equation.
    intro x hx ψ
    obtain ⟨j, hj⟩ := LImpl.rapid (K := T.K) T.K.val (by dominance only)
      (θ ^ n) (by dominance only [v.sep])
    refine ((err j x hx 0).val.trans ?_).congr ?_
    · unfold soft
      dominance +defeq only [hj, v.sep, v.d_size hx.time]
    evt [h.zero hx] with hz
    unfold g'
    simp only [Cyc.osc, hz]
    abel

private theorem iterate (h : Input T A f g) (n : ℕ) :
    ∃ m o q, Output T A m o q ∧ Error T L A f g m o q (δ n) := by
  induction n generalizing A f g with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
      ⟨fun _ _ _ ↦ .zero, fun _ _ _ _ ↦ .zero, .all fun _ _ ↦ rfl, fun _ _ _ ↦ .zero⟩,
      fun x hx ψ ↦ ?_⟩
    simp only [Lin.apply_zero, Lin.circle_zero, sub_zero]
    unfold soft
    dominance +defeq only [(h.steady x hx 0).val, (h.swing x hx ψ 0).val,
      v.sep, v.V x, v.d_size hx.time]
  | succ n ih =>
    obtain ⟨m, o, q, f', g', ⟨dm, d, po, dq⟩, h', e⟩ := step v hL ha hw h (n+1)
    have pos : Ev (0 < θ) := v.R0_pos.mono fun k ↦ Real.rpow_pos_of_pos k _
    have ha' : T.EdgeSize (fun x ↦ A x * θ) := by
      refine ⟨?_, fun hx hy k ↦ ?_⟩
      · evt [ha.axial, pos] with k pos
        exact fun x ↦ ⟨mul_pos (k x).1 pos, congrArg (· * θ) (k x).2⟩
      · dominance only [ha.near hx hy k]
    obtain ⟨m', o', q', ⟨dm', d', po', dq'⟩, e'⟩ :=
      ih ha' (fun a b l ↦ (hw a b l).trans (by dominance only [pos])) h'
    have le (x : ℋ (X 4)) (y : ℋ ℝ) :
        T.K.g.Dom (soft T (fun x ↦ A x * θ) x * y) (soft T A x * y) := by
      unfold soft; dominance only [v.sep]
    refine ⟨fun x ↦ m x - m' x, fun z ↦ o z - o' z, fun x ↦ q x - q' x,
      ⟨fun x hx j ↦ (dm x hx j).sub ((dm' x hx j).mono (le x _)),
       fun x hx ψ j ↦ (d x hx ψ j).sub ((d' x hx ψ j).mono (le x _)), ?_,
       fun x hx j ↦ (dq x hx j).sub ((dq' x hx j).mono (le x _))⟩, fun x hx ψ ↦ ?_⟩
    · evt [po, po']
      exact fun x ψ ↦ congrArg₂ (· - ·) (po x ψ) (po' x ψ)
    refine ((e x hx ψ).sub ((e' x hx ψ).trans ?_)).congr ?_
    · unfold soft; dominance only
    evt [(dm x hx 0).onFiber.uc 2 le_top, (dm' x hx 0).onFiber.uc 2 le_top,
      regular d hx, regular d' hx] with a a' b b'
    rw [L.apply_sub a a', L.circle_sub T.s (b ψ) (b' ψ)]
    abel

/-- Solve modulo negligible error and one slow remainder. -/
theorem solve (h : Input T A f g) :
    ∃ m o q, Output T A m o q ∧ ∀ c : ℝ, Error T L A f g m o q (T.K.val ^ c) := by
  let P (n : ℕ) (z : ℋ ((X 4 → E) × (X 4 × ℝ → E) × (X 4 → E))) :=
    Output T A z.1 z.2.1 z.2.2 ∧ Error T L A f g z.1 z.2.1 z.2.2 (δ n)
  obtain ⟨z, hz⟩ := Sat.compact_nat (P := P) (by intro; unfold P; sati) (by
    intro n
    obtain ⟨m, o, q, d, e⟩ := iterate v hL ha hw h n
    refine ⟨(m, o, q), fun j hj ↦ ⟨d, fun x hx ψ ↦ (e x hx ψ).trans ?_⟩⟩
    dominance only [show (j : ℝ) ≤ n from by exact_mod_cast hj, v.sep])
  refine ⟨_, _, _, (hz 0).1, fun c x hx ψ ↦ ?_⟩
  obtain ⟨n, hn⟩ := LImpl.rapid (K := T.K) θ⁻¹ (by dominance only [v.sep])
    (T.K.val ^ c * T.s.ℓ ^ 2) (by dominance only [v.sep])
  exact ((hz n).2 x hx ψ).trans (by dominance only [hn, v.sep])

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.Repair
