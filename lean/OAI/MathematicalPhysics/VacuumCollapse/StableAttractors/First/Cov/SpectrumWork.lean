module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym

/-!
# Symbol lemmas for the frozen spectrum

Used both for the abstract spectrum estimates in `SpectrumAPI` and in
the construction/analysis of radiation.

Helpers for plane probes and integrating symbols supported on a hard shell.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov

set_option autoImplicit false

open Set Filter Gauge
open scoped Topology Accelerate

section
variable {P : Gauge} {E ι F κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma fits_pair {γ : Type} [Axes G γ]
    {x : ℋ E} {c : ℋ (ι → ℝ)} {f : ℋ (E → F)} {g : ℋ (E → G)} {s : ℋ ℝ}
    (hf : P.Fits ⊤ f x c (fun _ => s)) (hg : P.Fits ⊤ g x c (fun _ => s)) :
    P.Fits ⊤ (fun y => (f y, g y)) x c (fun _ => s) := by
  have eq (t : ℝ) : Sum.elim (fun _ : κ => t) (fun _ : γ => t) = fun _ => t := by
    funext i; cases i <;> rfl
  simpa only [eq] using hf.prodMk hg

/-- Like `Fits.postSym` but fixing order and mask and keeping expected type. -/
theorem thenSym [Fintype κ] {x : ℋ E} {f : ℋ (E → F)} {g : ℋ (F → G)}
    {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)} {s : ℋ ℝ}
    (hf : P.Fits ⊤ f x c d) (hg : P.Sym ⊤ g (f x) d s) :
    P.Sym ⊤ (fun y => g (f y)) x c s :=
  hg.comp hf

end

theorem jointParam {E F A : Type} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : A → E → F} {a : A} {x : E} {k : ℕ∞}
    (h : Joint k f a x) : ContinuousAt (fun a => f a x) a :=
  h.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl

/-- Derivative costs for spacetime-frequency. -/
abbrev bid (x : X 4) : Fin 4 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => (len x)⁻¹) (fun _ => 1)

/-! ## Plane probe as a symbol -/

section
variable {P : Gauge} {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {x : ℋ E} {c : ℋ (ι → ℝ)}

theorem mulUnit {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℋ (E → A)}
    (hf : P.Sym ⊤ f x c 1) (hg : P.Sym ⊤ g x c 1) :
    P.Sym ⊤ (fun y => f y * g y) x c 1 := by
  simpa only [one_mul] using hf.mul hg

lemma prodUnit {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {k : ℋ (E → Fin 4 → A)} (w : List (Fin 4))
    (hk : ∀ i, P.Sym ⊤ (fun y => k y i) x c 1) :
    P.Sym ⊤ (fun y => (w.map (k y)).prod) x c 1 := by
  induction w with
  | nil => exact Sym.fixed 1
  | cons i w ih => exact mulUnit (hk i) ih

theorem symPlane {k : ℋ (E → X 4)} {b : ℋ (X 4)} {h : ℋ (E → Mat 4)}
    (hk : P.Sym ⊤ k x c 1) (hb : P.Drift ⊤ (fun y => k y ⬝ᵥ b) x c 1)
    (hh : P.Sym ⊤ h x c 1) (p : JetProbe) :
    P.Sym ⊤ (fun y => p.plane (k y) (h y) b) x c 1 := by
  have hw : P.Sym ⊤ (fun y => Torus.wave (k y) b) x c 1 := by
    simpa only [Torus.wave, mul_comm Complex.I] using hb.phase
  have hj := prodUnit (k := fun y i => Complex.I * k y i) p.w fun i =>
    mulUnit (Sym.fixed _) ((hk.apply i).clm Complex.ofRealCLM)
  exact mulUnit (mulUnit hw hj)
    (((hh.apply p.i).apply p.j).clm Complex.ofRealCLM)

end

/-! ## Integrating symbols on the hard shell -/

open MeasureTheory

def shell (R : ℝ) : Set (X 3) := {ξ | R⁻¹ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R}

theorem shell_ball (R : ℝ) : shell R ⊆ Metric.closedBall 0 R :=
  fun _ h => Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using h.2)

theorem shell_compact (R : ℝ) : IsCompact (shell R) :=
  (isCompact_closedBall ..).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) (shell_ball R)

section
open scoped Dominance
variable {K : Scale} {R : ℋ ℝ}

theorem slow_volume (hr : Ev (1 ≤ R)) (hb : K.g.Dom R 1) {s : ℋ (Set (X 3))}
    (hs : Ev (s ⊆ Metric.closedBall 0 R)) : K.g.Dom (volume.real s) 1 := by
  have hv : Ev (‖volume.real s‖ ≤ (2*R)^3) := by
    evt [hr, hs] with hr hs
    have hr : 0 ≤ R := zero_le_one.trans hr
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (measureReal_mono hs (measure_closedBall_lt_top ..).ne).trans ?_
    rw [measureReal_def, Real.volume_pi_closedBall _ hr, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  dominance only [hb, hv]

theorem shell_mag (hr : Ev (1 ≤ R)) (hb : K.g.Dom R 1) {ξ : ℋ (X 3)}
    (hξ : Ev (ξ ∈ shell R)) : K.Mag 0 ξ := by
  obtain ⟨hl, hu⟩ := Ev.and_iff.mp hξ
  dominance

variable {s : ℋ Spectrum}

/-- A single shell of subpower radius capturing the whole spectrum. -/
theorem spectrum_shell (hs : Spectrum.Regular K s) :
    ∃ R : ℋ ℝ, K.g.Dom R 1 ∧ Ev (1 ≤ R ∧ ∀ x ≠ 0, ∀ ξ, s.d x ξ ≠ 0 → ξ ∈ shell R) := by
  refine Dom.underspill (p := fun R => ∀ x ≠ 0, ∀ ξ, s.d x ξ ≠ 0 → ξ ∈ shell R) ?_
  intro r hr hl
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    Ev.forall_iff.mpr fun ξ => Ev.imp_iff.mpr fun hξ => ?_
  have hξ := hs.d_hard x hx ξ hξ
  have : Ev (0 ≤ r) := hl.mono fun h => zero_le_one.trans h
  exact Ev.and (by dominance) (by dominance)

/-- Integrating against a regular spectrum. Only test on unit frequencies. -/
theorem sym_over (hs : Spectrum.Regular K s) {x : ℋ (X 4)} (hx : Ev (x ≠ 0))
    {f : ℋ (X 4 → X 3 → ℝ)}
    (hf : ∀ ξ : ℋ (X 3), K.Mag 0 ξ → K.g.Sym ⊤ (Function.uncurry f) (x, ξ) (bid x) 1) :
    K.g.Sym ⊤ (fun z => ∫ ξ, s.d z ξ * f z ξ) x (fun _ => (len x)⁻¹) 1 := by
  obtain ⟨r, hr, hh⟩ := spectrum_shell hs
  obtain ⟨hl, hu⟩ := Ev.and_iff.mp hh
  have h (ξ : ℋ (X 3)) (hξ : Ev (ξ ∈ shell r)) :=
    mulUnit (hs.d_sym x hx ξ) (hf ξ (shell_mag hl hr hξ))
  refine (sym_integral_compact_support (r := 1)
    (s := shell r) (by evt []; exact shell_compact _) ?_ ?_ ?_).mono ?_
  · evt [hx, hu] with hx hu
    exact (eventually_ne_nhds hx).mono fun z hz ξ hξ => hu z hz ξ (left_ne_zero_of_mul hξ)
  · exact fun ξ hξ => (h ξ hξ).uc
  · exact fun ξ hξ => thenSym (Fits.id.prodMk (Fits.const ξ)) (h ξ hξ)
  · simp only [mul_one]
    exact slow_volume hl hr (by evt []; exact shell_ball _)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov
