module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Torus apron

A cutoff adapted for extending a chamber field from a disk to a spatial torus.
Outside the disk the extension is constant. We allow tapering via a deformation,
so e.g. Lorentz type can be maintained through the transition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter PDE
open scoped Topology ContDiff

structure Apron (r R : ℝ) where
  lt : r < R
  small : R < 1 / 2
  mask : V 3 → ℝ
  range (x) : mask x ∈ Icc 0 1
  smooth : ContDiff ℝ ∞ mask
  inner {x} : rad x ≤ r → ∀ᶠ y in 𝓝 x, mask y = 1
  outer {x} : R ≤ rad x → ∀ᶠ y in 𝓝 x, mask y = 0

namespace Apron

variable {r R : ℝ}

lemma nonempty (h : r < R) (h' : R < 1 / 2) : Nonempty (Apron r R) := by
  obtain ⟨χ, hc, hb, h₁, h₀⟩ := exists_contDiff_cutoff_of_isClosed
    (isClosed_le (continuous_rad (n := 3)) (continuous_const (y := r)))
    (isClosed_le (continuous_const (y := R)) continuous_rad)
    (disjoint_left.mpr fun _ hx hx' => h.not_ge ((show R ≤ _ from hx').trans hx))
  refine ⟨⟨h, h', χ, hb, hc, fun hx => h₁.filter_mono ?_, fun hx => h₀.filter_mono ?_⟩⟩ <;>
    exact nhds_le_nhdsSet hx

variable (m : Apron r R) {E : Type*}

def raw (f : V 4 → ℝ → E) (x : V 4) : E := f x (m.mask (sp x))

def extend (f : V 4 → ℝ → E) : V 4 → E :=
  periodize4 (m.raw f)

lemma per (f : V 4 → ℝ → E) : PerOn univ (m.extend f) :=
  perOn_periodize4 _

lemma center (f : V 4 → ℝ → E) {x : V 4} (hx : ‖sp x‖ < 1 / 2) :
    m.extend f =ᶠ[𝓝 x] m.raw f :=
  ((isOpen_lt continuous_sp.norm continuous_const).eventually_mem hx).mono
    fun _ => periodize4_eq _

lemma near (f : V 4 → ℝ → E) {x : V 4} (hx : rad (sp x) ≤ r) :
    m.extend f =ᶠ[𝓝 x] fun y => f y 1 := by
  refine (m.center f ((norm_le_rad _).trans_lt (hx.trans_lt (m.lt.trans m.small)))).trans ?_
  filter_upwards [continuous_sp.continuousAt.eventually (m.inner hx)] with y hy
  rw [raw, hy]

lemma raw_outer (f : V 4 → ℝ → E) {x : V 4} (hx : R ≤ rad (sp x)) :
    m.raw f =ᶠ[𝓝 x] fun y => f y 0 := by
  filter_upwards [continuous_sp.continuousAt.eventually (m.outer hx)] with y hy
  rw [raw, hy]

variable {f : V 4 → ℝ → E} {c : E}

/-- The germ can always be evaluated by shifting to the reduced representative;
even along the edge, as the values are locally constant there. -/
lemma shifted (hc : ∀ x, f x 0 = c) {x : V 4} {n : Freq}
    (hn : reduce4 x = x + latt4 n) :
    m.extend f =ᶠ[𝓝 x] fun y => m.raw f (y + latt4 n) := by
  rcases lt_or_ge ‖sp (reduce4 x)‖ (1 / 2) with h|h
  · rw [hn] at h
    exact (reduce4_eventuallyEq h).mono fun _ he => congrArg (m.raw f) he
  · have h₁ : ∀ᶠ y in 𝓝 x, R < ‖sp (reduce4 y)‖ := by
      simp only [sp_reduce4] at h ⊢
      exact ((isOpen_lt continuous_const
        (continuous_norm_reduce.comp continuous_sp)).eventually_mem (m.small.trans_le h))
    rw [hn] at h
    have h₂ : ∀ᶠ y in 𝓝 x, R < ‖sp (y + latt4 n)‖ :=
      (isOpen_lt continuous_const
        (continuous_sp.comp (continuous_id'.add continuous_const)).norm).eventually_mem
          (m.small.trans_le h)
    filter_upwards [h₁, h₂] with y hy hy'
    rw [extend, periodize4,
      (m.raw_outer _ (hy.le.trans (norm_le_rad _))).self_of_nhds,
      (m.raw_outer _ (hy'.le.trans (norm_le_rad _))).self_of_nhds]
    exact (hc _).trans (hc _).symm

lemma raw_periodic {P : ℝ} (hc : ∀ x, f x 0 = c)
    (hp : ∀ x, rad (sp x) < R → f (x + tx P 0) = f x) :
    Function.Periodic (m.raw f) (tx P 0) := by
  intro x
  rw [raw, raw, sp_add, sp_tx, add_zero]
  rcases lt_or_ge (rad (sp x)) R with h|h
  · rw [hp _ h]
  · rw [(m.outer h).self_of_nhds, hc, hc]

lemma periodic {P : ℝ} (hc : ∀ x, f x 0 = c)
    (hp : ∀ x, rad (sp x) < R → f (x + tx P 0) = f x) :
    Function.Periodic (m.extend f) (tx P 0) := by
  intro x
  have e : reduce4 (x + tx P 0) = reduce4 x + tx P 0 := by
    simp [reduce4, ← tx_add, sp_add]
  rw [extend, periodize4, periodize4, e, m.raw_periodic hc hp]

lemma cd [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}
    (hc : ∀ x, f x 0 = c)
    (hf : ∀ x, rad (sp x) < R → ContDiffAt ℝ k (m.raw f) x) :
    ContDiff ℝ k (m.extend f) := by
  refine contDiff_periodize4 (contDiff_iff_contDiffAt.mpr ?_) m.small (a := c) ?_
  · intro x
    rcases lt_or_ge (rad (sp x)) R with h | h
    · exact hf _ h
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((m.raw_outer _ h).trans (Eventually.of_forall hc))
  · intro x hx
    exact (m.raw_outer _ (hx.le.trans (norm_le_rad _))).self_of_nhds.trans (hc _)

lemma smooth_mask : ContDiff ℝ ∞ (fun x => m.mask (sp x)) :=
  m.smooth.comp contDiff_sp

end Apron

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
