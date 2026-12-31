module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeMajor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetBasic

/-!
# Testing spacetime energy estimates

A `Test` packages an internal finite measure on the spacetime region; examples
will include bulk and flux measures, each optionally truncated in time.
We work pointwise at probes for this measure in the sense of `Ultra.Major`.
This is a way to do arbitrary bookkeeping of energy amplitudes:
an L² bound is equivalent to a pointwise bound by the probe amplitude `p.A`,
eventually on the probe filter. Similarly for L¹ with amplitude squared,
and for scaled bounds or little-oh.

Use hypotheses of the form `∀ᶠ p in μ.probes, ...`. The `generic` tactic and
`demand%` elaborator
let you work freely at one probe, on demand invoking any finitely many statements
of that form. Here "on demand" is in a syntactic, bookkeeping sense; it can't
depend on the probe. The filter also permits countable intersections.

See `TestIntegral` for applying this to signed integral estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching
open scoped StableAttractors.Tactic.Generic

open SmoothBranching.Ultra Filter MeasureTheory

/-- A point and an amplitude for energy bookkeeping. -/
structure Probe (z : Zone) where
  x : ∀ [UIdx], z.Loc
  A : Hy ℝ
  pos : Ev (0 < A)

/-- Internal finite measure on the spacetime region, e.g. a bulk or slice measure.
Like the region itself, valid at every index. -/
@[ext] structure Test (z : Zone) where
  m : Hy (Measure (V 4))
  finite : ∀ [UIdx], IsFiniteMeasure m
  lives : ∀ [UIdx], ∀ᵐ x ∂m, x ∈ z.set

-- For directly using ≲ and ≺₀ in these lemmas.

scoped instance : GRel Bound Budget.base := inferInstanceAs (GRel (Rel false) Budget.base)
scoped instance : GRel Little Budget.base := inferInstanceAs (GRel (Rel true) Budget.base)

namespace Test

variable {z : Zone} (μ : Test z)

/-- Filter of probes, based on `Ultra.Major`. -/
def probes : Filter (Probe z) where
  sets := {s | Major μ.m fun x A => ∀ h, (⟨z.loc x, A, h⟩ : Probe z) ∈ s}
  univ_sets := by
    rw [Set.mem_ofPred_eq]
    exact Major.of_forall (fun _ _ _ => Set.mem_univ _)
  sets_of_superset hs h := by
    rw [Set.mem_ofPred_eq] at hs ⊢
    exact Major.mono hs fun _ _ hp hv => h (hp hv)
  inter_sets hs ht := by
    rw [Set.mem_ofPred_eq] at hs ht ⊢
    exact (Major.and hs ht).mono fun _ _ hp hv => ⟨hp.1 hv, hp.2 hv⟩

theorem eventually_probes_iff {P : Probe z → Prop} :
    (∀ᶠ p in μ.probes, P p) ↔ Major μ.m (fun x A => ∀ h, P ⟨z.loc x, A, h⟩) :=
  Iff.rfl

instance : CountableInterFilter μ.probes := by
  constructor
  intro S hc h
  have : Countable S := hc.to_subtype
  have h' (s : S) := (μ.eventually_probes_iff (P := (· ∈ s.val))).mp (h s s.property)
  apply (μ.eventually_probes_iff (P := (· ∈ ⋂₀ S))).mpr
  exact (Major.all h').mono fun _ _ h pos s hs => h ⟨s,hs⟩ pos

theorem major_pos : Major μ.m (fun _ A => Ev (0 < A)) := by
  apply Major.pos
  refine .of_forall ?_
  intro i
  let := @μ.finite i
  infer_instance

variable {E : Type*} [NormedAddCommGroup E]
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hrel : GRel R b]
include hrel
open SmoothBranching.Gauge

/-- Probe principle for outer L² estimates. `R` can for instance be `Rel b`. -/
theorem l2_iff (f : ∀ [UIdx], z.Loc → E) {r : Hy ℝ} :
    GBound R (L2 μ.m) (fun x => f (z.loc x)) r ↔
      ∀ᶠ p in μ.probes, R ‖f p.x‖ (r * p.A) := by
  rw [gbound_major_two, eventually_probes_iff]
  exact ⟨fun h => h.mono fun _ _ h _ => h, fun h => μ.major_pos.mp h⟩

theorem l1_iff (f : ∀ [UIdx], z.Loc → E) {r : Hy ℝ} :
    GBound R (L1 μ.m) (fun x => f (z.loc x)) r ↔
      ∀ᶠ p in μ.probes, R ‖f p.x‖ (r * p.A ^ 2) := by
  rw [gbound_major_one, eventually_probes_iff]
  exact ⟨fun h => h.mono fun _ _ h _ => h, fun h => μ.major_pos.mp h⟩

omit hrel

private theorem loc_ae [i : UIdx] : ∀ᵐ x ∂μ.m, (z.loc x).val = x :=
  μ.lives.mono fun _ hx => by unfold Zone.loc; rw [dite_eq_left hx]

/-- Every internal almost-sure statement holds at the probe point. -/
theorem of_ae {P : Hy (V 4 → Prop)} (h : Ev (∀ᵐ x ∂μ.m, P x)) :
    ∀ᶠ p in μ.probes, Ev (P p.x.val) := by
  rw [eventually_probes_iff]
  have h₁ : Ev (∀ᵐ x ∂μ.m, P (z.loc x).val) :=
    h.mono fun hi =>
      (hi.and μ.loc_ae).mono fun _ ⟨hx, e⟩ => by rwa [e]
  exact (Major.ae h₁).mono fun _ _ hp _ => hp

/-- Restriction of a test to a subregion. -/
def restrict (u : Hy (Set (V 4))) : Test z where
  m := μ.m.restrict u
  finite := by
    intro i; let := @μ.finite i; infer_instance
  lives := ae_restrict_of_ae μ.lives

theorem probes_restrict_le (u : Hy (Set (V 4))) : (μ.restrict u).probes ≤ μ.probes := by
  rw [le_def]
  intro s hs
  let P (p) := p ∈ s
  apply (eventually_probes_iff (P := P) _).mpr
  exact ((μ.eventually_probes_iff (P := P)).mp hs).restrict

theorem probes_restrict_iff {u : Hy (Set (V 4))} (hu : Ev (MeasurableSet u))
    {P : Probe z → Prop} :
    (∀ᶠ p in (μ.restrict u).probes, P p) ↔
      ∀ᶠ p in μ.probes, Ev (p.x.val ∈ u) → P p := by
  constructor
  · rw [eventually_probes_iff, eventually_probes_iff]
    intro h
    change Major (μ.m.restrict u) _ at h
    have he : Major μ.m (fun x _ => Ev ((z.loc x).val = x)) :=
      Major.ae (p := fun x => (z.loc x).val = x) (.of_forall μ.loc_ae)
    refine (((Major.restrict_iff hu).mp h).and he).mono ?_
    intro x A pair pos mem
    change Ev ((z.loc x).val ∈ u) at mem
    exact pair.1 ((pair.2.and mem).mono fun ⟨e,hx⟩ => e ▸ hx) pos
  · intro h
    have hmem := (μ.restrict u).of_ae (P := fun x => x ∈ u)
      (hu.mono fun hui => ae_restrict_mem hui)
    filter_upwards [h.filter_mono (μ.probes_restrict_le u), hmem] with _ h₁ h₂ using h₁ h₂

end Test

/-! Example of asking for a fact in the course of an argument. -/

example {z : Zone} (μ : Test z) (P : Probe z → Prop)
    (h : ∀ᶠ p in μ.probes, P p) :
    ∀ᶠ p in μ.probes, Ev (0 < p.A) ∧ P p := by
  generic p =>
    exact ⟨p.pos, demand% h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
