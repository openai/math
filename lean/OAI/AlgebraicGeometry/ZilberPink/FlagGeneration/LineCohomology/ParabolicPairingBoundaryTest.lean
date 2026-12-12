module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingPrimitiveDecay

/-!
# Boundary conclusions for FormPair
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Matrix Set FiberVariation
open scoped Matrix.Norms.Operator

variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

lemma log_sail {A : C.Wave} (la : A.Logs) {c} (hc : c ∉ range C.z) :
    Sail C (some c) (wrap C (some c) A.a) := by
  obtain ⟨K,k⟩ := la c hc
  refine ⟨K, ?_⟩
  apply Eventually.filter_mono (show comap C.z (tide (some c)) ≤ C.near c from
    comap_mono nhdsWithin_le_nhds)
  filter_upwards [k] with x k
  rw [wrap, mulVec_smul]
  exact k

variable [TopologicalSpace Y]

lemma far_sail {A : C.Wave} (ha : A.Tuned) :
    Sail C none (wrap C none (A.a - A.df)) := by
  obtain ⟨K,k⟩ := ha.remainder
  refine ⟨K, k.mono (fun x k => ?_)⟩
  rw [wrap, mulVec_smul, show place none = 0 from rfl, sub_zero]
  exact k

namespace FormPair.Sound

variable (h : C.Good) {D : FormPair C} (d : D.Sound)

include h d in
lemma clear_far :
    Cold C 0 (cocompact ℂ) D.res (D.R.a - D.R.df) ∧ WithinBound C none D.res := by
  refine Air.calm (o := none) ⟨d.res h, far_sail d.left, far_sail d.right, ?_⟩ h h.infinity band_half
  intro x t hx
  obtain ⟨dg,e⟩ := d.d hx
  have p := (dg.hasFDerivAt.sub
    ((d.left.derivative hx).hasFDerivAt.restrictScalars ℝ)).add
    ((d.right.derivative hx).hasFDerivAt.restrictScalars ℝ).star
  refine ⟨p.differentiableAt, fun v => ?_⟩
  erw [p.fderiv]
  simp [e, smul_sub]
  abel

include h d

lemma clear_near (clean : C.Clean) (la : D.A.Logs) (lb : D.R.Logs)
    {c} (hc : c ∉ range C.z) :
    Cold C c (𝓝[≠] c) D.γ D.R.a ∧ WithinBound C (some c) D.γ := by
  obtain ⟨_,log,band⟩ := clean c hc
  exact Air.calm (o := some c) ⟨d.agrees, log_sail la hc, log_sail lb hc, d.d⟩ h log band

lemma clear_dry (clean : C.Clean) (la : D.A.Logs) (lb : D.R.Logs) : D.Dry :=
  ⟨fun _ hc => (d.clear_near h clean la lb hc).1, (d.clear_far h).1⟩

lemma short_dry (b : C.Bounded D.γ) (e : D.R.a = 0) : D.Dry := by
  refine ⟨fun c hc => ?_, (d.clear_far h).1⟩
  obtain ⟨_,log,s⟩ := h.log c hc
  obtain ⟨y,w⟩ := lift h (some c)
  have fa := w.fades log (s.elim residueStrip_band residueStrip_nil)
  refine w.cold h (w.sail fa ?_) (w.sail fa ?_)
  · obtain ⟨K,k⟩ := b c hc
    exact ⟨K, k.filter_mono (comap_mono nhdsWithin_le_nhds)⟩
  · refine ⟨0, ?_⟩
    simp [wrap, e]

end FormPair.Sound
