module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CostLim
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Relaxation of cut costs

Minimizing representatives, lower semicontinuity, submodularity.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankCone
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped ENNReal Topology

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {U : Ultrafilter ι}
variable {L : ι → Type*} [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)]
variable {M : Type*} [RankLat M]

section
variable (c : RankCone l L M r) (h : ∀ i, L i → ℝ≥0∞)

theorem relax_le_liminf (x) : c.relax h (c.lim x) ≤ liminf (fun i => h i (x i)) l := by
  unfold relax
  exact iInf₂_le x (show c.lim x = c.lim x from rfl)

theorem relax_le [l.NeBot] (x) {a : ℝ≥0∞}
    (hx : Tendsto (fun i => h i (x i)) l (𝓝 a)) : c.relax h (c.lim x) ≤ a :=
  (c.relax_le_liminf h x).trans_eq hx.liminf_eq

end

private theorem tendsto_lower (f : ι → ℝ≥0∞) :
    Tendsto f U (𝓝 (liminf f U)) := by
  have h : Tendsto f U (𝓝 (U.map f).lim) := (U.map f).le_nhds_lim
  rwa [h.liminf_eq]

variable (c : RankCone U L M r) (h : ∀ i, L i → ℝ≥0∞)
variable [FreeUl U]

private theorem closed :
    IsClosed {p : M × ℝ≥0∞ | ∃ y, c.lim y = p.1 ∧
      Tendsto (fun i => h i (y i)) U (𝓝 p.2)} := by
  let := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
  simpa using c.isClosed_graph (fun _ _ => True) h

variable (hs : Function.Surjective c.lim)
include hs

/-- Minimizing representative. -/
theorem recover (x : M) :
    ∃ y, c.lim y = x ∧ Tendsto (fun i => h i (y i)) U (𝓝 (c.relax h x)) := by
  let s := {a : ℝ≥0∞ | ∃ y, c.lim y = x ∧ Tendsto (fun i => h i (y i)) U (𝓝 a)}
  have hcl : IsClosed s := (c.closed h).preimage (continuous_const.prodMk continuous_id)
  have hne : s.Nonempty := by
    obtain ⟨y, hy⟩ := hs x
    exact ⟨_, y, hy, tendsto_lower _⟩
  have hleast := hcl.isCompact.isLeast_sInf hne
  obtain ⟨y, hy, hy'⟩ := hleast.1
  have eq : c.relax h x = sInf s := by
    apply le_antisymm
    · exact (congrArg (c.relax h) hy).ge.trans (c.relax_le h y hy')
    · exact le_iInf₂ fun z hz => hleast.2 ⟨z, hz, tendsto_lower _⟩
  exact ⟨y, hy, eq.symm ▸ hy'⟩

/-- Lower semicontinuity in the rank metric. -/
theorem relax_lsc : LowerSemicontinuous (c.relax h) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr (fun a => ?_)
  have hcl := isClosedMap_fst_of_compactSpace _
    ((c.closed h).inter (isClosed_le continuous_snd (continuous_const (y := a))))
  convert hcl using 1
  symm
  ext x
  constructor
  · rintro ⟨_, ⟨⟨y, hy, ht⟩, hle⟩, rfl⟩
    exact (congrArg (c.relax h) hy).ge.trans ((c.relax_le h y ht).trans hle)
  · intro hx
    exact ⟨(x, _), ⟨c.recover h hs x, hx⟩, rfl⟩

theorem relax_submod
    (hsub : ∀ᶠ i in U, ∀ x y, h i (x ⊓ y) + h i (x ⊔ y) ≤ h i x + h i y)
    (x y : M) :
    c.relax h (x ⊓ y) + c.relax h (x ⊔ y) ≤ c.relax h x + c.relax h y := by
  obtain ⟨x, rfl, hx⟩ := c.recover h hs x
  obtain ⟨y, rfl, hy⟩ := c.recover h hs y
  rw [← c.lim_inf, ← c.lim_sup]
  refine (add_le_add (c.relax_le_liminf h _) (c.relax_le_liminf h _)).trans ?_
  exact le_of_tendsto_of_tendsto ((tendsto_lower _).add (tendsto_lower _)) (hx.add hy)
    (hsub.mono fun i hi => hi _ _)

theorem relax_mono (g : ∀ i, L i → ℝ≥0∞) (hle : ∀ᶠ i in U, ∀ x, h i x ≤ g i x)
    (x : M) : c.relax h x ≤ c.relax g x := by
  obtain ⟨x, rfl, hx⟩ := c.recover g hs x
  exact (c.relax_le_liminf h x).trans
    (le_of_tendsto_of_tendsto (tendsto_lower _) hx (hle.mono fun _ hi => hi _))

end OAI.NumberTheory.BSD.RADCOM.RankCone
