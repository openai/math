module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingVerticalStrip
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Sectors seeing a full punctured neighborhood
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Matrix Set FiberVariation
open scoped Matrix.Norms.Operator

variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

def chart : Option ℂ → ℂ → ℂ
| some c => fun t => c+t
| none => Inv.inv

def base (o : Option ℂ) := chart o ∘ q

def place (o : Option ℂ) := o.getD 0
def tide : Option ℂ → Filter ℂ
| some c => 𝓝[≠] c
| none => cocompact ℂ

def signTau : Option ℂ → ℂ
| some _ => τ
| none => -τ

def coord (C : FiberVariation n Y) : Option ℂ → Y → ℂ
| some c => fun y => C.z y - c
| none => fun y => (C.z y)⁻¹

def mast (C : FiberVariation n Y) : Option ℂ → Y → GL n ℂ
| some _ => C.P
| none => C.atInfinity

lemma chart_map (o) : map (chart o) (𝓝[≠] 0) = tide o := by
  cases o with
  | some => rw [chart, tide, map_add_left_nhdsNE, add_zero]
  | none => rw [tide, ← Metric.cobounded_eq_cocompact]; exact inv_nhdsNE_zero

lemma base_tide (o) : Tendsto (base o) sky (tide o) :=
  (show Tendsto (chart o) _ _ from (chart_map o).le).comp q_punct

lemma base_full (o) : map (base o) (strip 1) = tide o := by
  rw [base, ← Filter.map_map, q_full, chart_map]

lemma base_der (o z) : HasDerivAt (base o) (signTau o * (base o z - place o)) z := by
  cases o with
  | some c =>
    have e : signTau (some c) * (base (some c) z - place (some c)) = q z * τ := by
      change τ * (c + q z - c) = _
      ring
    rw [e]
    exact (q_der z).const_add _
  | none =>
    change HasDerivAt (fun z => (q z)⁻¹) (-τ * ((q z)⁻¹ - 0)) z
    convert! (q_der z).inv (q_ne z) using 1
    field_simp [q_ne]
    ring

lemma base_an (o z) : AnalyticAt ℂ (base o) z :=
  (show DifferentiableOn ℂ (base o) univ from fun w _ =>
    (base_der o w).differentiableAt.differentiableWithinAt).analyticAt univ_mem

lemma base_nz (o z) : deriv (base o) z ≠ 0 := by
  rw [(base_der ..).deriv]
  cases o <;> simp [base, chart, place, signTau, τ_ne, q_ne]

lemma tide_range [TopologicalSpace Y] (h : C.Good) (o) : range C.z ∈ tide o := by
  have e : tide o ≤ cofinite := by
    cases o
    · exact cocompact_le_cofinite
    · exact nhdsNE_le_cofinite _
  exact e h.finite

variable [TopologicalSpace Y]

structure Wing (C : FiberVariation n Y) (o : Option ℂ) (y : ℂ → Y) : Prop where
  cont : ∀ᶠ z in sky, ContinuousAt y z
  eq : C.z ∘ y =ᶠ[sky] base o

lemma lift (h : C.Good) (o) : ∃ y, Wing C o y := by
  classical
  obtain ⟨d,-,hd⟩ := sky_basis.mem_iff.mp ((base_tide o) (tide_range h o))
  let f : ContinuousMap (plane d) ℂ := ⟨fun z => base o z,
    (continuous_iff_continuousAt.mpr (fun z => (base_an o z).continuousAt)).comp
      continuous_subtype_val⟩
  let := (plane_convex d).contractibleSpace (plane_nonempty d)
  let := (plane_convex d).locallyPathConnectedSpace ℂ
  have hr (z) : f z ∈ range C.z := hd z.2
  obtain ⟨z₀,hz₀⟩ := plane_nonempty d
  obtain ⟨p,hp⟩ := hr ⟨z₀,hz₀⟩
  obtain ⟨g,⟨-,e⟩,-⟩ := h.cover.existsUnique_continuousMap_lifts f hp hr
  let y (z) := if hz : z ∈ plane d then g ⟨z,hz⟩ else p
  have cy : ContinuousOn y (plane d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr (fun z => by simp [y])
  refine ⟨y, mem_of_superset (in_sky d) (fun z hz =>
    cy.continuousAt ((plane_open d).mem_nhds hz)), ?_⟩
  filter_upwards [in_sky d] with z hz
  simp only [Function.comp_apply, y, dite_eq_left hz]
  exact congrFun e ⟨z,hz⟩

lemma peel {b : Y → ℂ} {u : ℂ → ℂ} {y : ℂ → Y}
    (c : ∀ᶠ z in sky, ContinuousAt y z) (e : b ∘ y =ᶠ[sky] u)
    (a : ∀ z, AnalyticAt ℂ u z) (d : ∀ z, deriv u z ≠ 0) :
    ∀ᶠ z in sky, ∃ x, Branch b x (u z) ∧ y =ᶠ[𝓝 z] x ∘ u := by
  filter_upwards [c, sky_now e] with z c e
  have h := (a z).hasStrictDerivAt
  let g := HasStrictDerivAt.localInverse _ _ _ h (d z)
  have l : ∀ᶠ w in 𝓝 z, g (u w) = w := h.eventually_left_inverse (d z)
  have g₀ := l.self_of_nhds
  have cg : ContinuousAt g (u z) := (h.to_localInverse (d z)).hasDerivAt.continuousAt
  rw [← g₀] at c e
  refine ⟨y ∘ g, ⟨c.comp cg, ?_⟩, l.mono (fun w hw => (congrArg y hw).symm)⟩
  exact ((cg.eventually e).and (h.eventually_right_inverse _)).mono (fun _ h => h.1.trans h.2)

variable {o : Option ℂ} {y : ℂ → Y}

lemma Wing.full (w : Wing C o y) : map C.z (map y (strip 1)) = tide o := by
  rw [Filter.map_map, map_congr (w.eq.filter_mono (strip_le _)), base_full]

lemma Wing.factor (w : Wing C o y) :
    ∀ᶠ z in sky, ∃ x, Branch C.z x (base o z) ∧ y =ᶠ[𝓝 z] x ∘ base o :=
  peel w.cont w.eq (base_an o) (base_nz o)

lemma Wing.factor_coord (w : Wing C o y) :
    ∀ᶠ z in sky, ∃ x, Branch (coord C o) x (q z) ∧ y =ᶠ[𝓝 z] x ∘ q := by
  refine peel w.cont ?_ (fun z => ?_) (fun z => ?_)
  · filter_upwards [w.eq] with z e
    cases o <;> simp [coord, base, chart] at * <;> simp [e]
  · unfold q; fun_prop
  · rw [(q_der z).deriv]; exact mul_ne_zero (q_ne z) τ_ne

lemma Wing.round (w : Wing C o y) :
    ∀ᶠ z in sky, C.z (y z) = C.z (y (z+1)) := by
  filter_upwards [w.eq, sky_one.eventually w.eq] with z e e'
  rw [show C.z (y z) = chart o (q z) from e,
    show C.z (y (z+1)) = chart o (q (z+1)) from e', q_add_one]

lemma Wing.tendsto (w : Wing C o y) : Tendsto (C.z ∘ y) sky (tide o) :=
  (base_tide o).congr' w.eq.symm
