module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.OpenChart
public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.GenericGroup
public import OAI.AlgebraicGeometry.ZilberPink.Period.Analytic
import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.AnalyticLocus
import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.VectorTest
import OAI.NumberTheory.Transcendence.MumfordTate.A.HodgeAssembly
import Mathlib.Topology.Baire.LocallyCompactRegular
import OAI.NumberTheory.Transcendence.Shared.MatOp

/-!
# The areaGroup group of an area

For points in an area with sector marking, GenericGroup gives a generic Mumford–Tate group. We make it intrinsic on the area, then later relate it to any aligned Dock used for arithmetic.

Uses OAI.NumberTheory.Transcendence theory;
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates GeometricPeriods Swell Filter _root_.Topology Set

private lemma upwind : GenericGroup := by
  have := assemblyStepRatGenMHS
  have := Sounding.of_prerequisites
  exact GenericGroup.of_prerequisites

variable {i : FI} {ι : Type} [Fintype ι] {X : AffineSystem i} {π : i → ι} {j : X.patch}
    {r : Root ι} {x : ι → ℂ}

lemma area_local (g : X.Good) (h : InArea X π j r x) : IsLocallyClosed (area X π j r x) := by
  let p := {y | y ∈ r.hull x → y ∈ area X π j r x}
  refine ⟨interior p, r.hull x, isOpen_interior, isClosed_closure,
    Subset.antisymm (subset_inter (fun y hy => ?_) area_hull) ?_⟩
  · apply mem_interior_iff_mem_nhds.mpr
    exact eventually_nhdsWithin_iff.mp (show area X π j r x ∈ 𝓝[r.hull x] y from by
      rw [← area_eq hy, ← area_hull_eq hy]
      exact (h.repoint hy).germ_hull g)
  · exact fun _ hy => interior_subset hy.1 hy.2

open scoped Matrix.Norms.Operator

lemma filtered {B : Type} [Fintype B]
    {q : (B → ℂ) → (i → ℂ)} {t} (hq : AnalyticAt ℂ q t)
    (g : X.Good) (hm : ∀ y, q y ∈ X.U j) :
    FilteredAt (X.V.fiber ∘ X.lift j ∘ q) t := by
  let p := X.P j ∘ q
  have hp : AnalyticAt ℂ (fun y => (p y).val) t := by
    obtain ⟨_,ha,he,-⟩ := g.P_jet (hm t)
    exact (ha.comp hq).congr (he.comp_tendsto
      (tendsto_nhdsWithin_iff.mpr ⟨hq.continuousAt, .of_forall hm⟩))
  refine ⟨.of_forall fun y => funext fun k => (g.W _ k).trans (g.W _ k).symm,
    fun y => p y * (p t)⁻¹, analyticAt_op_iff.mp (hp.mul analyticAt_const), ?_⟩
  refine .of_forall fun y k v => ?_
  simp only [Function.comp_apply]
  rw [g.F, g.F]
  let a := FlagInterpolation.std (R := ℂ) X.grade k
  change _ ∈ a.map (p y).val.mulVecLin ↔ _ ∈ a.map (p t).val.mulVecLin
  rw [← glSub_eq_map, ← glSub_eq_map, mem_glSub, mem_glSub, mulVec_mulVec,
    ← Units.val_mul, inv_mul_cancel_left]

abbrev piece (X : AffineSystem i) (π : i → ι) (j : X.patch) (y : ι → ℂ) :=
  X.V.fiber (X.lift j (y ∘ π))

lemma charts (g : X.Good) (h : InArea X π j r x) :
    Charts FilteredAt (fun y : area X π j r x => piece X π j y) := by
  classical
  intro y
  obtain ⟨s,hs⟩ := r.exists_stem (area_mem y.prop)
  let q t := if ht : s t ∈ area X π j r x then (⟨s t,ht⟩ : area X π j r x) else y
  have e : s =ᶠ[𝓝 (r.param y)] Subtype.val ∘ q := by
    filter_upwards [hs.tendsto.eventually (h.germ_of_mem g y.prop)] with t ht
    rw [Function.comp_apply]; unfold q; rw [dite_eq_left (show s t ∈ area X π j r x from ht)]
  have ha := hs.analytic.congr e
  refine ⟨_,inferInstance,q,_,Subtype.ext (e.self_of_nhds.symm.trans hs.center),
    ?_,ha.eventually_continuousAt.mono (fun _ => IsInducing.subtypeVal.continuousAt_iff.mpr),
    filtered (q := fun t => (q t).val ∘ π) ?_ g (fun t => area_sector (q t).prop)⟩
  · apply Filter.map_injective Subtype.val_injective
    have germ : 𝓝[area X π j r x] y.val = 𝓝[r.base] y.val :=
      by simpa only [area_eq y.prop] using (h.repoint y.prop).nhds_eq g
    rw [Filter.map_map, map_nhds_subtype_val, ← Filter.map_congr e, germ]
    exact Filter.ext fun U => hs.eventually_iff.symm
  · exact AnalyticAt.pi fun k => analyticAt_pi_iff.mp ha (π k)

@[expose] def sym (X : AffineSystem i) (π : i → ι) (j : X.patch)
    (r : Root ι) (x : ι → ℂ) : Subgroup (GL X.n ℂ) :=
  Swell.group (fun y : area X π j r x => piece X π j y)

lemma le_sym {y} (hy : y ∈ area X π j r x) :
    (piece X π j y).mt ≤ sym X π j r x :=
  Swell.fiber_le (fun y : area X π j r x => piece X π j y) ⟨y,hy⟩

lemma sym_repoint {y} (hy : y ∈ area X π j r x) :
    sym X π j r y = sym X π j r x := by
  unfold sym; rw [area_eq hy]

variable (g : X.Good) (h : InArea X π j r x)
include g h

lemma freq_sym : ∃ᶠ y in 𝓝[area X π j r x] x, (piece X π j y).mt = sym X π j r x := by
  have := upwind
  have := isConnected_iff_connectedSpace.mp h.connected
  have : LocallyCompactSpace ↥(area X π j r x) := (area_local g h).locallyCompactSpace
  refine (frequently_nhds_subtype_iff _ ⟨x,h.self⟩ _).mp (mem_closure_iff_frequently.mp ?_)
  exact dense_of_mem_residual (GenericGroup.breeze (charts g h)).eventually_mt _

lemma attains_sym : ∃ y ∈ area X π j r x, (piece X π j y).mt = sym X π j r x := by
  obtain ⟨y,e,hy⟩ := ((freq_sym g h).and_eventually self_mem_nhdsWithin).exists
  exact ⟨y,hy,e⟩

lemma closed_sym : ZClosed (SetLike.coe (sym X π j r x)) := by
  obtain ⟨_,_,e⟩ := attains_sym g h
  rw [← e]; exact MHS.zClosed_mt _

lemma rational_sym : DefinedOver ℚ (SetLike.coe (sym X π j r x)) := by
  obtain ⟨_,_,e⟩ := attains_sym g h
  rw [← e]; exact MHS.definedOver_mt _

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
