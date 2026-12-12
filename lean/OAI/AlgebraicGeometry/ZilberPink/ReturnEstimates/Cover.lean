module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalParameters
public import Mathlib.Topology.Covering.Basic
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Fiber
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Parameter projection is a covering

Hence analytic branch on any parameter ball in the good set.
Compare also the continuation method of OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic.Branch, adapting
therefrom.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Topology Filter Set Function

/-- A local homeomorphism with constant finite positive fiber
cardinality is a covering. -/
theorem covering_of_card {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f)
    {d : ℕ} (hd : 0 < d) (hc : ∀ y, Nat.card {x // f x = y} = d) :
    IsCoveringMap f := by
  have fin y : Finite {x // f x = y} := (Nat.card_pos_iff.mp (hd.trans_eq (hc y).symm)).2
  suffices cl : IsClosedMap f from
    isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (cl.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => fin y)
        hf.isLocalHomeomorphOn)
  have sectionAt (x : X) : ∃ g : Y → X,
      Tendsto g (𝓝 (f x)) (𝓝 x) ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
    obtain ⟨e,hx,rfl⟩ := hf x
    have hy := e.map_source hx
    exact ⟨e.symm,(e.continuousAt_symm hy).tendsto.trans_eq (congrArg _ (e.left_inv hx)),
      (e.open_target.eventually_mem hy).mono fun _ => e.right_inv⟩
  intro s hs
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  let I := {x // f x = y}
  have sec (x : I) : ∃ g, Tendsto g (𝓝 y) (𝓝 x.1) ∧ ∀ᶠ w in 𝓝 y, f (g w) = w := by
    simpa only [x.property] using sectionAt x.1
  choose g tend right using sec
  have out (x : I) : ∀ᶠ w in 𝓝 y, g x w ∉ s :=
    (tend x).eventually (hs.isOpen_compl.mem_nhds fun hx => hy ⟨_,hx,x.2⟩)
  have inj : ∀ᶠ w in 𝓝 y, Injective (fun x => g x w) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun z => ?_
    by_cases h : x = z
    · exact .of_forall (fun _ _ => h)
    have ev : ∀ᶠ w in 𝓝 y, g x w ≠ g z w :=
      ((tend x).prodMk_nhds (tend z)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
        (fun e => h (Subtype.ext e)))
    exact ev.mono fun _ hw e => (hw e).elim
  filter_upwards [inj,eventually_all.mpr right,eventually_all.mpr out] with w hi hr ho
  let L (x : I) : {z // f z = w} := ⟨g x w, hr x⟩
  obtain ⟨e⟩ := Finite.card_eq.mp ((hc y).trans (hc w).symm)
  have surj : Surjective L := (Finite.injective_iff_surjective_of_equiv e).mp
    (fun _ _ h => hi (congrArg Subtype.val h))
  rintro ⟨z,hz,hzw⟩
  obtain ⟨x,hx⟩ := surj ⟨z,hzw⟩
  exact ho x (show (L x).val ∈ s from hx.symm ▸ hz)

namespace Root

variable {ι : Type} [Fintype ι] (r : Root ι)

def proj (x : r.base) : {t : r.σ → ℂ // r.e.Good t} :=
  ⟨r.param x,(r.solves x.2).good⟩

private theorem open_proj : IsOpenMap r.proj := by
  suffices ho : IsOpenMap (r.base.domRestrict r.param) from ho.subtype_mk _
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨V,hV,rfl⟩ := hU
  obtain ⟨g,h⟩ := r.exists_stem x.2
  filter_upwards [h.mem,h.right,h.tends.eventually (hV.mem_nhds hx)]
    with y hy he hm using ⟨⟨_,hy⟩,hm,he⟩

private theorem lh_proj : IsLocalHomeomorph r.proj := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨g,h⟩ := r.exists_stem x.2
  have hG : ∀ᶠ y in 𝓝 x, g (r.proj y) = y := by
    have hl := h.left
    rw [nhdsWithin_eq_map_subtype_coe x.2] at hl
    exact hl
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hG
  have co : Continuous r.proj :=
    (r.continuous_param.comp continuous_subtype_val).subtype_mk _
  refine ⟨U,ho.mem_nhds hx,.of_continuous_injective_isOpenMap (co.comp continuous_subtype_val) ?_
    (r.open_proj.domRestrict ho)⟩
  rintro ⟨y,hy⟩ ⟨z,hz⟩ (e : r.proj y = _)
  exact Subtype.ext (Subtype.ext ((hU hy).symm.trans (e ▸ (hU hz))))

theorem covering_proj : IsCoveringMap r.proj := by
  refine covering_of_card r.lh_proj r.degree_pos (fun t => ?_)
  have e : {x // r.proj x = t} ≃ (r.base ∩ r.param ⁻¹' {t.val} : Set (ι → ℂ)) :=
    (Equiv.subtypeEquivRight (fun x => Subtype.ext_iff)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ r.base) (fun y => r.param y = t.val))
  exact (Nat.card_congr e).trans (r.fiber_card t.2)

theorem section_on {U : Set (r.σ → ℂ)} (hc : Convex ℝ U) (ho : IsOpen U)
    (good : ∀ t ∈ U, r.e.Good t) {x} (hx : x ∈ r.base) (hm : r.param x ∈ U) :
    ∃ g, AnalyticOnNhd ℂ g U ∧ g (r.param x) = x ∧
      ∀ t ∈ U, g t ∈ r.base ∧ r.param (g t) = t := by
  classical
  have := hc.contractibleSpace ⟨_,hm⟩
  have := hc.locallyPathConnectedSpace _
  let i : C(U,{t // r.e.Good t}) :=
    ⟨_,continuous_subtype_val.subtype_mk (fun t => good t t.2)⟩
  obtain ⟨F,hx,hr⟩ := (r.covering_proj.existsUnique_continuousMap_lifts
    i ⟨_,hm⟩ ⟨x,hx⟩ rfl).exists
  let g (t : r.σ → ℂ) := if h : t ∈ U then (F ⟨t,h⟩).val else x
  have eq t (h : t ∈ U) : g t = (F ⟨t,h⟩).val := dite_eq_left h
  have co : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.mpr
    (F.continuous.subtype_val.congr fun t => (eq t t.2).symm)
  have sec t (h : t ∈ U) : g t ∈ r.base ∧ r.param (g t) = t := by
    rw [eq t h]
    exact ⟨(F _).2,congrArg Subtype.val (congrFun hr ⟨t,h⟩)⟩
  refine ⟨g,?_,(eq _ hm).trans (congrArg Subtype.val hx),sec⟩
  intro t ht
  obtain ⟨f,hf⟩ := r.exists_stem (sec t ht).1
  have an := hf.analytic
  rw [(sec t ht).2] at an
  have e : f =ᶠ[𝓝 (r.param (g t))] g := by
    apply hf.unique
    · rw [(sec t ht).2]
      exact tendsto_nhdsWithin_iff.mpr ⟨co.continuousAt (ho.mem_nhds ht),
        (ho.eventually_mem ht).mono fun s hs => (sec s hs).1⟩
    · rw [(sec t ht).2]
      exact (ho.eventually_mem ht).mono fun s hs => (sec s hs).2
  rw [(sec t ht).2] at e
  exact an.congr e

end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
