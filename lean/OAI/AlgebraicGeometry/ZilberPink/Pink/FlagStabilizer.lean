module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainSlices
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup

/-!
# The flag stabilizer and its Lie algebra
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge

open QGrp
open scoped RealApproximation Matrix.Norms.Operator

variable {G : QGrp} (h : Hodge G)

lemma day_limit (X) : X ∈ h.day ↔
    ∃ y, Tendsto (fun t => G.ad (h (FiltrationLimits.hodge.path t)) X) drip (𝓝 y) := by
  have e : X ∈ h.day ↔
      ∃ y, Tendsto (fun t => (t.val : ℂ) ^ (-(0:ℤ)) • G.ad (h (FiltrationLimits.hodge.path t)) X) drip (𝓝 y) :=
    ⟨fun hx => FiltrationLimits.hodge.tendsto h.adj (d := 0) hx,fun ⟨_,hy⟩ =>
      FiltrationLimits.hodge.detect h.adj (d := 0) hy⟩
  simpa using e

lemma day_stab (X : G.lie) :
    X ∈ h.day ↔ ∀ j v, v ∈ h.F j → X.val *ᵥ v ∈ h.F j := by
  have c : IsClosedEmbedding (fun X : G.lie => X.val) :=
    .subtypeVal G.lie.toSubmodule.closed_of_finiteDimensional
  rw [day_limit,exists_lim_closed c,exists_lim_matrix,F_eq]
  simpa only [ad_val,hue_act,mulVecLin_apply,mulVec_mulVec,map_inv,mul_assoc,FiltrationLimits.hodge_step] using
    (FiltrationLimits.hodge.filtered_iff h.hue h.hue X.val.mulVecLin).symm

def dawn : Subgroup G :=
  ⨅ j, subspaceStab (tautRep G.sub) (h.F j)

lemma closed_dawn : ZClosed (SetLike.coe h.dawn) := by
  rw [dawn,Subgroup.coe_iInf]
  exact zClosed_iInter fun _ => (coeffRegular_taut _).zClosed_subspaceStab _

lemma dawn_iff (g : G) :
    g ∈ h.dawn ↔ ∀ j v, v ∈ h.F j → G.mat g *ᵥ v ∈ h.F j :=
  Subgroup.mem_iInf

lemma mem_dawn (g : G) : g ∈ h.dawn ↔ Align g h h := by
  refine ⟨fun e j v => ⟨(h.dawn_iff g).mp e j v,fun a => ?_⟩,fun e =>
    (h.dawn_iff g).mpr fun j v => (e j v).mp⟩
  simpa only [mulVec_mulVec,← G.mat_mul,inv_mul_cancel,G.mat_one,one_mulVec] using
    (h.dawn_iff _).mp (h.dawn.inv_mem e) j _ a

lemma ex_dawn {X} (hx : X ∈ h.day) : G.ex X ∈ h.dawn := by
  obtain ⟨y,hy⟩ := (h.day_limit _).mp hx
  rw [mem_dawn]
  simp only [Align,F_eq]
  apply (h.shade_iff FiltrationLimits.hodge _ h).mpr
  exact ⟨G.ex y, ((G.continuous_ex.tendsto _).comp hy).congr (fun t => by
    rw [Function.comp_apply,G.ex_ad,mul_assoc])⟩

def dawnSub : Subgroup (GL G.n ℂ) := h.dawn.map G.sub.subtype

lemma closed_dawnSub : ZClosed (SetLike.coe h.dawnSub) :=
  G.closed.image_val h.closed_dawn

lemma comap_dawnSub : h.dawnSub.comap G.sub.subtype = h.dawn :=
  h.dawn.comap_map_eq_self_of_injective G.sub.subtype_injective

lemma slice_dawnSub : G.slice h.dawnSub = h.day := by
  apply le_antisymm
  · have f (j) : RepStable (tautRep h.dawnSub) (h.F j) := by
      rintro ⟨_,g,hg,rfl⟩ v hv
      exact (h.dawn_iff g).mp hg j _ hv
    intro X hx
    let x : lieOf h.dawnSub := ⟨X.val,hx⟩
    apply (h.day_stab X).mpr
    intro j v hv
    change x.val *ᵥ v ∈ _
    rw [← lieDeriv_taut_apply]
    exact (f j).lieDeriv_mem _ x hv
  · intro X hx
    have t := steam_slice (G := G) h.closed_dawnSub
    rw [h.comap_dawnSub] at t
    exact (t.mem_iff X).mpr fun r => h.ex_dawn ((h.day.restrictScalars ℝ).smul_mem r hx)

lemma steam_dawn : AnalyticSubgroup h.dawn (h.day.restrictScalars ℝ) := by
  have t := steam_slice (G := G) h.closed_dawnSub
  rwa [h.comap_dawnSub,h.slice_dawnSub] at t
