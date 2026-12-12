module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Bundle

/-!
# Bundle sections
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}
variable {e : C.T → Mat s.n} {v w : C.T → s.n → ℂ}

def markSection (C : SNCModel V) (v : C.T → s.n → ℂ) (d : s.D) :=
  C.gauge d *ᵥ v (C.p d)

lemma markSection_smul (C : SNCModel V) (v) {g} (hg : g ∈ V.Γ) (d) :
    C.markSection v (g • d) = s.r g *ᵥ C.markSection v d := by
  rw [markSection,C.gauge_smul hg,C.p_smul hg,markSection,mulVec_mulVec]

lemma markSection_mulVec (C : SNCModel V) (e : C.T → Mat s.n) (v : C.T → s.n → ℂ) (d) :
    C.markSection (fun y => e y *ᵥ v y) d = C.mark e d *ᵥ v (C.p d) := by
  rw [mark,markSection,mulVec_mulVec]

lemma inv_mark_markSection (C : SNCModel V) (e v) (d) :
    (C.mark e d)⁻¹ *ᵥ C.markSection v d = (e (C.p d))⁻¹ *ᵥ v (C.p d) := by
  rw [mark,markSection,Matrix.mul_inv_rev,← mulVec_mulVec,imv (C.gauge_unit d)]

/-- Holomorphic section. -/
def HV (C : SNCModel V) (v : C.T → s.n → ℂ) (x : C.T) : Prop :=
  ∀ ⦃e⦄, C.Frame e x → HolAt (fun y => (e y)⁻¹ *ᵥ v y) x

lemma Frame.hv (he : C.Frame e x) (h : HolAt (fun y => (e y)⁻¹ *ᵥ v y) x) : C.HV v x :=
  fun _ hf => ((hf.ratio he).lit_mulVec h).congr (by
    filter_upwards [he.eventually] with y hy
    rw [← mulVec_mulVec,miv hy.unit])

lemma Frame.mulVec (he : C.Frame e x) (h : HolAt v x) :
    C.HV (fun y => e y *ᵥ v y) x :=
  he.hv (h.congr (he.eventually.mono fun _ hy => (imv hy.unit _).symm))

namespace HV

lemma eventually (h : C.HV v x) : ∀ᶠ y in 𝓝 x, C.HV v y :=
  ((C.frame_origin x).eventually.and (h (C.frame_origin x)).eventually).mono
    fun _ hy => hy.1.hv hy.2

lemma congr (h : C.HV v x) (eq : v =ᶠ[𝓝 x] w) : C.HV w x :=
  fun _ he => (h he).congr (eq.mono fun _ h => by simp only [h])

lemma zero : C.HV (fun _ => 0) x := fun _ _ => by
  simp only [mulVec_zero]
  exact regAt_const

lemma add (hv : C.HV v x) (hw : C.HV w x) : C.HV (fun y => v y + w y) x :=
  fun _ he => by
    simp only [mulVec_add]
    exact (hv he).add (hw he)

lemma smul {f : C.T → ℂ} (hv : C.HV v x) (hf : HolAt f x) :
    C.HV (fun y => f y • v y) x :=
  fun _ he => by
    simp only [mulVec_smul]
    exact hf.smul (hv he)

lemma presentation (hv : C.HV v x) (he : C.Frame e x) :
    ∃ f : C.T → s.n → ℂ, HolAt f x ∧
      C.markSection v =ᶠ[C.above x] (fun d => C.mark e d *ᵥ f (C.p d)) := by
  refine ⟨_,hv he,?_⟩
  filter_upwards [(C.tendsto_above x).eventually he.eventually] with d hd
  rw [mark,markSection,← mulVec_mulVec,miv hd.unit]

lemma soft (hv : C.HV v x) : Soft (C.above x) s.radius (C.markSection v) := by
  have he := C.frame_origin x
  obtain ⟨f,hf,eq⟩ := hv.presentation he
  exact (he.boundaryFrame.soft.mulVec
    (.of_tendsto (hf.continuousAt.tendsto.comp (C.tendsto_above x)))).congr eq.symm

lemma hol {d} (hv : C.HV v (C.p d)) : HolAt (C.markSection v) d := by
  have he := C.frame_origin (C.p d)
  obtain ⟨f,hf,eq⟩ := hv.presentation he
  exact ((C.self_above he.boundaryFrame.hol).lit_mulVec (hf.comp (C.holIsoAt d).holAt)).congr
    (eq.symm.filter_mono (C.nhds_le _))

lemma tendsto (hv : C.HV v x) (he : C.Frame e x) :
    Tendsto (fun d => (C.mark e d)⁻¹ *ᵥ C.markSection v d) (C.above x) (𝓝 ((e x)⁻¹ *ᵥ v x)) := by
  simp only [C.inv_mark_markSection]
  exact (hv he).continuousAt.tendsto.comp (C.tendsto_above _)

lemma limit (hv : C.HV v x) :
    Tendsto (fun d => (C.anchor x d)⁻¹ *ᵥ C.markSection v d) (C.above x) (𝓝 (v x)) := by
  have t := hv.tendsto (C.frame_origin x)
  rw [C.origin_self, Matrix.inv_eq_left_inv (one_mul _), one_mulVec] at t
  exact t.congr' ((C.mark_origin x).mono fun _ h => by simp only [h])

lemma ext (hv : C.HV v x) (hw : C.HV w x)
    (eq : C.markSection v =ᶠ[C.above x] C.markSection w) : v x = w x :=
  tendsto_nhds_unique (hv.limit.congr' (eq.mono fun _ h => by simp only [h])) hw.limit

end HV

section
variable {u : s.D → s.n → ℂ}

/-- Extending a presumed good section from its marking. -/
def sew (C : SNCModel V) (u : s.D → s.n → ℂ) (x : C.T) :=
  C.extendValue (fun d => (C.anchor x d)⁻¹ *ᵥ u d) x

lemma HV.sew_eq (hv : C.HV v x) (h : u =ᶠ[C.above x] C.markSection v) :
    C.sew u =ᶠ[𝓝 x] v := by
  filter_upwards [hv.eventually,C.eventually_eventually h] with y hy eq
  apply Filter.Tendsto.limUnder_eq
  exact hy.limit.congr' (eq.mono fun _ h => by simp only [h])

lemma Frame.sew_eq (he : C.Frame e x) (hw : HolAt w x)
    (h : u =ᶠ[C.above x] (fun d => C.mark e d *ᵥ w (C.p d))) :
    C.sew u =ᶠ[𝓝 x] (fun y => e y *ᵥ w y) :=
  (he.mulVec hw).sew_eq (h.trans (.of_forall fun _ => (C.markSection_mulVec ..).symm))

lemma sew_extends
    (hu : ∀ᶠ d in C.above x, HolAt u d)
    (hs : Soft (C.above x) s.radius u)
    (he : ∀ᶠ d in C.above x, ∀ g ∈ V.Γ, u (g • d) = s.r g *ᵥ u d) :
    C.HV (C.sew u) x ∧ C.markSection (C.sew u) =ᶠ[C.above x] u := by
  have f := C.frame_origin x
  have cv : C.Covered (fun d => (C.mark (C.origin x) d)⁻¹ *ᵥ u d) x := by
    apply covered_of_soft
    · filter_upwards [hu,f.boundaryFrame.hol,f.boundaryFrame.unit] with d a b c
      exact (b.lit_matInv c).lit_mulVec a
    · exact f.boundaryFrame.soft_inv.mulVec hs
    · filter_upwards [he] with d eq g hg
      rw [C.mark_smul _ hg, eq g hg, Matrix.mul_inv_rev, ← mulVec_mulVec, imv (s.runit _)]
  obtain ⟨w,hw,eq⟩ := cv
  have eq' : u =ᶠ[C.above x] (fun d => C.mark (C.origin x) d *ᵥ w (C.p d)) := by
    filter_upwards [f.boundaryFrame.unit,eq] with d unit e
    rw [← e, miv unit]
  have s := f.sew_eq hw eq'
  refine ⟨(f.mulVec hw).congr s.symm, EventuallyEq.trans ?_ eq'.symm⟩
  filter_upwards [(C.tendsto_above x).eventually s] with d e
  rw [markSection,e,mulVec_mulVec,mark]

end
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
