module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.VecTwist
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain

/-!
# Visibility of any nonzero section in any interior germ
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

lemma continue_zero {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [PreconnectedSpace X] {x : X} {P : X → Prop}
    (h : ∀ y, ∃ f : X → ℂ, HolAt f y ∧ ∀ᶠ z in 𝓝 y, P z ↔ f z = 0)
    (hx : ∀ᶠ y in 𝓝 x, P y) : ∀ y, P y := by
  let S := interior {y | P y}
  have cl : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    obtain ⟨f,hf,e⟩ := h y
    have eq : ∀ᶠ z in 𝓝 y, f z = 0 := by
      apply (hasDim_cdim _).eventuallyEq hf regAt_const
      refine ((mem_closure_iff_frequently.mp hy).and_eventually e.eventually_nhds).mono ?_
      rintro z ⟨hz,ez⟩
      exact (ez.and (mem_interior_iff_mem_nhds.mp hz)).mono fun _ ht => ht.1.mp ht.2
    exact mem_interior_iff_mem_nhds.mpr ((e.and eq).mono fun _ hz => hz.1.mpr hz.2)
  have all := (show IsClopen S from ⟨cl,isOpen_interior⟩).eq_univ
    ⟨x,mem_interior_iff_mem_nhds.mpr hx⟩
  exact fun y => interior_subset (show y ∈ S by rw [all]; trivial)

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}
variable {e f : C.T → Mat s.n} {v w : C.T → s.n → ℂ}
variable {d k : ℕ} {a : C.T → ℂ} {i : C.ι}

lemma markSection_strip (C : SNCModel V) (d i v p) :
    C.markSection (C.strip d i v) p = (C.projModel.v (C.p p) i ^ d)⁻¹ • C.markSection v p :=
  mulVec_smul ..

lemma vo_ext (hv : v ∈ C.VO d) (h : ∀ p, C.markSection v p = 0) : v = 0 := by
  funext x
  obtain ⟨i,hi⟩ := C.projModel.some x
  have e := (hv x hi).ext HV.zero (.of_forall fun p => by
    rw [C.markSection_strip,h,smul_zero,markSection,mulVec_zero])
  simpa [strip,hi] using e

variable {ℓ : (s.n → ℂ) →L[ℂ] ℂ} {p : s.D}

lemma vo_continue (hv : v ∈ C.VO d)
    (h : ∀ᶠ q in 𝓝 p, ℓ (C.markSection v q) = 0) :
    ∀ q, ℓ (C.markSection v q) = 0 := by
  have : CManifold s.D := ⟨fun q => ⟨_,(C.holIsoAt q).hasDim_iff.mpr (hasDim_cdim _)⟩⟩
  refine continue_zero (fun q => ?_) h
  obtain ⟨i,hi⟩ := C.projModel.some (C.p q)
  refine ⟨_,(hv (C.p q) hi).hol.lit_clm ℓ,?_⟩
  filter_upwards [C.continuous.continuousAt.eventually (C.projModel.open_v hi)] with z hz
  simp [C.markSection_strip,hz]

lemma vo_visibility (B : HasHeckeForms V) (hv : v ∈ C.VO d) (hℓ : ℓ ≠ 0)
    (h : ∀ᶠ q in 𝓝 p, ℓ (C.markSection v q) = 0) : v = 0 := by
  refine vo_ext hv fun q => ?_
  let u := C.markSection v q
  have eq (A : Mat s.n) : ℓ (A *ᵥ u) = 0 := by
    have hm : A ∈ Submodule.span ℂ (s.r '' (V.Γ : Set s.G)) := by rw [B.span]; trivial
    induction hm using Submodule.span_induction with
    | mem _ hg =>
      obtain ⟨g,hg,rfl⟩ := hg
      exact (C.markSection_smul v hg q) ▸ vo_continue hv h (g • q)
    | zero => simp
    | add _ _ _ _ h k => rw [add_mulVec,map_add,h,k,add_zero]
    | smul _ _ _ h => rw [smul_mulVec,map_smul,h,smul_zero]
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change u i ≠ 0 at hi
  apply hℓ
  ext w
  let A := vecMulVec w (Pi.single i (u i)⁻¹)
  have e : A *ᵥ u = w := by simp [A,vecMulVec_mulVec,hi]
  rw [← e,eq]
  rfl

lemma vo_zero (hv : v ∈ C.VO d) (h : ∀ᶠ y in 𝓝 x, v y = 0) : v = 0 := by
  obtain ⟨y,hy,p,rfl⟩ := mem_closure_iff_nhds.mp (C.dense_p x) _ h.eventually_nhds
  refine vo_ext hv fun q => funext fun j =>
    vo_continue (ℓ := ContinuousLinearMap.proj j) (p := p) hv ?_ q
  filter_upwards [C.continuous.continuousAt.eventually hy] with z hz
  rw [markSection,hz,mulVec_zero,map_zero]

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
