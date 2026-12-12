module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.CoefficientDerivation
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineRepresentation
import OAI.NumberTheory.Transcendence.Geo.An.IFT
import OAI.Analysis.AnalyticFiber
import OAI.Analysis.Nash.DifferentialRank

/-!
# Reading coordinates off the filtration

Local holomorphic inverse from the FlagLine ambient space, valid for
the whole punctured lines.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG
namespace FlagLine

variable {s : PureDomain} (L : FlagLine s)

/-- A reading lens for the FlagLine near d. -/
def Lens (τ : (L.m → ℂ) → s.D) (d : s.D) : Prop :=
  ∀ᶠ y in 𝓝 d, ∀ v ∈ L.line y, v ≠ 0 → τ v = y ∧ HolAt τ v

variable {L} {τ : (L.m → ℂ) → s.D} {d : s.D}

lemma Lens.read (h : L.Lens τ d) {v} (hv : v ∈ L.line d) (hn : v ≠ 0) :
    τ v = d ∧ HolAt τ v :=
  Filter.Eventually.self_of_nhds h v hv hn

lemma Lens.eventually (h : L.Lens τ d) :
    ∀ᶠ y in 𝓝 d, L.Lens τ y :=
  Filter.Eventually.eventually_nhds h

lemma Lens.push (h : L.Lens τ d) (g : s.G) {c : ℂ} (hc : c ≠ 0) :
    L.Lens (fun v => g • τ (c • (L.R (s.r g⁻¹) *ᵥ v))) (g • d) := by
  have t := (s.hol g⁻¹ (g • d)).continuousAt.tendsto
  rw [inv_smul_smul] at t
  filter_upwards [t.eventually h.eventually] with y hy
  intro v hv hn
  have r : L.R (s.r g⁻¹) *ᵥ v ≠ 0 := by
    intro eq
    apply hn
    rw [← one_mulVec v,← mat_inv_mul (L.unit (s.runit g⁻¹)),← mulVec_mulVec,eq,mulVec_zero]
  obtain ⟨e,k⟩ := hy.read ((L.line _).smul_mem c ((L.mem_smul_iff _ _).mpr hv))
    (smul_ne_zero hc r)
  have f : HolAt (fun w => c • (L.R (s.r g⁻¹) *ᵥ w)) v :=
    regAt_const.smul (regAt_const.lit_mulVec regAt_id)
  exact ⟨by rw [e,smul_inv_smul], (s.hol _ _).comp (k.comp (f := fun w => c • (L.R (s.r g⁻¹) *ᵥ w)) f)⟩

open OAI.Analysis

variable {I : Type} [Fintype I]

private lemma immersion {c : (I → ℂ) → s.D} {f : (I → ℂ) → L.m → ℂ} {a} {P : (I → ℂ) → Prop}
    (hc : HolIsoAt c a) (hf : HolAt f a)
    (hn : f a ≠ 0) (hm : ∀ y, f y ∈ L.line (c y))
    (hp : ∀ᶠ y in 𝓝 a, P y) :
    ∃ x, P x ∧ HolIsoAt c x ∧ HolImmersionAt f x := by
  obtain ⟨U,hU,o,e⟩ := mem_nhds_iff.mp (hp.and (hc.eventually.and
    (hf.eventually.and (hf.continuousAt.eventually_ne hn))))
  let r := differentialRank f
  have fin : (r '' U).Finite := by
    apply (finite_Iic (Module.finrank ℂ (L.m → ℂ))).subset
    rintro _ ⟨x,-,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_max_image _ id fin ⟨_,mem_image_of_mem _ e⟩
  obtain ⟨p,iso,hol,n⟩ := hU hx
  refine ⟨x,p,iso,.of_fderiv_injective hol (injective_fderiv_of_isolated
    (holAt_iff.mp hol) (mem_of_superset (o.mem_nhds hx) fun y hy => h _ (mem_image_of_mem _ hy)) ?_)⟩
  have t : ∀ᶠ y in 𝓝 (c x), y ∈ ({z | f x ∈ L.line z} \ {c x})ᶜ :=
    ((L.line_finite n).sdiff).isClosed.isOpen_compl.mem_nhds fun hy => hy.2 rfl
  filter_upwards [iso.holAt.continuousAt.eventually t, localInv_left iso] with y hy e
  intro eq
  have r : c y = c x := by_contra fun ne => hy ⟨show f x ∈ L.line _ by rw [← eq]; exact hm y, ne⟩
  exact e.symm.trans ((congrArg _ r).trans (localInv_apply iso))

lemma lens_of_generator {z : s.D → I → ℂ} {f : s.D → L.m → ℂ}
    (hz : HolIsoAt z d) (hf : HolAt f d)
    (hn : f d ≠ 0) (hm : ∀ y, f y ∈ L.line y) :
    ∃ τ, L.Lens τ d := by
  let c := localInv z d
  have hc := holIsoAt_localInv hz
  have he : c (z d) = d := localInv_apply hz
  have h : HolAt (f ∘ c) (z d) :=
    (by rw [he]; exact hf : HolAt f (c (z d))).comp hc.holAt
  obtain ⟨i,hi⟩ : ∃ i, f (c (z d)) i ≠ 0 := by
    rw [he]; by_contra! neg; exact hn (funext neg)
  let n (v : L.m → ℂ) := (v i)⁻¹ • v
  have hol (v) (hv : v i ≠ 0) : HolAt n v :=
    ((regAt_id.apply i).inv hv).smul regAt_id
  have k := (hol _ hi).comp (f := f ∘ c) h
  obtain ⟨x,hx,iso,u⟩ := immersion hc k
    (smul_ne_zero (inv_ne_zero hi) (by simpa only [Function.comp_apply,he]))
    (fun y => Submodule.smul_mem _ _ (hm _))
    ((h.apply i).continuousAt.eventually_ne hi).eventually_nhds
  obtain ⟨r,hr,eq⟩ := u.exists_retract
  obtain ⟨g,-,e⟩ := s.trans (c x) d
  rw [← e]
  refine ⟨_,Lens.push (τ := c ∘ r ∘ n) ?_ g one_ne_zero⟩
  rw [Lens,← iso.map_nhds_eq,eventually_map]
  filter_upwards [hx,iso.holAt.eventually,
    u.holAt.continuousAt.eventually hr.eventually,eq] with y hy a b ey
  intro v hv ne
  obtain ⟨t,ht⟩ := L.line_mul hv ne (hm (c y))
  change f (c y) i ≠ 0 at hy
  rw [← ht, Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff] at hy
  have nv : (n ∘ f ∘ c) y = n v := by
    simp only [Function.comp_apply,n,← ht]
    rw [Pi.smul_apply,smul_eq_mul,smul_smul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ hy.1,mul_one]
  have eq : r (n v) = y := by rw [← nv]; exact ey
  exact ⟨congrArg c eq, (eq.symm ▸ (a : HolAt c y) : HolAt c (r (n v))).comp
    (f := r ∘ n) ((nv ▸ b : HolAt r (n v)).comp (hol _ hy.2))⟩

end FlagLine
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
