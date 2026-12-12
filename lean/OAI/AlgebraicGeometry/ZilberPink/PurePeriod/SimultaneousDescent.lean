module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FormInterpolation
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineSpace

/-!
# Synchronizing Forms under all wild derivatives
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG

-- Lemma from PeriodRelations.W.GeometryCompare (extract_dual),
-- reused here so as not to pull in unrelated dependencies.
lemma extract_dual {k V α : Type} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (e : α → Module.Dual k V)
    (h : ∀ x, (∀ a, e a x = 0) → x = 0) :
    ∃ (ι : Type) (_ : Finite ι) (p : ι → α) (l : V ≃ₗ[k] (ι → k)),
      ∀ x i, l x i = e (p i) x := by
  have span : Submodule.span k (Set.range e) = ⊤ := by
    refine Subspace.dualCoannihilator_dualAnnihilator_eq.symm.trans ?_
    rw [Submodule.dualAnnihilator_eq_top_iff]
    exact le_bot_iff.mp fun x hx => h x fun a =>
      (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨a,rfl⟩)
  obtain ⟨ι,b,hb⟩ : ∃ (ι : Type) (b : Module.Basis ι k (Module.Dual k V)),
      Set.range b ⊆ Set.range e :=
    ⟨_, Module.Basis.ofSpan span.ge, Module.Basis.ofSpan_subset span.ge⟩
  choose p hp using fun i => hb ⟨i,rfl⟩
  refine ⟨ι,b.linearIndependent.finite,p,(Module.evalEquiv k V).trans (b.constr k).symm,?_⟩
  intro x i
  rw [hp]
  exact b.constr_symm_apply _ _ _

namespace FlagLine
variable {s : PureDomain} (V : PeriodQuotient s) (L : FlagLine s)

/-- Forms with a common eigenvalue. -/
def CommonScalar {ι : Type} (f : ι → s.D → L.m → ℂ) : Prop :=
  ∀ (C : SNCModel V) (δ : CDer) (W : C.EquivariantDerivation δ),
    ∃ a : ℂ, ∀ i, ∀ d ∈ W.steady L,
      (W.rays L d).act (f i d) = a • f i d

lemma eval {d v} (hv : v ∈ L.line d) (hn : v ≠ 0) :
    ∃ e : Module.Dual ℂ (L.formSpace V.Γ), ∀ f, e f • v = f.val d := by
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  refine ⟨p.comp ((LinearMap.proj d).comp (L.formSpace V.Γ).subtype),fun f => ?_⟩
  obtain ⟨a,h⟩ := L.line_mul hv hn ((L.form f).mem d)
  change p (f.val d) • v = _
  rw [← h,map_smul,hp,smul_eq_mul,mul_one]

lemma r_smul_ne (g : s.G) {v} (hn : v ≠ 0) : L.R (s.r g) *ᵥ v ≠ 0 := by
  intro eq
  apply hn
  rw [← one_mulVec v,← mat_inv_mul (L.unit (s.runit g)),← mulVec_mulVec,eq,mulVec_zero]

lemma sync_basis (T : SNCModel V) :
    ∃ (ι : Type) (_ : Fintype ι), ∃ b : Module.Basis ι ℂ (L.formSpace V.Γ),
      L.CommonScalar V (fun i => (b i).val) := by
  obtain ⟨d,hd⟩ := s.cm_ne
  obtain ⟨v,hv,n⟩ := L.line_nonzero d
  choose e he using fun g : s.H =>
    L.eval V ((L.mem_smul_iff g.val _).mpr hv) (L.r_smul_ne g.val n)
  have := T.finite_formSpace L
  obtain ⟨ι,fi,p,b,hb⟩ := extract_dual e (by
    intro f h
    apply Subtype.ext
    apply (s.dense_orbit d).equalizer
      (continuous_iff_continuousAt.mpr fun x => ((L.form f).hol x).continuousAt) continuous_const
    funext g
    exact (he g f).symm.trans (by rw [h,zero_smul]; rfl))
  classical
  let := Fintype.ofFinite ι
  let B := (Pi.basisFun ℂ ι).map b.symm
  refine ⟨ι,inferInstance,B,fun C δ W => ?_⟩
  obtain ⟨a,ha⟩ := L.line_mul hv n (W.act_line L hd hv)
  refine ⟨a,fun i x hx => ?_⟩
  let g : L.formSpace V.Γ := ⟨_,W.delta_form (L.form (B i))⟩
  have eq : g = a • B i := by
    apply b.injective
    funext j
    have t : e (p j) (B i) = if j = i then 1 else 0 := by
      simp [← hb,B,Pi.single_apply]
    rw [hb,hb]
    apply smul_left_injective ℂ (L.r_smul_ne (p j).val n)
    beta_reduce
    rw [he,he]
    change W.delta L (B i).val _ = a • (B i).val _
    rw [W.delta_cm (L.form _) (s.cm_stable _ (p j).property hd),← he,t]
    split
    · rw [one_smul,W.act_rays L (p j).property,← ha,mulVec_smul]
    · rw [zero_smul,map_zero,smul_zero]
  exact (W.delta_eq (L.form _) hx).symm.trans (congrFun (congrArg Subtype.val eq) x)

end FlagLine
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
