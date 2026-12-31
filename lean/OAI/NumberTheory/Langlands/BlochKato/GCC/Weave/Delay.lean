module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Echo
public import OAI.LieTheory.Langlands.TorusAPI

/-!
# Maximal torus matching
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands Langlands

open Function
open scoped RealInnerProductSpace

variable {G P : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [Group P] [TopologicalSpace P] [IsCompactLie P]
  {T : SubTor G} {S : SubTor P} {r : G → P → Prop}

variable [TorusTheory.{0}]

theorem drone (T : SubTor G) :
    ∃ x : T.S, DenseRange (fun n : ℤ => x ^ n) := by
  borelize G
  exact T.ae_dense_zpow.exists

variable [ConnectedSpace G] [ConnectedSpace P]

omit [ConnectedSpace P] in
private theorem hit (e : Echo r) (hT : T.IsMax) (y : P) :
    ∃ f : T.S →ₜ* P, Injective f ∧ (∀ x : T.S, Agrees r x.val (f x)) ∧ ∃ x, f x = y := by
  obtain ⟨d,hd⟩ := drone T
  obtain ⟨g,inj,ag⟩ := e.embed ⟨T.S.subtype,continuous_subtype_val⟩ Subtype.val_injective d hd
  obtain ⟨u,hu⟩ := e.right y
  obtain ⟨t,ht⟩ := hT.exists_isConj u
  obtain ⟨z,hz⟩ := isConj_iff.mp (e.transfer (ag t) (agrees hu) ht.symm)
  let c : P →ₜ* P := ⟨(MulAut.conj z).toMonoidHom,
    show Continuous (fun p => z * p * z⁻¹) by fun_prop⟩
  exact ⟨c.comp g,(MulAut.conj z).injective.comp inj,fun x =>
    (ag x).conj (.refl _) (isConj_iff.mpr ⟨z,rfl⟩),t,hz⟩

theorem Echo.torus (e : Echo r) (hT : T.IsMax) (hS : S.IsMax) :
    ∃ f : T.S ≃ₜ* S.S, ∀ x : T.S, Agrees r x.val (f x).val := by
  obtain ⟨y,hy⟩ := drone S
  obtain ⟨g,inj,ag,t,ht⟩ := hit e hT y.val
  have mem (x : T.S) : g x ∈ S.S := by
    have k (s : S.S) : s.val * g x = g x * s.val := by
      induction s using hy.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih n =>
        change y.val ^ n * g x = g x * y.val ^ n
        rw [← ht,← map_zpow,← map_mul,← map_mul,mul_comm]
    rw [← hS.centralizer_eq]
    exact Subgroup.mem_centralizer_iff.mpr fun p hp => k ⟨p,hp⟩
  let f := g.codRestrict S.S mem
  have onto : Surjective f := by
    intro s
    change s ∈ Set.range f
    refine hy.induction_on s (isCompact_range f.continuous).isClosed ?_
    intro n
    exact ⟨t ^ n,by rw [map_zpow,show f t = y from Subtype.ext ht]⟩
  exact ⟨compactEquiv f ⟨fun _ _ h => inj (congrArg Subtype.val h),onto⟩,ag⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
