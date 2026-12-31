module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Duet
public import OAI.LieTheory.Langlands.HWAPI

/-!
# Weight correspondence
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace

variable {G P : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [Group P] [TopologicalSpace P] [IsCompactLie P]
  {T : SubTor G} {S : SubTor P} {r : G → P → Prop}

namespace Duet

def Harmony (D : Duet T S r) (A : T.Chamber) (B : S.Chamber) : Prop :=
  ∃ x, A.Strict x ∧ B.Strict (D.d x)

variable {D : Duet T S r} {A : T.Chamber} {B : S.Chamber}

omit [IsCompactLie G] [IsCompactLie P] in
theorem Harmony.symm : D.Harmony A B → D.symm.Harmony B A := by
  rintro ⟨x,h,h'⟩
  exact ⟨_,h',show A.Strict (D.d.symm (D.d x)) by simpa⟩

variable [HWTheory.{0}]

private theorem start {x} (dense : DenseRange fun n : ℤ => T.exp x ^ n) :
    ∃ C : T.Chamber, C.Strict x := by
  have reg : T.Regular x := by
    intro a ha k
    have mem := T.root_mem_X ha
    apply (T.dense_zpow_iff _).mp dense a mem (T.mem_roots.mp ha).1
    rw [T.char_exp mem,k,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
  exact ⟨⟨T.roots.filter (fun a => 0 < ⟪a,x⟫),x,reg,fun _ => Finset.mem_filter⟩,
    fun _ h => (Finset.mem_filter.mp h).2⟩

theorem start_pair (D : Duet T S r) : ∃ A B, D.Harmony A B := by
  obtain ⟨t,ht⟩ := drone T
  obtain ⟨x,rfl⟩ := T.exp_surjective t
  obtain ⟨A,h⟩ := start ht
  have dense := D.f.surjective.denseRange.comp ht D.f.continuous
  simp only [Function.comp_def,map_zpow,D.exp] at dense
  obtain ⟨B,h'⟩ := start dense
  exact ⟨A,B,x,h,h'⟩

variable {X : UDual G} {Y : UDual P}

theorem weights (D : Duet T S r) (m : Matched r X Y) :
    S.weights Y.val = (T.weights X.val).map D.k := by
  apply S.weights_eq_of_char_exp
  intro y
  obtain ⟨x,rfl⟩ := D.d.surjective y
  have eq : X.val.char (T.exp x).val = Y.val.char (S.exp (D.d x)).val := by
    rw [← D.exp]
    exact D.agree _ m
  rw [← eq,T.char_exp_weights,Multiset.map_map]
  simp only [Function.comp_def,D.inner]

theorem weight (D : Duet T S r) (m : Matched r X Y) {v : T.h}
    (h : v ∈ T.weights X.val) : D.k v ∈ S.weights Y.val := by
  rw [D.weights m]
  exact Multiset.mem_map.mpr ⟨v,h,rfl⟩

theorem Harmony.high [ConnectedSpace G] [ConnectedSpace P]
    (h : D.Harmony A B) (m : Matched r X Y) :
    D.k (A.highest X) = B.highest Y := by
  obtain ⟨x,l,r'⟩ := h
  have gt := B.rootLE_highest D.max' Y (D.weight m (A.highest_mem_weights D.max X))
  have top := B.highest_mem_weights D.max' Y
  rw [D.weights m] at top
  obtain ⟨v,hv,e⟩ := Multiset.mem_map.mp top
  rw [← e] at gt ⊢
  by_contra k
  have a := gt.inner_lt k r'
  rw [D.inner,D.inner] at a
  exact lt_asymm a ((A.rootLE_highest D.max X hv).inner_lt
    (fun w => k (congrArg _ w.symm)) l)

end Duet
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
