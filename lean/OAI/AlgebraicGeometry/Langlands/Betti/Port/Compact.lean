module

public import OAI.AlgebraicGeometry.Langlands.Betti.Port
public import Mathlib.Topology.Separation.Hausdorff

/-! Local-to-global for cochain complexes satisfying Mayer–Vietoris:
local acyclicity implies vanishing near a compact. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Port

open Topology TopologicalSpace Set EtaleTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable {K L : Set X} {U : Opens X}

private lemma compact_nhds (k : IsCompact K) {x : X} (h : x ∈ U) :
    ∃ L : Set X, L ∈ 𝓝[K] x ∧ IsCompact L ∧ L ⊆ K ∧ L ⊆ U := by
  obtain ⟨A,B,o,p,a,b,d⟩ := (k.diff U.isOpen).separation_of_notMem
    (show x ∉ K \ U from fun e => e.2 h)
  refine ⟨K \ A, mem_nhdsWithin.mpr ⟨B,p,b,fun _ e =>
    ⟨e.2, fun t => disjoint_left.mp d t e.1⟩⟩, k.diff o, sdiff_subset, ?_⟩
  exact fun _ e => by_contra fun t => e.2 (a ⟨e.1,t⟩)

private lemma cross_nhds (k : IsCompact K) (l : IsCompact L) (h : K ∩ L ⊆ U) :
    ∃ A B : Opens X, K ⊆ A ∧ L ⊆ B ∧ A ⊓ B ≤ U := by
  rw [← U.isOpen.mem_nhdsSet, k.nhdsSet_inter_eq l] at h
  obtain ⟨A,a,B,b,e⟩ := Filter.mem_inf_iff.mp h
  obtain ⟨V,o,h,v⟩ := mem_nhdsSet_iff_exists.mp a
  obtain ⟨W,p,i,w⟩ := mem_nhdsSet_iff_exists.mp b
  exact ⟨⟨V,o⟩,⟨W,p⟩,h,i,show V ∩ W ⊆ U from e.symm ▸ inter_subset_inter v w⟩

variable {P Q : Port X}

omit [T2Space X] in
lemma delta_shrink (g : P.Good) {A A' B B' : Opens X}
    (a : A' ≤ A) (b : B' ≤ B) (i x) :
    (P.res (sup_le_sup a b)).H _ ((g.mv A B).δ i x) =
    (g.mv A' B').δ i ((P.res (inf_le_inf a b)).H i x) := by
  refine ((g.mv A B).naturality (g.mv A' B')
    _ (P.res a) (P.res b) _ ?_ ?_ ?_ ?_ i x).symm <;> intros <;> rw [comp,comp]

lemma diesNear_union (g : P.Good) (k : IsCompact K) (l : IsCompact L)
    {i} (ih : ∀ j, i = j+1 → ∀ U : Opens X, K ∩ L ⊆ U →
      ∀ x : (P.obj U).H j, P.DiesNear (K ∩ L) j x)
    {x : (P.obj U).H i} (h : P.DiesNear K i x) (h' : P.DiesNear L i x) :
    P.DiesNear (K ∪ L) i x := by
  obtain ⟨A,a,u,p⟩ := h
  obtain ⟨B,b,v,q⟩ := h'
  have h₀ := sup_le a b
  have s : (P.res le_sup_left).H i ((P.res h₀).H i x) = 0 := (P.compH ..).trans p
  have t : (P.res le_sup_right).H i ((P.res h₀).H i x) = 0 := (P.compH ..).trans q
  cases i with
  | zero =>
    refine ⟨_, h₀, union_subset_union u v, (g.mv A B).injective ?_ ?_⟩
    · rw [s,map_zero]
    · rw [t,map_zero]
  | succ i =>
    obtain ⟨y,e⟩ := ((g.mv A B).exact_left i _).mp ⟨s,t⟩
    obtain ⟨C,c,m,n⟩ := ih i rfl _ (inter_subset_inter u v) y
    obtain ⟨D,E,d,f,r⟩ := cross_nhds k l m
    have h₁ : A ⊓ D ≤ A := inf_le_left
    have h₂ : B ⊓ E ≤ B := inf_le_left
    have h₃ : A ⊓ D ⊓ (B ⊓ E) ≤ C := (inf_le_inf inf_le_right inf_le_right).trans r
    refine ⟨_,(sup_le_sup h₁ h₂).trans h₀,
      union_subset_union (subset_inter u d) (subset_inter v f),?_⟩
    rw [← compH _ h₀ (sup_le_sup h₁ h₂), ← e, delta_shrink g h₁ h₂,
      ← compH _ c h₃, n, map_zero, map_zero]

lemma zeroNear_compact (g : P.Good) (k : IsCompact K) (h : ∀ x ∈ K, P.ZeroNear {x}) :
    P.ZeroNear K := by
  intro i
  induction i using Nat.strong_induction_on generalizing K with
  | h i ih =>
    intro U u x
    suffices ∃ A, K ⊆ A ∧ A ⊆ K ∧ IsCompact A ∧ P.DiesNear A i x by
      obtain ⟨A,a,b,_,t⟩ := this
      rwa [Subset.antisymm a b]
    apply k.induction_on (p := fun T => ∃ A, T ⊆ A ∧ A ⊆ K ∧ IsCompact A ∧ P.DiesNear A i x)
    · refine ⟨∅, empty_subset _, empty_subset _, isCompact_empty, ⊥, bot_le, empty_subset _, ?_⟩
      generalize (P.res (bot_le (a := U))).H i x = y
      induction y using Cx.induction with
      | cls y hy =>
        exact (Cx.cls_congr _ ((g.empty i).allEq y 0)).trans (Cx.cls_zero _)
    · rintro _ _ e ⟨A,a,b⟩
      exact ⟨A,e.trans a,b⟩
    · rintro _ _ ⟨A,a,b,s,p⟩ ⟨B,a',b',t,q⟩
      exact ⟨_, union_subset_union a a', union_subset b b', s.union t,
        diesNear_union g s t (fun j eq _ h' => ih j (by omega) (s.inter t)
          (fun _ hx => h _ (b hx.1)) h') p q⟩
    · intro z hz
      obtain ⟨V,r,v,e⟩ := h z hz i (singleton_subset_iff.mpr (u hz)) x
      obtain ⟨L,n,l,a,b⟩ := compact_nhds k (show z ∈ V from v rfl)
      exact ⟨L,n,L,subset_rfl,a,l,V,r,b,e⟩

lemma Hom.qiNear_compact (f : P.Hom Q) (p : P.Good) (q : Q.Good)
    (k : IsCompact K) (h : ∀ x ∈ K, f.QINear {x}) : f.QINear K :=
  (f.qiNear_iff _).mpr (zeroNear_compact (f.good_fiber p q) k fun x hx =>
    (f.qiNear_iff _).mp (h x hx))

lemma Hom.qi_compact [CompactSpace X] (f : P.Hom Q) (p : P.Good) (q : Q.Good)
    (h : ∀ x, f.QINear {x}) : (f.app ⊤).QI :=
  f.qiNear_univ.mp (f.qiNear_compact p q isCompact_univ fun x _ => h x)

end OAI.AlgebraicGeometry.Langlands.Betti.Port
