module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry.TimeTree

import Mathlib.Analysis.Real.Cardinality


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry

open Rings Function
open Cardinal Ordinal

private lemma small_union {ι : Type} (h : #ι < #ℝ)
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Countable) :
    #(⋃ i, s i) < #ℝ := by
  have le : ⨆ i, #(s i) ≤ ℵ₀ := ciSup_le' fun i => by
    have : Countable (s i) := hs i
    exact mk_le_aleph0
  exact (mk_iUnion_le s).trans_lt (mul_lt_of_lt (by simp) h (le.trans_lt (by simp)))

private lemma avoid (M : ModelPlan) (s : Set ℝ) (h : #s < #ℝ) :
    ∃ x ∈ M.axes, Disjoint (M.pool x) s := by
  by_contra! ne
  choose f hf sf using fun i : M.axes => Set.not_disjoint_iff.mp (ne _ i.property)
  have k : Injective f := by
    intro i j e
    apply Subtype.ext
    by_contra p
    exact Set.disjoint_iff_forall_ne.mp (M.pool_disjoint i.2 j.2 p) (hf i) (hf j) e
  exact h.not_ge ⟨M.continuum.some.trans ((⟨f,k⟩ : _ ↪ ℝ).codRestrict s sf)⟩

private lemma label {ι : Type} (h : #ι ≤ #ℝ) (L : ι → ModelPlan) :
    ∃ f : ι → ℝ, (∀ i, f i ∈ (L i).axes) ∧
      ∀ i j, i ≠ j → Disjoint ((L i).pool (f i)) ((L j).pool (f j)) := by
  obtain ⟨r,k,e⟩ := exists_ord_eq ι
  have step i (g : (j : ι) → r j i → ℝ) :
      ∃ x ∈ (L i).axes, ∀ j (l : r j i), Disjoint ((L i).pool x) ((L j).pool (g j l)) := by
    have seg : #{j // r j i} < #ℝ := by
      apply lt_of_lt_of_le _ h
      rw [← card_typein, ← Cardinal.lt_ord, e]
      exact typein_lt_type r i
    let s (j : {j // r j i}) := (L j.val).pool (g j j.2)
    obtain ⟨x,hx,d⟩ := avoid (L i) _ (small_union seg s fun j => (L j.val).countable_pool _)
    exact ⟨x,hx,fun j l => d.mono_right (Set.subset_iUnion s ⟨j,l⟩)⟩
  choose F mem dis using step
  let f := k.wf.fix F
  have recu i : f i = F i (fun j _ => f j) := k.wf.fix_eq F i
  have down i j (l : r j i) : Disjoint ((L i).pool (f i)) ((L j).pool (f j)) := by
    rw [recu i]; exact dis i _ j l
  refine ⟨f,fun i => by rw [recu i]; exact mem .., fun i j ne => ?_⟩
  rcases trichotomous_of r i j with g | g | g
  · exact (down j i g).symm
  · exact (ne g).elim
  · exact down i j g

public lemma Pantry.orchard (P : Pantry) : Nonempty (Orchard P) := by
  have h : #(Node ℝ) ≤ #ℝ := by
    have c : #Path ≤ ℵ₀ := mk_le_aleph0
    rw [Node, mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul_right c _).trans (by simp)
  obtain ⟨f,m,d⟩ := label h (plan P)
  exact ⟨⟨ℝ,.refl _, f,m,d _ _⟩⟩

@[expose] public def solo (M : ModelPlan) : Pantry :=
  ⟨M, fun _ => M⟩

variable {ι : Type} {M : ModelPlan}

private lemma solo_plan (s : Node ι) :
    plan (solo M) s = M := by
  unfold plan; cases s.2.val.head? <;> rfl

public lemma orchard_of_forest (G : ModelPlan.Forest M) :
    ∃ F : Orchard (solo M), ∀ N, (G.plan N).Fits (F.layer ⊤ N) := by
  classical
  obtain ⟨e⟩ : Nonempty (Path ↪ ℕ) := by
    change #Path ≤ #ℕ
    rw [mk_nat]
    exact mk_le_aleph0
  let o : Path := ⟨[], .nil⟩
  let a := e.trans (Equiv.swap (e o) 0).toEmbedding
  have a0 : a o = 0 := Equiv.swap_apply_left ..
  let p (s : Node G.index) := G.label (s.1,a s.2)
  have inj : Injective p := by
    intro s t h
    have eq := Prod.mk.inj (G.label.injective h)
    exact Prod.ext eq.1 (a.injective eq.2)
  let F : Orchard (solo M) := {
    index := G.index
    size := G.size
    label s := p s
    mem s := by rw [solo_plan]; exact (p s).2
    apart {s t} h := by
      rw [solo_plan,solo_plan]
      exact M.pool_disjoint (p s).2 (p t).2 (fun eq => inj.ne h (Subtype.ext eq))
  }
  have rt (i : G.index) : F.label (root i) = G.head i := by
    change (G.label (i,a o)).val = _
    rw [a0]; rfl
  refine ⟨F, fun N => ⟨?_,?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,alive_root _ _,rt i⟩
  · rintro _ ⟨i,rfl⟩
    change F.pool ⊤ (G.head i) ⊆ G.pool (G.head i)
    rw [G.pool_head,← rt,F.pool_key (alive_root _ _)]
    apply Set.iUnion₂_subset
    intro s hs
    have eq := congrArg Prod.fst (show prune ⊤ s = root i from hs)
    change s.1 = i at eq
    subst i
    rw [Orchard.patch, solo_plan]
    exact fun _ h => Set.mem_iUnion.mpr ⟨a s.2,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry
