module
import OAI.NumberTheory.Langlands.AbelSbBasic

public import OAI.NumberTheory.Langlands.Cube.Total
public import OAI.NumberTheory.Langlands.CubeGap
public import OAI.NumberTheory.Langlands.DG.LayerSb

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

open DG _root_.CategoryTheory Limits


open cpx
open scoped Ac

variable {C : Ac.{0}} {n : ℕ}

section
variable [Abel C] (X : Vtx n → C) (f : ∀ s t, Edge s t → Mor (X s) (X t))

/-- No gap, in a particular layer. -/
def Tight (k : ℕ) : Prop :=
  demand X f (fun _ => ⊤) (fun _ => ⊥) k ≤ supply X f (fun _ => ⊤) (fun _ => ⊥) k

lemma tight_zero : Tight X f 0 ↔ (diff X f 0).ker ≤ ⊥ := by
  simp only [Tight,demand,supply,layerCut,Sb.prodPi_bot,Sb.prodPi_top,Mor.pull_bot,top_inf_eq]

lemma tight_succ (k) : Tight X f (k+1) ↔ (diff X f (k+1)).ker ≤ (diff X f k).range := by
  simp only [Tight,demand,supply,layerCut,Sb.prodPi_bot,Sb.prodPi_top,Mor.pull_bot,top_inf_eq,
    Mor.push_top,bot_sup_eq]

end

variable [QLinear C] (X : Vtx n ⥤ C)

lemma enumerates_layer (k : ℕ) :
    Enumerates (tot X) (n-k) (fun i : Layer n k => i.val) where
  inj := Subtype.val_injective
  shift i := by
    rw [shift_tot]
    have := level_add_codim i.val
    rw [i.property] at this
    omega
  all i h := by
    have := level_add_codim (n := n) i
    rw [shift_tot] at h
    exact ⟨⟨i,by omega⟩,rfl⟩


abbrev cellEdge (s t) (e : Edge s t) : Mor (X.obj s) (X.obj t) := X.map (hom e.le)

variable [Abel C]

lemma eff_tot_iff (k : ℕ) :
    Eff (tot X) (n-k) ↔ Tight X.obj (cellEdge X) k := by
  have hu : Enumerates (tot X) (n-k-1) (fun i : Layer n (k+1) => i.val) := by
    convert enumerates_layer X (k+1) using 1
    omega
  cases k with
  | succ k =>
    have hs : Enumerates (tot X) (n-((k+1 : ℕ) : ℤ)+1) (fun i : Layer n k => i.val) := by
      convert enumerates_layer X k using 1
      omega
    rw [eff_iff_block_le hs (enumerates_layer X (k+1)) hu,tight_succ]
    rfl
  | zero =>
    have hs : Enumerates (tot X) (n-((0 : ℕ) : ℤ)+1) (fun i : Empty => i.elim) := by
      refine ⟨fun {i} => i.elim,fun i => i.elim,fun i h => ?_⟩
      rw [shift_tot] at h
      have := level_add_codim (n := n) i
      omega
    rw [eff_iff_block_le hs (enumerates_layer X 0) hu,tight_zero]
    have z : block (tot X) (fun i : Empty => i.elim) (fun j : Layer n 0 => j.val) = 0 :=
      bipro.ext_out fun i => i.elim
    rw [z,Mor.range_zero]
    rfl

lemma acyclic_tot_iff :
    Acyclic (tot X) ↔ ∀ k, Tight X.obj (cellEdge X) k := by
  constructor
  · exact fun h k => (eff_tot_iff X k).mp (h _)
  · intro h i
    by_cases hi : i ≤ n
    · have e : i = n-(((n-i).toNat : ℕ) : ℤ) := by omega
      exact e.symm ▸ (eff_tot_iff X _).mpr (h (n-i).toNat)
    · refine eff_of_gap fun s => ?_
      rw [shift_tot]
      have := level_add_codim (n := n) s
      omega

end OAI.NumberTheory.Langlands.Cube
