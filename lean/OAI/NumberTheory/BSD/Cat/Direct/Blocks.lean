module

public import OAI.NumberTheory.BSD.Cat.Direct.Defs
public import OAI.NumberTheory.ShaFiniteness.Direct.Ortho

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Direct

open Obj

variable {C : Stage} {X : C.Obj} {ι : Type} {Y : ι → C.Obj}

section

variable [Finite ι] (d : Direct X Y)

lemma stable_cut (A : ∀ i, (Y i).Cut) (i : ι) : (d.e i).Stable (d.cut A) := by
  rw [Hom.Stable, e, Hom.comp_map, map_proj_cut]
  exact d.map_inj_le A i

lemma le_cut_proj (W : X.Cut) : W ≤ d.cut (fun i => (d.proj i).map W) :=
  d.le_cut.mpr fun _ => le_rfl

lemma eq_cut_proj_of_stable {W : X.Cut} (h : ∀ i, (d.e i).Stable W) :
    W = d.cut (fun i => (d.proj i).map W) := by
  refine le_antisymm (d.le_cut_proj W) (d.cut_le.mpr fun i => ?_)
  rw [← Hom.comp_map]
  exact h i

lemma range_e (i : ι) : (d.e i).range = (d.inj i).range := by
  rw [← Hom.map_top, e, Hom.comp_map, Hom.map_top,
    Hom.range_eq_top.mpr (d.surjective_proj i), Hom.map_top]

end

variable [C.Full] [Fintype ι] (d : Direct X Y)

/-- The blocks as a direct decomposition in the rank lattice. -/
def blocks : Blocks X.Cut ι := d.ortho.blocks d.sum_univ

lemma blocks_block (i : ι) : d.blocks.block i = (d.inj i).range := d.range_e i

lemma split_iff_stable (W : X.Cut) : d.blocks.Split W ↔ ∀ i, (d.e i).Stable W :=
  d.ortho.blocks_split d.sum_univ W

lemma split_cut (A : ∀ i, (Y i).Cut) : d.blocks.Split (d.cut A) :=
  (d.split_iff_stable _).mpr (d.stable_cut A)

lemma eq_cut_proj {W : X.Cut} (h : d.blocks.Split W) :
    W = d.cut (fun i => (d.proj i).map W) :=
  d.eq_cut_proj_of_stable ((d.split_iff_stable _).mp h)

lemma split_iff {W : X.Cut} : d.blocks.Split W ↔ ∃ A, W = d.cut A := by
  refine ⟨fun h => ⟨_, d.eq_cut_proj h⟩, ?_⟩
  rintro ⟨A, rfl⟩
  exact d.split_cut A

lemma block_inf_cut (A : ∀ i, (Y i).Cut) (i : ι) :
    d.blocks.block i ⊓ d.cut A = (d.inj i).map (A i) := by
  rw [blocks, d.ortho.blocks_inf d.sum_univ (d.stable_cut A i)]
  rw [e, Hom.comp_map, map_proj_cut]

end OAI.NumberTheory.ShaFiniteness.Stage.Direct
