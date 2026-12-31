module

public import OAI.NumberTheory.Langlands.MatIso.ArrayMat
public import OAI.NumberTheory.Langlands.MatIso.MatIsoOps

/-!
# Array block moves on subobjects

We describe how the change of basis action intertwines with basic array
operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open bipro

variable {C : Ac} [Abel C] {E : C}
  {I J K L M N : Type*} [Finite I] [Finite J] [Finite K] [Finite L]
    [Finite M] [Finite N]

namespace Sb

theorem reindex_tile (V : Sb (copies I E)) (e : J ≃ K × I) (d : J ≃ L) :
    (V.tile e).reindex d = V.tile (d.symm.trans e) := by
  apply ext_tuple
  simp

theorem tile_eq (V : Sb (copies I E)) (e : J ≃ K × I) :
    V.tile e = (V.replicate K).reindex e.symm := by
  apply ext_tuple
  simp

theorem ungroup_group (e : I ≃ J × K) (V : Sb (copies I E)) :
    (copies.packProd E e).sub (V.group e) = V := by
  rw [group, ← IsoA.trans_sub]
  simp
  exact Mor.aid_push _

theorem group_injective (e : I ≃ J × K) :
    Function.Injective (fun V : Sb (copies I E) => V.group e) :=
  (copies.packProd E e).symm.sub.injective

@[simp] theorem group_packProd (V : J → Sb (copies K E)) (e : I ≃ J × K) :
    (packProd V e).group e = prodPi V := by
  rw [group, packProd, ← IsoA.trans_sub]
  simp
  exact Mor.aid_push _

@[simp] theorem group_tile (V : Sb (copies K E)) (e : I ≃ J × K) :
    (V.tile e).group e = prodPi (fun _ => V) := group_packProd _ _

end Sb

namespace MatIso

variable [QLinear C]

@[simp] theorem symm_onCut_onCut (g : MatIso I J) (V : Sb (copies I E)) :
    g.symm.onCut (g.onCut V) = V := by
  rw [← trans_onCut, trans_symm_cancel, refl_onCut]

theorem pull_onCut (g : MatIso I J) (e : K ≃ I) (d : L ≃ J) (V : Sb (copies K E)) :
    (g.pull e d).onCut V = (g.onCut (V.reindex e)).reindex d.symm := by
  rw [pull_eq, trans_onCut, trans_onCut, ofEquiv_onCut, ofEquiv_onCut]

/-- Scalars preserve any diagonal cut. -/
theorem onCut_prodPi_const (g : MatIso I J) (V : Sb E) :
    g.onCut (Sb.prodPi fun _ => V) = Sb.prodPi (fun _ => V) := by
  apply le_antisymm
  · exact Mor.sends_iff_push.mp (scalar_sends g.mat V)
  · intro x hx
    rw [onCut, IsoA.mem_sub]
    exact scalar_sends g.symm.mat V hx

/-- Entry test on an array-of-arrays element, pulled through tuple formation. -/
theorem mem_onCut₂ {J : Type*} [Fintype J] (g : MatIso I J) {X : K → C}
    (V : Sb (copies I (bipro X))) (x : J → ∀ k, El (X k)) :
    tuple (fun j => tuple (x j)) ∈ g.onCut V ↔
      tuple (fun i => tuple (fun k => ∑ j, g.symm.mat i j • x j k)) ∈ V := by
  have e (i) :
      ∑ j, g.symm.mat i j • tuple (x j) = tuple (fun k => ∑ j, g.symm.mat i j • x j k) :=
    el_ext fun _ => by simp [Mor.map_sum]
  rw [mem_onCut]
  simp_rw [e]

theorem onCut_mix (g : MatIso I J) {X : K → C} (V : ∀ k, Sb (copies I (X k))) :
    g.onCut (Sb.mix V) = Sb.mix (fun k => g.onCut (V k)) := by
  let := Fintype.ofFinite J
  apply Sb.ext_tuple₂
  intro x
  rw [mem_onCut₂, Sb.mem_mix, Sb.mem_mix]
  simp_rw [mem_onCut]

/-- Independently move the blocks of a packing. -/
theorem blocks_onCut_pack {A B : I → Type*} [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    (g : ∀ i, MatIso (A i) (B i)) (V : ∀ i, Sb (copies (A i) E))
    (e : K ≃ (Σ i, A i)) (d : L ≃ (Σ i, B i)) :
    ((blocks g).pull e d).onCut (Sb.pack V e) =
      Sb.pack (fun i => (g i).onCut (V i)) d := by
  classical
  let := Fintype.ofFinite I
  let := fun i => Fintype.ofFinite (B i)
  apply Sb.ext_tuple
  intro x
  rw [pull_onCut, Sb.mem_reindex, mem_onCut, Sb.mem_reindex, Sb.mem_pack, Sb.mem_pack]
  simp only [symm_blocks, Equiv.apply_symm_apply, Fintype.sum_sigma]
  suffices hs : ∀ i j,
      ∑ k, ∑ y, (blocks fun b => (g b).symm).mat ⟨i,j⟩ ⟨k,y⟩ • x (d.symm ⟨k,y⟩) =
        ∑ y, (g i).symm.mat j y • x (d.symm ⟨i,y⟩) by
    simp only [hs, mem_onCut]
  intro i j
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k hk
    simp [mat_blocks_ne _ hk.symm]

theorem blocksProd_onCut_packProd (g : I → MatIso J K) (V : I → Sb (copies J E))
    (e : L ≃ I × J) (d : M ≃ I × K) :
    ((blocksProd g).pull e d).onCut (Sb.packProd V e) =
      Sb.packProd (fun i => (g i).onCut (V i)) d := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite K
  apply Sb.ext_tuple
  intro x
  rw [pull_onCut, Sb.mem_reindex, mem_onCut, Sb.mem_reindex, Sb.mem_packProd, Sb.mem_packProd]
  simp [mat_blocksProd_apply, Fintype.sum_prod_type, ite_smul, mem_onCut]

/-- Grouping columns exposes a change acting just on the outer index. -/
theorem group_kronecker_onCut (g : MatIso I J)
    (e : L ≃ I × K) (d : M ≃ J × K) (V : Sb (copies L E)) :
    (((g.kronecker (refl K)).pull e d).onCut V).group d = g.onCut (V.group e) := by
  classical
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  apply Sb.ext_tuple₂
  intro x
  change J → K → El E at x
  rw [Sb.mem_group, pull_onCut, Sb.mem_reindex, mem_onCut, Sb.mem_reindex,
    mem_onCut₂, Sb.mem_group]
  simp [Fintype.sum_prod_type, mat_refl, Matrix.one_apply, ite_smul]

theorem trans_pull (g : MatIso I J) (h : MatIso J K)
    (e : L ≃ I) (d : M ≃ J) (c : N ≃ K) :
    (g.pull e d).trans (h.pull d c) = (g.trans h).pull e c := by
  let := Fintype.ofFinite M
  let := Fintype.ofFinite J
  apply MatIso.ext
  rw [mat_trans, mat_pull, mat_pull, Matrix.submatrix_mul_equiv, mat_pull, mat_trans]

theorem kronecker_onCut_tile (g : MatIso I J) (h : MatIso K L)
    (V : Sb (copies K E)) (e : M ≃ I × K) (d : N ≃ J × L) :
    ((g.kronecker h).pull e d).onCut (V.tile e) = (h.onCut V).tile d := by
  have he : g.kronecker h =
      ((refl I).kronecker h).trans (g.kronecker (refl L)) := by
    rw [← trans_kronecker_trans, refl_trans, trans_refl]
  apply Sb.group_injective d
  dsimp only
  rw [he, ← trans_pull _ _ _ (Equiv.refl _), trans_onCut, group_kronecker_onCut]
  unfold Sb.tile
  rw [← blocksProd_const, blocksProd_onCut_packProd, Sb.group_packProd, Sb.group_packProd,
    onCut_prodPi_const]

theorem kronecker_onCut_replicate (g : MatIso I J) (h : MatIso K L) (V : Sb (copies K E)) :
    (g.kronecker h).onCut (V.replicate I) = (h.onCut V).replicate J :=
  kronecker_onCut_tile g h V (Equiv.refl _) (Equiv.refl _)

end OAI.NumberTheory.Langlands.MatIso
