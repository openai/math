module

public import OAI.NumberTheory.Langlands.ScoreDirectSum
public import OAI.NumberTheory.Langlands.ArrayActions
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Packing scores on arrays

`Score.pack`, `packProd`, `mix` are variants of `Score.direct` reindexed on
a convenient array. **Unfold one level** and use
`RankHom.mapScore` / `Score.direct` for the rest of the API (law,
distance, addition, range, moments etc.).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {I J K L M : Type*} [Finite J] [Finite K] [Finite L] [Finite M]
  {A B : I → Type*} [∀ i, Finite (A i)] [∀ i, Finite (B i)]
  {X : I → C}

namespace Score

section
variable [Finite I]

section
variable (F : ∀ i, Score (Sb (copies (A i) E))) (e : K ≃ (Σ i, A i))

/-- Pack differing index arrays with the same object. -/
def pack : Score (Sb (copies K E)) :=
  (copies.pack E e).rankHom.mapScore (direct F)

@[simp] theorem ge_pack (t : ℝ) :
    (pack F e).ge t = Sb.pack (fun i => (F i).ge t) e := rfl

@[simp] theorem gt_pack (t : ℝ) :
    (pack F e).gt t = Sb.pack (fun i => (F i).gt t) e := by
  rw [pack, RankHom.gt_mapScore, gt_direct]
  rfl

end

section
variable (F : I → Score (Sb (copies J E))) (e : K ≃ I × J)

/-- Pack arrays of the same shape (common index and object). -/
def packProd : Score (Sb (copies K E)) :=
  (copies.packProd E e).rankHom.mapScore (direct F)

@[simp] theorem ge_packProd (t : ℝ) :
    (packProd F e).ge t = Sb.packProd (fun i => (F i).ge t) e := rfl

@[simp] theorem gt_packProd (t : ℝ) :
    (packProd F e).gt t = Sb.packProd (fun i => (F i).gt t) e := by
  rw [packProd, RankHom.gt_mapScore, gt_direct]
  rfl

@[simp] theorem group_packProd : (packProd F e).group e = direct F :=
  Score.ext (funext fun _ => Sb.group_packProd ..)

theorem packProd_const (F : Score (Sb (copies J E))) (e : K ≃ I × J) :
    packProd (fun _ => F) e = F.tile e := Score.ext rfl

end

section
variable (F : ∀ i, Score (Sb (copies J (X i))))

/-- Mix arrays of differing objects with the same index type. -/
def mix : Score (Sb (copies J (bipro X))) :=
  (copies.mix J X).rankHom.mapScore (direct F)

@[simp] theorem ge_mix (t : ℝ) : (mix F).ge t = Sb.mix (fun i => (F i).ge t) := rfl

@[simp] theorem gt_mix (t : ℝ) : (mix F).gt t = Sb.mix (fun i => (F i).gt t) := by
  rw [mix, RankHom.gt_mapScore, gt_direct]
  rfl

theorem tile_mix (e : K ≃ L × J) :
    (mix F).tile e = mix (fun i => (F i).tile e) := by
  apply ext_tuple₂
  intro t x
  simp only [ge_tile, ge_mix, Sb.mem_mix, Sb.mem_tile]
  exact forall_comm

end
end

section
variable [Fintype I]

theorem nd2_direct_sq' {F G : I → Score (Sb E)}
    (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) :
    (direct F).nd2 (direct G) ^ 2 = (∑ i, (F i).nd2 (G i) ^ 2) / Nat.card I := by
  simp only [nd2_sq_eq, d2_direct_sq hF hG, Sb.rk_top, ← Finset.sum_div]
  rw [copies.len_eq, div_mul_eq_div_div_swap]

theorem nd2_packProd_sq {F G : I → Score (Sb (copies J E))}
    (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) (e : K ≃ I × J) :
    (packProd F e).nd2 (packProd G e) ^ 2 = (∑ i, (F i).nd2 (G i) ^ 2) / Nat.card I := by
  rw [← nd2_group _ _ e, group_packProd, group_packProd]
  exact nd2_direct_sq' hF hG

variable [Nonempty J] {F G : ∀ i, Score (Sb (copies J (X i)))}

theorem nd2_mix_sq (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) :
    (mix F).nd2 (mix G) ^ 2 =
      ∑ i, len C (X i) / len C (bipro X) * (F i).nd2 (G i) ^ 2 := by
  simp only [mix]
  rw [RankHom.nd2_mapScore _ (by simp), nd2_direct_sq hF hG]
  have h : len C (bipro fun i => copies J (X i)) = Nat.card J * len C (bipro X) := by
    simp only [Length.apply_bipro, copies.len_eq, Finset.mul_sum]
  have hj : (Nat.card J : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := J)).ne'
  simp only [h, copies.len_eq, mul_div_mul_left _ _ hj]

theorem switch_mix_sq (hF : ∀ i, (F i).L2) :
    (mix F).switch ^ 2 = ∑ i, len C (X i) / len C (bipro X) * (F i).switch ^ 2 := by
  simp only [switch, replicate]
  rw [tile_mix, tile_mix]
  exact nd2_mix_sq (fun i => (hF i).mapScore _) (fun i => (hF i).mapScore _)

end

end Score

namespace MatIso

open Score

variable [QLinear C] [Finite I]

theorem blocks_act_pack (g : ∀ i, MatIso (A i) (B i))
    (F : ∀ i, Score (Sb (copies (A i) E)))
    (e : K ≃ (Σ i, A i)) (d : L ≃ (Σ i, B i)) :
    ((blocks g).pull e d).act (pack F e) =
      pack (fun i => (g i).act (F i)) d :=
  Score.ext (funext fun _ => blocks_onCut_pack ..)

theorem blocksProd_act_packProd (g : I → MatIso J K)
    (F : I → Score (Sb (copies J E))) (e : L ≃ I × J) (d : M ≃ I × K) :
    ((blocksProd g).pull e d).act (packProd F e) =
      packProd (fun i => (g i).act (F i)) d :=
  Score.ext (funext fun _ => blocksProd_onCut_packProd ..)

theorem act_mix (g : MatIso J K) (F : ∀ i, Score (Sb (copies J (X i)))) :
    g.act (mix F) = mix (fun i => g.act (F i)) :=
  Score.ext (funext fun _ => onCut_mix ..)

end OAI.NumberTheory.Langlands.MatIso
