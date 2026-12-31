module

public import OAI.NumberTheory.Langlands.ArchMatch
public import OAI.NumberTheory.Langlands.Param.Labelling.Decode
import OAI.NumberTheory.Langlands.Param.IndMore

/-!
# Classification of archimedean parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Param ArchBlock LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

namespace ArchBlock

theorem simple_param {b : ArchBlock} (hd : b.degree = absDegree K) : (b.param K).Simple := by
  cases b with
  | complex m s => exact simple_of_dim_one (dim_param hd)
  | real e s => exact simple_of_dim_one (dim_param hd)
  | plane k s =>
    classical
    have hr : absDegree K = 1 := hd.symm
    have hne : weightParam (-(k.val : ℤ), s) ≠ weightParam (k.val, s) := by
      rw [Ne, weightParam_injective.eq_iff, Prod.mk.injEq]
      have hp : (0 : ℤ) < k.val := by exact_mod_cast k.prop
      exact fun he => (lt_trans (neg_neg_of_pos hp) hp).ne he.1
    rw [simple_iff_homDim]
    nth_rw 2 [← ind_plane hr]
    rw [homDim_ind _ _ (goodInd_ofComplex K), comp_param_plane hr, homDim_add_left,
      (simple_weightParam _).homDim (simple_weightParam _),
      (simple_weightParam _).homDim (simple_weightParam _)]
    simp [hne]

/-- The degree, weights and character at j determine a block. -/
theorem ext_data {a b : ArchBlock} (hd : a.degree = b.degree) (hw : a.weights = b.weights)
    (hj : a.jChar 1 = b.jChar 1) : a = b := by
  have hn : a.dim = b.dim := by rw [← card_weights, hw, card_weights]
  cases a <;> cases b <;> simp [degree, dim] at hd hn
  case complex.complex => simpa [weights] using hw
  case real.real e s e' s' =>
    have hs : s = s' := by simpa [weights] using hw
    subst s'
    fin_cases e <;> fin_cases e' <;> try rfl
    all_goals norm_num [jChar, complexChar, weights] at hj
  case plane.plane k s k' s' =>
    have hk : ((k.val : ℤ), s) ∈ (plane k' s').weights := by rw [← hw]; simp [weights]
    simpa [weights] using hk

theorem param_inj {a b : ArchBlock} (ha : a.degree = absDegree K)
    (hb : b.degree = absDegree K) (he : a.param K = b.param K) : a = b := by
  apply ext_data (ha.trans hb.symm)
  · exact weightParam_sum_injective (show (a.weights.map weightParam).sum = _ by
      rw [← comp_param ha, he, comp_param hb])
  · rw [← char_param_j ha, he, char_param_j hb]

end ArchBlock

namespace Param

variable (P Q : Param (LocalWeil K))

theorem Simple.exists_archBlock {P : Param (LocalWeil K)} (h : P.Simple) :
    ∃ b : ArchBlock, b.degree = absDegree K ∧ b.param K = P := by
  have hn : P.comp (ofComplex K) ≠ 0 := by
    rw [Ne, ← dim_eq_zero_iff, dim_comp, dim_eq_zero_iff]
    exact h.ne_zero
  obtain ⟨A, hle, ha⟩ := exists_simple_le hn
  obtain ⟨⟨m, s⟩, rfl⟩ := exists_weightParam ha
  have hi := (ha.ind_iff (goodInd_ofComplex K) h).mpr hle
  suffices ∃ b : ArchBlock, b.degree = absDegree K ∧ P ≤ b.param K by
    obtain ⟨b, hd, hb⟩ := this
    exact ⟨b, hd, ((h.le_simple (simple_param hd)).mp hb).symm⟩
  rcases absDegree_arch K with hr | hc
  · by_cases hm : m = 0
    · subst m
      rw [ind_real hr, h.le_add_iff] at hi
      rcases hi with hi | hi
      · exact ⟨real 0 s, hr.symm, hi⟩
      · exact ⟨real 1 s, hr.symm, hi⟩
    · rw [ind_plane_of_ne_zero hr _ hm] at hi
      exact ⟨plane ⟨_, Int.natAbs_pos.mpr hm⟩ s, hr.symm, hi⟩
  · rw [ind_complex hc] at hi
    exact ⟨complex m s, hc.symm, hi⟩

theorem arch_labelling : Labelling (ArchBlock.param K) (fun b => b.degree = absDegree K) where
  simple h := simple_param h
  inj ha hb := param_inj ha hb
  surj h := h.exists_archBlock

@[simp] theorem archBlocks_zero : (0 : Param (LocalWeil K)).archBlocks = 0 := arch_labelling.decode_zero

@[simp] theorem archBlocks_add : (P + Q).archBlocks = P.archBlocks + Q.archBlocks :=
  arch_labelling.decode_add P Q

/-- The additive map for `archBlocks`. -/
def archBlocksHom : Param (LocalWeil K) →+ Multiset ArchBlock where
  toFun x := x.archBlocks
  map_zero' := archBlocks_zero ..
  map_add' _ _ := archBlocks_add ..

@[simp] theorem archBlocksHom_apply (x : Param (LocalWeil K)) : archBlocksHom x = x.archBlocks := rfl

@[simp] theorem archBlocks_sum {ι : Type*} (s : Finset ι) (p : ι → Param (LocalWeil K)) :
    (∑ i ∈ s, p i).archBlocks = ∑ i ∈ s, (p i).archBlocks :=
  map_sum archBlocksHom p s

@[simp] theorem archBlocks_multiset_sum (s : Multiset (Param (LocalWeil K))) :
    s.sum.archBlocks = (s.map (·.archBlocks)).sum :=
  map_multiset_sum archBlocksHom s

@[simp] theorem archBlocks_nsmul (n : ℕ) (x : Param (LocalWeil K)) :
    (n • x).archBlocks = n • x.archBlocks :=
  map_nsmul archBlocksHom n x

theorem archBlocks_le_iff : P.archBlocks ≤ Q.archBlocks ↔ P ≤ Q :=
  arch_labelling.decode_le_iff P Q

theorem archBlocks_injective : Function.Injective (fun P : Param (LocalWeil K) => P.archBlocks) :=
  arch_labelling.decode_injective

theorem map_archBlocks :
    P.archBlocks.map (fun b => b.param K) = P.factors :=
  arch_labelling.map_decode P

@[simp] theorem sum_archBlocks :
    (P.archBlocks.map (fun b => b.param K)).sum = P :=
  arch_labelling.sum_decode P

theorem archBlocks_eq {m : Multiset ArchBlock} (hv : ∀ b ∈ m, b.degree = absDegree K)
    (h : (m.map (fun b => b.param K)).sum = P) : P.archBlocks = m :=
  arch_labelling.decode_eq P hv h

theorem mem_archBlocks {b : ArchBlock} :
    b ∈ P.archBlocks ↔ b.degree = absDegree K ∧ b.param K ≤ P :=
  arch_labelling.mem_decode P

theorem count_archBlocks [DecidableEq ArchBlock] (b : ArchBlock) (hb : b.degree = absDegree K) :
    P.archBlocks.count b = (b.param K).mult P :=
  arch_labelling.count_decode P hb

theorem archBlocks_param {b : ArchBlock} (hd : b.degree = absDegree K) :
    (b.param K).archBlocks = {b} := arch_labelling.decode_block hd

theorem degree_of_mem_archBlocks {P : Param (LocalWeil K)} {b : ArchBlock}
    (h : b ∈ P.archBlocks) : b.degree = absDegree K :=
  ((mem_archBlocks _).mp h).1

@[elab_as_elim]
theorem arch_induction {motive : Param (LocalWeil K) → Prop} (P : Param (LocalWeil K))
    (zero : motive 0)
    (block : ∀ b : ArchBlock, b.degree = absDegree K → motive (b.param K))
    (add : ∀ A B : Param (LocalWeil K), motive A → motive B → motive (A + B)) : motive P :=
  arch_labelling.induction P zero block add

theorem sum_dim_archBlocks : (P.archBlocks.map ArchBlock.dim).sum = P.dim := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block b hd => simp [archBlocks_param hd, dim_param hd]

theorem char_ofComplex (z) :
    P.char (ofComplex K z) = (P.archBlocks.map (·.complexChar z)).sum := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block b hd => simp [archBlocks_param hd, char_param_ofComplex hd]

theorem char_arch_neg (z) :
    P.char (ofComplex K z * j K) = (P.archBlocks.map (·.jChar z)).sum := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block b hd => simp [archBlocks_param hd, char_param_neg hd]

end Param
end OAI.NumberTheory.Langlands
