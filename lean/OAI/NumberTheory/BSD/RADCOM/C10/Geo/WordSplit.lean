module

public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Word
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Splitting active and passive slots of a word
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Geo

variable {Ω : Samples} (G : SiteGeo Ω)
variable {D C E F : Type} [Fintype D] [Fintype C] [Fintype E] [Fintype F]
  (a : D ↪ C) (b : F ↪ E)

theorem cov_word_zero (ω : C → Ω) :
    (G.word a).cov 0 ω = HMat.blockDiag (fun c => G.cov 0 (ω c)) := by
  simp [cov, HMat.blockDiag_add]

section Select

theorem B_word_select (c : E ↪ C) (p : F ↪ D)
    (hp : ∀ i, a (p i) = c (b i))
    (hc : ∀ j, a j ∈ Set.range c → j ∈ Set.range p) :
    QMat.select (c.prodMap (.refl G.I)) * (G.word a).B =
      (G.word b).B * QMat.select p := by
  classical
  apply QMat.ext
  rintro ⟨i, k⟩ j
  rw [QMat.select_mul_apply, word_B_apply, QMat.mul_apply_fintype]
  by_cases hj : j ∈ Set.range p
  · obtain ⟨l, rfl⟩ := hj
    simp [QMat.select_apply, QMat.blockDiag_apply, hp]
  · have hj' : ∀ l, p l ≠ j := fun l h => hj ⟨l, h⟩
    have hi : c i ≠ a j := fun h => hj (hc j ⟨_, h⟩)
    simp [QMat.select_apply, hi, hj']

theorem cov_add_probe (Z : HMat D) (ω : C → Ω) :
    (G.word a).cov Z ω = (G.word a).cov 0 ω + Z.push (G.word a).B := by
  rw [cov, cov, base_zero, base, add_right_comm]

theorem cov_word_zero_select (c : E ↪ C) (ω : C → Ω) :
    ((G.word a).cov 0 ω).select (c.prodMap (.refl G.I)) =
      (G.word b).cov 0 (ω ∘ c) := by
  classical
  rw [cov_word_zero, cov_word_zero]
  apply HMat.ext_apply
  simp [QMat.blockDiag_apply]

theorem cov_word_select (c : E ↪ C) (p : F ↪ D)
    (hp : ∀ i, a (p i) = c (b i))
    (hc : ∀ j, a j ∈ Set.range c → j ∈ Set.range p)
    (Z : HMat D) (ω : C → Ω) :
    ((G.word a).cov Z ω).select (c.prodMap (.refl G.I)) =
      (G.word b).cov (Z.select p) (ω ∘ c) := by
  rw [G.cov_add_probe a, HMat.add_select, G.cov_word_zero_select a b,
      G.cov_add_probe b (Z.select p), HMat.select, ← HMat.push_mul,
      G.B_word_select a b c p hp hc, HMat.push_mul]
  rfl
end Select

section Split
variable {A J : Type} [Fintype A] [Fintype J] (d : J ↪ A)
  {l : E ↪ C} {r : A ↪ C} (s : Split l r)

theorem cov_word_zero_split (ω : C → Ω) :
    (G.word a).cov 0 ω =
    (s.prodMap G.I).block ((G.word b).cov 0 (ω ∘ l)) ((G.word d).cov 0 (ω ∘ r)) := by
  rw [cov_word_zero, cov_word_zero, cov_word_zero]
  exact (s.block_blockDiag (fun c => G.cov 0 (ω c))).symm

include s
theorem B_word_split_left (p : F ≃ D)
    (hp : ∀ i, a (p i) = l (b i)) :
    (G.word a).B = (QMat.select (l.prodMap (.refl G.I))).adj *
      ((G.word b).B * QMat.select p) := by
  classical
  apply (s.prodMap G.I).row_ext
  · conv_rhs => rw [← QMat.mul_assoc]
    rw [QMat.select_mul_adj (Function.Embedding.injective _), QMat.one_mul]
    exact G.B_word_select a b l p.toEmbedding hp fun j _ => p.surjective j
  · conv_rhs => rw [← QMat.mul_assoc]
    rw [(s.prodMap G.I).symm.orthogonal, QMat.zero_mul]
    apply QMat.ext
    rintro ⟨i, k⟩ j
    obtain ⟨j, rfl⟩ := p.surjective j
    rw [QMat.select_mul_apply, word_B_apply, hp]
    simp [s.symm.disj]

theorem cov_word_split_left (p : F ≃ D)
    (hp : ∀ i, a (p i) = l (b i)) (Z : HMat D) (ω : C → Ω) :
    (G.word a).cov Z ω =
    (s.prodMap G.I).block ((G.word b).cov (Z.select p) (ω ∘ l)) ((G.word d).cov 0 (ω ∘ r)) := by
  rw [G.cov_add_probe a, G.cov_word_zero_split a b d s, G.B_word_split_left a b s p hp,
    G.cov_add_probe b (Z.select p), HMat.push_mul, HMat.push_mul, HMat.push_adj]
  unfold Split.block
  rw [HMat.add_pull, add_right_comm]
  rfl

end Split

end OAI.NumberTheory.BSD.RADCOM.C10.Geo
