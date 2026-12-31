module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Saturation
public import OAI.Probability.Langlands.CovarianceReindexing

/-!
# Reading permutations and padding

Computations needed to see that saturation transports.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands

open Filter _root_.Matrix EN Cov


variable {R m n k v : Type} [CommRing R] [Fintype m] [Fintype k]

lemma on_pad_iff (A : Matrix n m R) :
    On (fromCols A (0 : Matrix n k R)) ↔ On A := by
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := h y
    rw [fromCols_mulVec,zero_mulVec,add_zero]
    exact ⟨_,rfl⟩
  · intro h y
    obtain ⟨x,rfl⟩ := h y
    exact ⟨Sum.elim x 0,by rw [fromCols_mulVec,zero_mulVec,add_zero]; rfl⟩

omit [Fintype k] in
lemma into_pad_iff (B : Matrix n m R) :
    Into (fromRows B (0 : Matrix k m R)) ↔ Into B := by
  constructor
  · intro h x y e
    exact h (by rw [fromRows_mulVec,fromRows_mulVec,e,zero_mulVec,zero_mulVec])
  · intro h x y e
    rw [fromRows_mulVec,fromRows_mulVec] at e
    exact h (funext fun i => congrFun e (.inl i))


lemma On.perm {A : Matrix n m R} (h : On A) (f : n ≃ v) (g : m ≃ k) :
    On (reindex f g A) := by
  intro y
  obtain ⟨x,hx⟩ := h (y ∘ f)
  exact ⟨x ∘ g.symm, by simp [reindex_apply, submatrix_mulVec_equiv, Function.comp_assoc,hx]⟩

lemma Into.perm {A : Matrix n m R} (h : Into A) (f : n ≃ v) (g : m ≃ k) :
    Into (reindex f g A) := by
  intro x y e
  rw [reindex_apply,submatrix_mulVec_equiv,submatrix_mulVec_equiv] at e
  exact g.surjective.injective_comp_right (h (f.symm.surjective.injective_comp_right e))

lemma heat_perm [Finite R] (A : Matrix n m R) (f : n ≃ v) (g : m ≃ k) (a : ℝ)
    (x y : k → R) :
    heat (A := reg k R) Port.std (reindex f g A) a x y =
    heat (A := reg m R) Port.std A a (x ∘ g) (y ∘ g) := by
  classical
  simp only [heat,Tone.single,reindex_apply]
  refine if_congr ?_ rfl rfl
  rw [submatrix_mulVec_equiv, submatrix_mulVec_equiv]
  exact f.symm.surjective.injective_comp_right.eq_iff

lemma cool_perm [Finite R] [Finite n] [Finite v]
    (A : Matrix n m R) (f : n ≃ v) (g : m ≃ k) (a : ℝ) (x y : v → R) :
    cool (A := reg v R) Port.std (reindex f g A) a x y =
    cool (A := reg n R) Port.std A a (x ∘ f) (y ∘ f) := by
  simp only [cool,Port.std,reindex_apply]
  classical
  refine if_congr (and_congr (not_congr f.surjective.injective_comp_right.eq_iff.symm) ?_) rfl rfl
  simp only [submatrix_mulVec_equiv, Equiv.symm_symm]
  constructor
  · rintro ⟨z,rfl⟩; exact ⟨z ∘ g, by ext; simp⟩
  · rintro ⟨z,hz⟩
    refine ⟨z ∘ g.symm, ?_⟩
    ext i
    simpa [Function.comp_assoc] using congrFun hz (f.symm i)

variable [Fintype n]

lemma proj_perm [Fintype v] (M : Matrix n m ℂ) (f : n ≃ v) (g : m ≃ k) :
    proj (reindex f g M) = (proj M).reindex g := by
  symm
  apply RowProj.eq_proj
  constructor
  · rw [Herm.val_reindex,reindex_apply,reindex_apply,submatrix_mul_equiv,(rowProj_proj M).1]
  · obtain ⟨L,hL⟩ := (rowProj_proj M).2
    exact ⟨reindex g f L, by simp [reindex_apply,submatrix_mul_equiv,hL]⟩

lemma proj_pad (M : Matrix n m ℂ) :
    proj (fromCols M (0 : Matrix n k ℂ)) = (proj M).prod 0 := by
  symm
  apply RowProj.eq_proj
  constructor
  · simp [fromCols_mul_fromBlocks,(rowProj_proj M).1]
  · obtain ⟨L,hL⟩ := (rowProj_proj M).2
    exact ⟨fromRows L 0,by rw [fromRows_mul_fromCols]; simp [hL]⟩

variable [Finite R]

set_option backward.isDefEq.respectTransparency.types false in
lemma blend_comm {L X Y : Lab finiteKit} (e : L ≃ X × Y) {t : Tone X} {u : Tone Y}
    (ht : ∀ x, t x x = 0) (hu : ∀ y, u y y = 0) :
    blend e t u = blend (e.trans (.prodComm ..)) u t := by
  funext x y
  simp only [blend, Tone.pull, Tone.product, Equiv.trans_apply, Equiv.prodComm_apply,
    Prod.fst_swap,Prod.snd_swap]
  split_ifs with h h' <;> try rfl
  · simp [h,h',ht,hu]
  · exact max_comm _ _

lemma heat_pad (A : Matrix n m R) {a : ℝ} (ha : 0 ≤ a) :
    heat (A := reg (m ⊕ k) R) Port.std (fromCols A (0 : Matrix n k R)) a =
    blend (Equiv.sumArrowEquivProdArrow ..)
      (heat (A := reg m R) Port.std A a) (Tone.full (reg k R) 0) := by
  rw [Tone.full_zero,blend_comm _ (by simp [heat,Tone.single]) (fun _ => rfl)]
  apply heat_blend _ _ _ ha
  intro x
  rw [fromCols_mulVec, zero_mulVec, add_zero]
  rfl

lemma cool_pad (A : Matrix m n R) {a : ℝ} (ha : 0 ≤ a) :
    cool (A := reg (m ⊕ k) R) Port.std (fromRows A (0 : Matrix k n R)) a =
    blend (Equiv.sumArrowEquivProdArrow ..)
      (cool (A := reg m R) Port.std A a) (Tone.full (reg k R) 0) := by
  rw [Tone.full_zero,blend_comm _ (by simp [cool]) (fun _ => rfl)]
  apply cool_blend _ _ _ ha
  intro x z
  rw [fromRows_mulVec, zero_mulVec]
  refine Prod.ext (funext fun _ => add_zero _) rfl

end OAI.NumberTheory.Langlands.BlochKato.Cal
