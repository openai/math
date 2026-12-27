module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil.Transition

/-! Independence of splitting bases at high levels. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

namespace Ordinary

open P2.Count Classical

variable {I D : Type} [Fintype I] {s : I → Slot} (G H : Bases s)
  {K : FieldOfWork} {E : P2.Level} {u : P2.Factorial} {L : ℕ → Type}
  {p : Pole} {c : D → Condition s}

abbrev powers (s : I → Slot) (n : ℕ) (i : I) :=
  ⌊(s i).a * n.factorial / (s i).P.deg⌋₊

def matrix (n : ℕ) : Matrix (Frame s H n) (Frame s G n) Qbar :=
  .of fun a b => ∏ i, (G i).matrix (H i) _ (a i) (b i)


lemma frame_card (n) : Nat.card (Frame s G n) = Nat.card (Frame s H n) := by
  rw [Nat.card_pi, Nat.card_pi]
  exact Finset.prod_congr rfl fun _ _ => Pencil.Splitting.card_mon ..

lemma matrix_injective (n) : Function.Injective (matrix G H n).mulVec := by
  classical
  have h : matrix H G n * matrix G H n = 1 := by
    apply Matrix.ext
    intro a b
    calc
      _ = ∏ i, ((H i).matrix (G i) (powers s n i) *
          (G i).matrix (H i) (powers s n i)) (a i) (b i) := by
        simp [Matrix.mul_apply,matrix,Fintype.prod_sum,Finset.prod_mul_distrib]
      _ = _ := by simp [Pencil.Splitting.matrix_inv,Matrix.one_apply,Fintype.prod_ite_zero,
        ← funext_iff]
  refine Function.LeftInverse.injective (g := (matrix H G n).mulVec) fun x => ?_
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

def rebase : Lists G L →+ Lists H L where
  toFun a n i := (matrix G H n).mulVec (a n i)
  map_zero' := by ext n i : 2; exact Matrix.mulVec_zero _
  map_add' _ _ := by ext n i : 2; exact Matrix.mulVec_add ..

lemma rebase_rate (u F) (a : Lists G L) :
    rate u F H (rebase G H a) = rate u F G a := by
  unfold rate
  apply congrArg
  funext n
  change ENNReal.ofReal (Real.log (Set.range ((matrix G H n).mulVec ∘ a n)).ncard / _) = _
  rw [Set.range_comp,Set.ncard_image_of_injective _ (matrix_injective ..),frame_card H G]


private lemma vanish_slice (n i x r) (a : Frame s G n → Qbar)
    (ha : ∀ m, (s i).P.Vanishes (G i) x r (fun g => a (Function.update m i g)))
    (b : Frame s H n) :
    (s i).P.Vanishes (H i) x r
      (fun g => (matrix G H n).mulVec a (Function.update b i g)) := by
  let e := (Equiv.piSplitAt i fun j => (G j).Mon (powers s n j)).symm
  let Y := ∀ j : {j // j ≠ i}, (G j).Mon (powers s n j)
  let w (c : Y) := ∏ j, (G j.val).matrix (H j.val) _ (b j.val) (c j)
  let row (c : Y) (g) := a (e (g,c))
  let M := (G i).matrix (H i) (powers s n i)
  have eq (h) : (matrix G H n).mulVec a (Function.update b i h) =
      M.mulVec (∑ c, w c • row c) h := by
    rw [Matrix.mulVec,dotProduct,← e.sum_comp,Fintype.sum_prod_type,Matrix.mulVec,dotProduct]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [matrix,Matrix.of_apply,Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp [e,w,row,M,Equiv.piSplitAt_symm_apply,mul_assoc, show ∀ j : {j // j ≠ i}, j.val ≠ i from fun j => j.prop]
  simp_rw [eq]
  refine ((G i).matrix_vanish _ _ _ _).mpr ?_
  let V := Pencil.vanishing (G i) x r (powers s n i)
  refine V.sum_mem fun c _ => V.smul_mem _ ?_
  obtain ⟨g₀⟩ : Nonempty ((G i).Mon (powers s n i)) := by
    rw [← Fintype.card_pos_iff,← Nat.card_eq_fintype_card,(G i).card_mon (H i),
      Nat.card_eq_fintype_card,Fintype.card_pos_iff]
    exact ⟨b i⟩
  have : row c = fun g => a (Function.update (e (g₀,c)) i g) := by
    refine funext fun g => congrArg a (funext fun j => ?_)
    rcases eq_or_ne j i with rfl|ne
    · simp [e,Equiv.piSplitAt_symm_apply]
    · simp [e,Equiv.piSplitAt_symm_apply,ne]
  rw [this]
  exact ha _


lemma transfer_rebase {d q}
    (h : ∀ i, (G i).entries (H i) ⊆ (E.toIntermediateField : Set Qbar))
    (slow : Slow (u.scale d q) (fun n => Nat.card (Frame s G n))) :
    Transfer K (work E) (work E) u.u (rebase G H (L := L)) where
  neglig h := by rwa [rebase_rate]
  bounded _ ha := by
    have hf := Set.Finite.image (fun f : I → Qbar => ∏ i, f i)
      (Set.Finite.pi (fun i => (G i).entries_finite (H i)))
    refine ha.matrix (matrix G H) hf (fun n b a => ?_) (fun n b a => ?_) slow
    · exact prod_mem (fun i _ => h i ((G i).matrix_mem _ _ _))
    · exact ⟨fun i => (G i).matrix (H i) _ (b i) (a i),fun i _ => (G i).matrix_mem _ _ _,rfl⟩
  vanish {i x t a} _ h := by
    refine h.mono fun n hn j => ?_
    exact vanish_slice G H n i x _ (a n j) (hn j)


variable {d : ℕ} {q : ℝ}

lemma rates_incl
    (h : ∀ i, (G i).entries (H i) ⊆ (E.toIntermediateField : Set Qbar))
    (slow : Slow (u.scale d q) (fun n => Nat.card (Frame s G n)))
    (hp : Over p K) (hc : ∀ i, Ready K (c i)) :
    rates u.u (work E) G p c ⊆ rates u.u (work E) H p c := by
  rintro r ⟨L,_,a,rfl,ha⟩
  rw [← rebase_rate G H]
  exact ((transfer_rebase G H h slow).good hp hc ha).mem

lemma rates_eq
    (gh : ∀ i, (G i).entries (H i) ⊆ (E.toIntermediateField : Set Qbar))
    (hg : ∀ i, (H i).entries (G i) ⊆ (E.toIntermediateField : Set Qbar))
    (slow : Slow (u.scale d q) (fun n => Nat.card (Frame s G n)))
    (hp : Over p K) (hc : ∀ i, Ready K (c i)) :
    rates u.u (work E) G p c = rates u.u (work E) H p c := by
  refine Set.Subset.antisymm (rates_incl _ _ gh slow hp hc) ?_
  simp_rw [frame_card G H] at slow
  exact rates_incl _ _ hg slow hp hc

end Ordinary
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
