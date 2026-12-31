module

public import OAI.NumberTheory.Langlands.FlagShape.Shape

/-!
# Flag indices
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FlagShape

variable {m : ℕ}

/-- Index for a coordinate flag. Coordinate j lies in term v iff v ≤ level j. -/
@[ext]
structure Level (w : Fin m → ℕ) (J : Type) [Fintype J] where
  level : J → Fin m
  card : ∀ i, Fintype.card {j // level j = i} = w i

namespace Level

variable {w : Fin m → ℕ} {J K : Type} [Fintype J] [Fintype K]

instance : Finite (Level w J) := Finite.of_injective level fun _ _ => Level.ext

noncomputable instance : Fintype (Level w J) := Fintype.ofFinite _

variable (l : Level w J)

def reindex (e : K ≃ J) : Level w K where
  level := l.level ∘ e
  card i := (Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))).trans (l.card i)

lemma card_lt (v : Fin (m+1)) :
    Fintype.card {j // (l.level j).val < v.val} = Fin.partialSum w v := by
  induction v using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.partialSum_succ, ← ih, ← l.card]
    simp only [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib,
      Fin.val_succ, Fin.val_castSucc]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    split_ifs <;> omega

include l in
lemma total : Fintype.card J = ∑ i, w i := by
  simpa [sum_last, Fintype.card_subtype] using l.card_lt (Fin.last m)

lemma card_ge (v : Fin (m+1)) :
    Fintype.card {j // v.val ≤ (l.level j).val} = rem w v := by
  rw [rem, ← l.total, ← l.card_lt, ← Fintype.card_subtype_compl]
  simp

def standard (w : Fin m → ℕ) : Level w (Σ i, Fin (w i)) where
  level := Sigma.fst
  card i := by
    let e : {x : (Σ j, Fin (w j)) // x.1 = i} ≃ Fin (w i) :=
      { toFun := fun x => Fin.cast (congrArg w x.2) x.1.2
        invFun := fun j => ⟨⟨i,j⟩, rfl⟩
        left_inv := by rintro ⟨⟨_, _⟩, (rfl : _ = _)⟩; rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)

noncomputable def ofCardEq (w : Fin m → ℕ) (h : Fintype.card J = ∑ i, w i) :
    Level w J :=
  (standard w).reindex (Fintype.equivOfCardEq (by simpa [Fintype.card_sigma] using h))

lemma card_pairs :
    Fintype.card {ij : J × J // l.level ij.1 < l.level ij.2} = dim w := by
  calc
    _ = ∑ i, rem w (l.level i).succ := by
      rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [← l.card_ge, Fintype.card_subtype, Finset.card_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1
    _ = _ := by
      rw [← Finset.sum_fiberwise _ l.level]
      rw [dim]
      apply Finset.sum_congr rfl
      intro i _
      rw [← l.card i, Fintype.card_subtype, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

end Level
end OAI.NumberTheory.Langlands.FlagShape
