module

public import OAI.NumberTheory.BSD.C05.Sep.PermCost
import OAI.NumberTheory.BSD.C05.Sep.FlagPi

set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Full] {S : Type} [Finite S]
  {X : S → C.Obj} {ι κ : Type} [Finite ι] [Finite κ]

private lemma via_split (π : S → Equiv.Perm ι) (σ : S → Equiv.Perm κ)
    {A : Type} [Finite A] (e : Bits ι ≃ A × Bits κ)
    (h : ∀ b s, e (b ∘ π s) = ((e b).1, (e b).2 ∘ σ s))
    (F : (C.pi X).Flt) :
    permCost π F = permCost σ F := by
  cases nonempty_fintype A
  let E := (copiesEquiv e (C.pi X)).trans (piProd _)
  have commutes : (bitPerm X π).trans E = E.trans (Iso.pi fun _ => bitPerm X σ) := by
    refine Iso.ext fun x => ?_
    funext a t s
    simp only [E, Iso.trans_apply, piProd_apply, copiesEquiv_apply, bitPerm_apply, Iso.pi_apply]
    rw [show e.symm (a,t) ∘ π s = e.symm (a,t ∘ σ s) by
      apply e.injective; rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]]
  have copies : E.mapF (Flt.copies (Bits ι) F) =
      Flt.pi fun _ => Flt.copies (Bits κ) F := by
    simp only [E, Flt.copies, Iso.mapF_trans, copiesEquiv_mapF_pi, piProd_mapF_pi]
  apply mul_left_cancel₀ (show (Nat.card (Bits ι) : ℝ) ≠ 0 from
    (Nat.cast_pos.mpr Nat.card_pos).ne')
  rw [← dist_sq_bitPerm, ← E.dist_mapF, ← Iso.mapF_trans,
    commutes, E.mapF_trans, copies, Iso.pi_mapF_pi, Flt.dist_sq_pi, Nat.card_congr e]
  simp only [dist_sq_bitPerm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_prod, ← Nat.card_eq_fintype_card, Nat.cast_mul, mul_assoc]

/-- If `π` extends `σ` along any embedding of positions, fixing the remainder,
bit permutation cost doesn't change. -/
public lemma permCost_inflate (π : S → Equiv.Perm ι) (σ : S → Equiv.Perm κ)
    (f : κ → ι) (hf : Function.Injective f)
    (onRange : ∀ s j, π s (f j) = f (σ s j))
    (outside : ∀ s i, i ∉ Set.range f → π s i = i)
    (F : (C.pi X).Flt) :
    permCost π F = permCost σ F := by
  classical
  let e : Bits ι ≃ Bits {i // i ∉ Set.range f} × Bits κ :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range f) (fun _ => ZMod 2)).trans
      ((Equiv.prodComm _ _).trans
        ((Equiv.refl _).prodCongr (Bits.reindex (Equiv.ofInjective f hf).symm)))
  refine via_split π σ e (fun b s => Prod.ext ?_ ?_) F
  · funext i
    change b (π s i) = b i
    rw [outside s _ i.property]
  · funext j
    change b (π s (f j)) = b (f (σ s j))
    rw [onRange]

/-- Invariance under relabeling positions. -/
public lemma permCost_reindex (π : S → Equiv.Perm ι) (σ : S → Equiv.Perm κ)
    (e : κ ≃ ι) (h : ∀ s j, π s (e j) = e (σ s j))
    (F : (C.pi X).Flt) :
    permCost π F = permCost σ F :=
  permCost_inflate π σ e e.injective h (fun _ i hi => (hi (e.surjective i)).elim) F

/-- Lifting the same permutations to fixed copies of the positions. -/
public lemma permCost_lift (π : S → Equiv.Perm ι) (F : (C.pi X).Flt)
    (J : Type) [Fintype J] :
    permCost (fun s => (Equiv.refl J).prodCongr (π s)) F ≤
      (Fintype.card J : ℝ)^2 * permCost π F := by
  classical
  let p (u : Finset J) (s : S) : Equiv.Perm (J × ι) :=
    Equiv.prodCongrRight fun j => if j ∈ u then π s else 1
  have hone (j : J) : permCost (p {j}) F = permCost π F := by
    refine permCost_inflate _ _ (Prod.mk j) (by intro _ _ h; simpa using h) ?_ ?_ F
    · simp [p]
    · rintro _ ⟨k,i⟩ h
      have h' : k ≠ j := by rintro rfl; exact h ⟨_,rfl⟩
      simp [p,h']
  have bound (u : Finset J) :
      Real.sqrt (permCost (p u) F) ≤ u.card * Real.sqrt (permCost π F) := by
    induction u using Finset.induction_on with
    | empty =>
      have : p ∅ = 1 := by
        funext s; apply Equiv.ext
        rintro ⟨j,i⟩; simp [p]
      simp [this]
    | @insert j u hj ih =>
      have : p (insert j u) = p u * p {j} := by
        funext s; apply Equiv.ext; rintro ⟨k,i⟩
        by_cases hk : k = j
        · simp [p,hk,hj]
        · simp [p,hk]
      rw [this]
      refine (sqrt_permCost_mul_le ..).trans ?_
      rw [hone, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ih le_rfl
  have : (fun s => (Equiv.refl J).prodCongr (π s)) = p Finset.univ := by
    funext s; apply Equiv.ext; rintro ⟨j,i⟩; simp [p]
  rw [this]
  refine ((Real.sqrt_le_left (by positivity)).mp (bound Finset.univ)).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (permCost_nonneg ..), Finset.card_univ]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
