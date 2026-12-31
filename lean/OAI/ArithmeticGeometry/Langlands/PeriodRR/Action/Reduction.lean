module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Action.Triangular
import OAI.ArithmeticGeometry.Langlands.PeriodRR.Principal
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Reduction of monodromy to simple cocycles

If there is a proper stable subspace containing a nonzero affine vector,
put the cocycle in block upper triangular form over the affine ring, using
that it's a PID.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix Filter
open scoped Kronecker

variable {K G : Type} [Field K] {P : Pair K}

namespace Action

variable {i : Type} [Fintype i]

/-- No proper stable subspace containing a nonzero affine vector. -/
def Simple (D : Action P G) (c : G → Matrix i i K) : Prop :=
  ∀ W : Submodule K (i → K), (∀ g x, x ∈ W → c g *ᵥ (D.σ g ∘ x) ∈ W) →
    (∃ x ∈ W, (∀ j, x j ∈ P.A) ∧ x ≠ 0) → W = ⊤

open Module

private theorem smith (R : Subring K) [IsPrincipalIdealRing R]
    (W : Submodule K (i → K)) :
    ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (_ : (m ⊕ n) ≃ i)
      (b : Basis (m ⊕ n) R (i → R)),
      (∀ a : m, R.subtype ∘ b (.inl a) ∈ W) ∧
      ∀ x : i → R, R.subtype ∘ x ∈ W → ∀ a : n, b.repr x (.inr a) = 0 := by
  classical
  let N : Submodule R (i → R) :=
    { carrier := {x | R.subtype ∘ x ∈ W}
      add_mem' := fun hx hy => W.add_mem hx hy
      zero_mem' := W.zero_mem
      smul_mem' := fun r _ hx => W.smul_mem (r : K) hx }
  have sat {r : R} {x : i → R} (hne : r ≠ 0) (h : r • x ∈ N) :
      R.subtype ∘ x ∈ W := by
    change (r : K) • (R.subtype ∘ x) ∈ W at h
    have := W.smul_mem ((r : K)⁻¹) h
    have hn : (r : K) ≠ 0 := fun he => hne (Subtype.ext he)
    rwa [inv_smul_smul₀ hn] at this
  obtain ⟨k,b⟩ := N.smithNormalForm (Pi.basisFun R i)
  let s := Set.range b.f
  let e := Equiv.Set.sumCompl s
  refine ⟨s, ↥(sᶜ), inferInstance, inferInstance, e,
    b.bM.reindex e.symm, ?_, fun x hx a => ?_⟩
  · rintro ⟨_, a, rfl⟩
    rw [Basis.reindex_apply]
    change R.subtype ∘ b.bM (b.f a) ∈ W
    refine sat (r := b.a a) ?_ (by rw [← b.snf]; exact (b.bN a).property)
    intro h
    exact b.bN.ne_zero a (Subtype.ext (by rw [b.snf, h, zero_smul]; rfl))
  · rw [Basis.repr_reindex_apply]
    exact b.repr_eq_zero_of_notMem_range ⟨x, hx⟩ a.property

variable [DecidableEq i]

private theorem adapted (R : Subring K) [IsPrincipalIdealRing R]
    (W : Submodule K (i → K)) :
    ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n)
      (_ : DecidableEq m) (_ : DecidableEq n) (_ : (m ⊕ n) ≃ i)
      (X : Matrix i (m ⊕ n) K) (Y : Matrix (m ⊕ n) i K),
      Lives R X ∧ Lives R Y ∧ X * Y = 1 ∧ Y * X = 1 ∧
      (∀ a : m, X.col (.inl a) ∈ W) ∧
      ∀ x ∈ W, (∀ j, x j ∈ R) → ∀ a : n, (Y *ᵥ x) (.inr a) = 0 := by
  classical
  obtain ⟨m,n,fm,fn,e,b,hb,hr⟩ := smith R W
  let c := Pi.basisFun R i
  refine ⟨m,n,fm,fn,inferInstance,inferInstance,e,
    (c.toMatrix b).map R.subtype, (b.toMatrix c).map R.subtype,
    fun a z => (c.toMatrix b a z).property, fun a z => (b.toMatrix c a z).property,
    ?_, ?_, fun a => ?_, fun x hx hi a => ?_⟩
  · rw [← Matrix.map_mul, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self, map_one_mat]
  · rw [← Matrix.map_mul, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self, map_one_mat]
  · convert hb a using 1
    funext j
    rw [col_apply, map_apply, Basis.toMatrix_apply, Function.comp_apply]
    simp only [c, Pi.basisFun_repr]
  · let y : i → R := fun j => ⟨_, hi j⟩
    have h := c.toMatrix_mulVec_repr b y
    rw [show ⇑(c.repr y) = y from funext (Pi.basisFun_repr _ _ _)] at h
    rw [show x = R.subtype ∘ y from rfl, ← RingHom.map_mulVec,
      h, hr y hx, map_zero]

variable {D : Action P G} {c : G → Matrix i i K}

/-- Reducible case of the induction step. -/
theorem solved_reducible (L : D.Laws) (E : Extension P)
    (ha : ∀ g, Lives P.A (c g)) (hf : D.Framed c) (hs : ¬ D.Simple c)
    (ih : ∀ (j : Type) [Fintype j] [DecidableEq j], Fintype.card j < Fintype.card i →
      ∀ d : G → Matrix j j K, (∀ g, Lives P.A (d g)) → D.Framed d → D.Solved d) :
    D.Solved c := by
  unfold Simple at hs
  push Not at hs
  obtain ⟨W,hw,⟨x,hx,xa,xn⟩,wn⟩ := hs
  have := principal E
  obtain ⟨m,n,fm,fn,dm,dn,e,X,Y,hX,hY,u,v,hL,hR⟩ := adapted P.A W
  -- Both summands nontrivial.
  have full (x : i → K) : X *ᵥ (Y *ᵥ x) = x := by rw [mulVec_mulVec, u, one_mulVec]
  have hm : 0 < Fintype.card m := by
    cases isEmpty_or_nonempty m with
    | inr _ => exact Fintype.card_pos
    | inl _ =>
      have : Y *ᵥ x = 0 := by
        funext a
        cases a with
        | inl a => exact isEmptyElim a
        | inr a => exact hR x hx xa a
      exact (xn (by rw [← full x, this, mulVec_zero])).elim
  have hn : 0 < Fintype.card n := by
    cases isEmpty_or_nonempty n with
    | inr _ => exact Fintype.card_pos
    | inl _ =>
      refine (wn (top_unique ?_)).elim
      have h : LinearMap.range X.mulVecLin ≤ W := by
        rw [range_mulVecLin, Submodule.span_le]
        rintro _ ⟨(a|a), rfl⟩
        · exact hL a
        · exact isEmptyElim a
      exact fun z _ => h ⟨_,full z⟩
  -- Put cocycle into triangular form.
  let q := D.change c X Y
  have van (g) (a : m) (z : n) : q g (.inr z) (.inl a) = 0 := by
    unfold q change
    rw [Matrix.mul_assoc]
    exact hR _ (hw g _ (hL a))
      ((ha g).mulVec (fun i => D.map_aff g (hX i (.inl a)))) z
  let r := fun g => (q g).toBlocks₁₁
  let s := fun g => (q g).toBlocks₂₂
  let b := fun g => (q g).toBlocks₁₂
  have eq : q = tri r s b := by
    ext g (a|a) (z|z)
    · rfl
    · rfl
    · exact van g z a
    · rfl
  have h : D.Iso P.A q c := change_iso hX hY u v
  rw [eq] at h
  have f := hf.transport h.symm
  have w := h.symm.affine ha
  refine (solved_tri L f w ?_ ?_).transport h
  · exact ih m (by rw [← Fintype.card_congr e, Fintype.card_sum]; omega)
      _ (fun g => (tri_lives.mp (w g)).1) f.split.1
  · exact ih n (by rw [← Fintype.card_congr e, Fintype.card_sum]; omega)
      _ (fun g => (tri_lives.mp (w g)).2.1) f.split.2.1

end Action
end OAI.ArithmeticGeometry.Langlands.PeriodRR
