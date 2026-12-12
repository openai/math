module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.DyadicSpan

/-! # Moving ground by bounded operations -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open OAI.NumberTheory.Transcendence.PeriodRelations.Orbit Function

local notation "O" => ℤ_[2]

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] {T : Type*} {v : T → I → O} {C : ℕ}

/-- Push by a family of linear ops, controlled on small integral vectors. -/
lemma DyadicSpan.work (h : DyadicSpan v C) {K : Type} [Fintype K]
    (f : K → (I → O) →ₗ[O] (J → O))
    {B} (b : ∀ k, ∀ x : I → ℤ, RowBox x C →
      ∃ y : J → ℤ, RowBox y B ∧ Int.cast ∘ y = f k (Int.cast ∘ x)) :
    DyadicSpan (fun kt : K × T => f kt.1 (v kt.2)) (C * spanCap (Fintype.card J) B) := by
  obtain ⟨S,d,g,p,r⟩ := h
  choose y bound eq using fun ki : K × S.s => b ki.1 _ (r.incl.col ki.2)
  let A : Matrix J (K × S.s) ℤ := Matrix.of fun j ki => y ki j
  obtain ⟨R,n,_,full,nle,rle⟩ :=
    (show Box A B from fun j ki => bound ki j).fullSpan_small le_rfl
  refine ⟨R,d*n,⟨Nat.mul_pos g.pos full.d_pos,?_,?_⟩,Nat.mul_le_mul p nle,
    rle.mono (Nat.le_mul_of_pos_left _ (g.pos.trans_le p))⟩
  · rintro ⟨k,t⟩
    have incl : S.over O ≤ (R.over O).comap (f k) := by
      rw [S.over_eq_span, Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact show f k _ ∈ R.over O from (eq (k,i)) ▸
        (R.map_mem_over (Int.castRingHom O) (full.col_mem (k,i)))
    exact incl (g.mem t)
  · intro x hx
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul O n]
    refine full.smul_mem _ _ ?_ hx
    intro ki
    change _ • (Int.cast ∘ y ki) ∈ _
    rw [eq, ← map_smul]
    have a := Submodule.mem_map_of_mem (f := f ki.1) (g.thick _ (S.col_mem_over ki.2))
    rw [Submodule.map_span, ← Set.range_comp] at a
    refine Submodule.span_mono ?_ a
    rintro _ ⟨t, rfl⟩
    exact ⟨(ki.1,t), rfl⟩

lemma DyadicSpan.once (h : DyadicSpan v C)
    (f : (I → O) →ₗ[O] (J → O))
    {B} (b : ∀ x : I → ℤ, RowBox x C →
      ∃ y : J → ℤ, RowBox y B ∧ Int.cast ∘ y = f (Int.cast ∘ x)) :
    DyadicSpan (fun t => f (v t)) (C * spanCap (Fintype.card J) B) := by
  refine sod_via (h.work (fun _ : Unit => f) (fun _ => b)) ?_
  ext; simp

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
