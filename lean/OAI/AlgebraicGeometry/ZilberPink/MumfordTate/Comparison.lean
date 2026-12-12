module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TranslateBasis
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Volume

/-! # Arithmetic reward certificate -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open OAI.NumberTheory.Transcendence.PeriodRelations.Orbit Function

local notation "O" => ℤ_[2]

lemma cap_mul (n A B : ℕ) :
    spanCap n (A * B) ≤ spanCap n A * (B+1)^(n+1) := by
  let z := (B+1)^(n+1)
  have f : A*B+1 ≤ (A+1)*(B+1) := by nlinarith
  have g : B+1 ≤ z := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.succ_pos B) (Nat.succ_pos n))
  unfold spanCap
  rw [add_mul _ _ ((B+1)^(n+1)), add_mul _ _ ((B+1)^(n+1)), mul_assoc, mul_assoc (Nat.factorial n), one_mul]
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _
      (f.trans (Nat.mul_le_mul_left _ g))) (Nat.mul_le_mul_left _ ?_))
    (Nat.one_le_pow _ _ (by omega))
  calc
    ((n+1)*(A*B+1))^n ≤ ((n+1)*((A+1)*(B+1)))^n := by gcongr
    _ ≤ _ := by rw [← mul_assoc, mul_pow]; gcongr; omega

def purse (n C : ℕ) := C * spanCap n (2*C) + TranslateBasis.quote n C 1 + 1

lemma quote_le (n C B : ℕ) :
    TranslateBasis.quote n C B ≤ purse n C * (B+1)^(n+1) := by
  unfold purse TranslateBasis.quote
  rw [mul_one, ← mul_assoc n]
  apply (Nat.mul_le_mul_left _ (cap_mul ..)).trans
  rw [← mul_assoc]
  gcongr; omega

lemma quotes (n C d m : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (p : d ≤ TranslateBasis.quote n C ⌊r⌋₊) (le : m ≤ n) :
    (d : ℝ)^m ≤ allowance n (purse n C + r) := by
  let t : ℝ := 2 + n + (purse n C + r)
  have a : 1 ≤ t := by unfold t; linarith
  have b : (purse n C : ℝ) ≤ t := by unfold t; linarith
  have c : (⌊r⌋₊ : ℝ) + 1 ≤ t := by unfold t; linarith [Nat.floor_le hr]
  calc
    _ ≤ (t * t^(n+1))^m := by
      refine pow_le_pow_left₀ (by positivity)
        ((Nat.cast_le.mpr (p.trans (quote_le ..))).trans ?_) _
      push_cast
      gcongr
    _ = t^((n+2)*m) := by rw [pow_mul, ← pow_succ']
    _ ≤ t^((n+2)^4) := pow_le_pow_right₀ a
      ((Nat.mul_le_mul_left _ (show m ≤ n+2 by omega)).trans (by
        rw [← pow_two]
        exact Nat.pow_le_pow_right (by omega) (by decide)))

lemma rowbox_iff {I : Type} [Fintype I] {x : I → ℤ} {B} :
    RowBox x B ↔ ‖x‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  refine forall_congr' fun i => ?_
  simpa [Int.norm_eq_abs] using
    (Nat.cast_le (α:=ℝ) (m:=(x i).natAbs) (n:=B)).symm

lemma rowbox_floor {I : Type} [Fintype I] (x : I → ℤ) :
    RowBox x ⌊‖x‖⌋₊ := by
  intro i
  apply Nat.le_floor
  simpa [Int.norm_eq_abs] using norm_le_pi_norm x i

variable {n : Type} [DecidableEq n] [Fintype n] {e : TensorExpr}
variable {G : Subgroup (GL n ℂ)}
variable {T : Type*} [Monoid T] {ρ : T →* GL (e.idx n) O}

/-- Certificate: fixed-vector matching in this expression, and
membership of G-orbit in every integral model of a dyadic orbit. -/
structure InvariantComparison (G : Subgroup (GL n ℂ)) (e : TensorExpr)
    (ρ : T →* GL (e.idx n) O) : Prop where
  fixed (v) : FixesTensor G e v ↔ ∀ t, (ρ t).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v
  orbit (v : e.idx n → ℤ) (S d) :
    OrbitSpan (fun t => (ρ t).val *ᵥ (Int.cast ∘ v)) S d →
      ∀ g ∈ G, (e.eval g).val *ᵥ (Int.cast ∘ v) ∈ S.over ℂ

lemma InvariantComparison.short (h : InvariantComparison G e ρ) {C} (p : TranslateBasis ρ C) :
    Short G e (purse (Fintype.card (e.idx n)) C) := by
  obtain ⟨S,r,s⟩ := p.fixed
  have eq v : v ∈ S.over ℤ ↔ FixesTensor G e v := by
    rw [h.fixed, ← s, ← S.map_mem_over_iff (Int.castRingHom O) Int.cast_injective]
    rfl
  intro v k
  have a := S.map_mem_over (Int.castRingHom ℚ) ((eq _).mpr k)
  rw [S.over_eq_span] at a
  refine Submodule.span_mono ?_ a
  rintro _ ⟨i,rfl⟩
  exact ⟨_,(eq _).mp (S.col_mem_int i),
    (rowbox_iff.mp (r.incl.col i)).trans (Nat.cast_le.mpr (by unfold purse; omega)),rfl⟩

theorem InvariantComparison.reward (h : InvariantComparison G e ρ) {C} (p : TranslateBasis ρ C) :
    OrbitEstimate G e ρ (purse (Fintype.card (e.idx n)) C) where
  base := Nat.one_le_cast.mpr (Nat.succ_pos _)
  keeps := h.fixed
  short := h.short p
  rays v := by
    obtain ⟨S,d,g,r,-⟩ := p.orbit (rowbox_floor v)
    obtain ⟨B,b,w,sp⟩ := g.rays
    refine ⟨_,_,b, ?_, w, sp.trans (mul_le_mul_of_nonneg_right
      (quotes _ _ _ _ _ (norm_nonneg _) r S.s.card_le_univ) (norm_nonneg _))⟩
    rw [orbitDim, ← S.finrank_over (R:=ℂ)]
    apply Submodule.finrank_mono
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x => h.orbit _ _ _ g _ x.property)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
