module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.PushBounds

/-! # TranslateBasis format with unit summand -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open OAI.NumberTheory.Transcendence.PeriodRelations.Orbit Function

local notation "O" => ℤ_[2]

variable {I : Type} [DecidableEq I] [Fintype I] {T : Type*} [Monoid T] (ρ : T →* GL I O)

abbrev FieldIx (I : Type) := (Unit ⊕ I) × (Unit ⊕ I)

def sheet (t : T) (p : FieldIx I) : O :=
  (glSum (1, ρ t)).val p.1 p.2

def TranslateBasis (C : ℕ) : Prop := DyadicSpan (sheet ρ) C

namespace TranslateBasis

/-- A row, optionally subtracting the identity. -/
def row (b : Bool) (i : I) {A : Type} [CommRing A] :
    (FieldIx I → A) →ₗ[A] (I → A) where
  toFun v j := v (.inr i, .inr j) - if b = true ∧ i = j then v (.inl (), .inl ()) else 0
  map_add' _ _ := funext fun j => by
    simp only [Pi.add_apply]
    split_ifs <;> abel
  map_smul' _ _ := funext fun j => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]
    split_ifs <;> simp

omit [Fintype I] in
lemma row_small {C} {v : FieldIx I → ℤ} (h : RowBox v C) (b i) :
    RowBox (row b i v) (2*C) := by
  intro j
  rw [two_mul]
  refine (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h _) ?_)
  split
  · exact h _
  · simp

omit [Fintype I] in
lemma cast_row (b i) (v : FieldIx I → ℤ) :
    (Int.cast ∘ row b i v : I → O) = row b i (Int.cast ∘ v) := by
  ext; simp [row]

def mat (t : T) (b : Bool) : Matrix I I O :=
  (ρ t).val - if b then 1 else 0

lemma row_sheet (b i t) : row b i (sheet ρ t) = mat ρ t b i := by
  ext j : 1
  cases b <;> simp [row,sheet,mat,one_apply]

variable {ρ} {C : ℕ}

lemma rows (h : TranslateBasis ρ C) (b) :
    DyadicSpan (fun p : I × T => mat ρ p.2 b p.1) (C * spanCap (Fintype.card I) (2*C)) := by
  simp only [← row_sheet]
  exact DyadicSpan.work h (fun i => row b i) (fun i _ k => ⟨_, row_small k b i, cast_row b i _⟩)

def shot {A : Type} [CommRing A] (b : Bool) (v : I → A) :
    (FieldIx I → A) →ₗ[A] (I → A) where
  toFun x i := (row b i x) ⬝ᵥ v
  map_add' _ _ := by ext; rw [map_add, add_dotProduct, Pi.add_apply]
  map_smul' _ _ := by ext; rw [map_smul, smul_dotProduct]; rfl

def quote (n C B : ℕ) := C * spanCap n (n * (2*C*B))

lemma hits (h : TranslateBasis ρ C) {v : I → ℤ} {B} (w : RowBox v B) (b) :
    DyadicSpan (fun t => mat ρ t b *ᵥ (Int.cast ∘ v)) (quote (Fintype.card I) C B) := by
  have eq t : mat ρ t b *ᵥ (Int.cast ∘ v) = shot b (Int.cast ∘ v) (sheet ρ t) :=
    funext fun i => congrArg (· ⬝ᵥ _) (row_sheet ..).symm
  simp only [eq]
  refine DyadicSpan.once h _ fun x k => ⟨shot b v x, fun i => RowBox.dot (row_small k b i) w, ?_⟩
  funext i
  simp only [Function.comp_apply, shot, LinearMap.coe_mk, AddHom.coe_mk, ← cast_row]
  exact (Int.castRingHom O).map_dotProduct ..

lemma orbit (h : TranslateBasis ρ C) {v : I → ℤ} {B} (w : RowBox v B) :
    DyadicSpan (fun t => (ρ t).val *ᵥ (Int.cast ∘ v)) (quote (Fintype.card I) C B) := by
  simpa only [mat, Bool.false_eq_true, ↓reduceIte, sub_zero] using h.hits w false

lemma displacement (h : TranslateBasis ρ C) {v : I → ℤ} {B} (w : RowBox v B) :
    DyadicSpan (fun t => (ρ t).val *ᵥ (Int.cast ∘ v) - Int.cast ∘ v)
      (quote (Fintype.card I) C B) := by
  simpa only [mat, ↓reduceIte, sub_mulVec, one_mulVec] using h.hits w true

lemma fixed (h : TranslateBasis ρ C) :
    ∃ S : Summand I, SmallBasis S (C * spanCap (Fintype.card I) (2*C)) ∧
      ∀ x, x ∈ S.over O ↔ ∀ t, (ρ t).val *ᵥ x = x := by
  obtain ⟨S,d,g,-,r⟩ := h.rows true
  refine ⟨S.dual,r.dual, fun x => ?_⟩
  rw [S.dual.mem_over_dual, S.dual_dual]
  have e t : (ρ t).val *ᵥ x = x ↔ mat ρ t true *ᵥ x = 0 := by
    simp [mat,sub_mulVec, sub_eq_zero]
  constructor
  · exact fun p t => (e t).mpr (funext fun i => p _ (g.mem (i,t)))
  · intro p y hy
    let f : (I → O) →ₗ[O] O :=
      ⟨⟨fun z => z ⬝ᵥ x, fun _ _ => add_dotProduct ..⟩, fun _ _ => smul_dotProduct ..⟩
    exact g.extend f 0 (fun t => congrFun ((e _).mp (p t.2)) t.1) hy

end TranslateBasis
end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
