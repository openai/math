module

public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.FiniteExpansionDefs

/-!
# Fibers of pure dimension and locally finite expansion
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k]
variable {W X Y Z : Space k} {f : X ⟶ Y}

/-- A morphism whose fibers have pure dimension d.
Tests over any field. No representability hypothesis. -/
def FibersPureDim (f : X ⟶ Y) (d : ℕ) : Prop :=
  ∀ ⦃K : CommAlgCat.{0} k⦄ (_ : IsField K) ⦃T : Space k⦄
    ⦃u : T ⟶ X⦄ ⦃p : T ⟶ Spec K⦄ ⦃q⦄, IsPullback u p f q → PureDim T d

namespace FibersPureDim

variable {d : ℕ}

lemma base (h : FibersPureDim f d) {i : W ⟶ X} {f' : W ⟶ Z}
    {j : Z ⟶ Y} (sq : IsPullback i f' f j) : FibersPureDim f' d :=
  fun _ hk _ _ _ _ sq' => h hk (sq'.paste_horiz sq)

lemma pb_snd (h : FibersPureDim f d) (j : Z ⟶ Y) : FibersPureDim (pb.snd f j) d :=
  h.base (pb.isPullback f j)

lemma pb_fst (h : FibersPureDim f d) (j : Z ⟶ Y) : FibersPureDim (pb.fst j f) d :=
  h.base (pb.isPullback j f).flip

end FibersPureDim

/-- A morphism locally of finite expansion. For example, locally of finite type,
integral, and perfections thereof. Includes representability. -/
abbrev LocallyFiniteExpansion (f : X ⟶ Y) :=
  Locally RingHom.FiniteExpansion f

/-- Convert an integral dimension bound to `WithBot ℕ∞` (negative means empty). -/
def dimBound : ℤ → WithBot ℕ∞
  | .ofNat n => n
  | .negSucc _ => ⊥

/-- Dimension bounded by an integer. -/
def DimLE (X : Space k) (n : ℤ) : Prop := dim X ≤ dimBound n

@[simp] lemma dimBound_natCast (n : ℕ) : dimBound n = n := rfl
@[simp] lemma dimBound_zero : dimBound 0 = 0 := rfl

lemma dimBound_neg {n : ℤ} (h : n < 0) : dimBound n = ⊥ := by
  cases n with
  | ofNat n => exact (not_lt_of_ge (Int.natCast_nonneg n) h).elim
  | negSucc => rfl

lemma dimBound_mono : Monotone dimBound := by
  rintro (_|_) (_|_) h
  · exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Int.ofNat_le.mp h))
  · exact (not_le_of_gt ((Int.negSucc_lt_zero _).trans_le (Int.natCast_nonneg _)) h).elim
  · exact bot_le
  · exact bot_le

lemma DimLE.mono {m n : ℤ} (h : DimLE X m) (he : m ≤ n) : DimLE X n :=
  le_trans h (dimBound_mono he)

/-- Point of dimension n (at the integral index n). -/
def HasDim (x : X.Pt) (n : ℤ) : Prop := (dimCl x : WithBot ℕ∞) = dimBound n

lemma HasDim.nonneg {x : X.Pt} {n : ℤ} (h : HasDim x n) : 0 ≤ n := by
  by_contra! hn
  exact WithBot.coe_ne_bot (h.trans (dimBound_neg hn))

lemma hasDim_natCast (x : X.Pt) (n : ℕ) : HasDim x n ↔ dimCl x = n :=
  WithBot.coe_eq_coe

end OAI.NumberTheory.Langlands.AG
