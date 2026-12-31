module

public import OAI.InformationTheory.Langlands.KraftBook.Book
public import OAI.NumberTheory.Langlands.NFlag.FlagScale
public import OAI.NumberTheory.Langlands.MatIso.ArrayMat
public import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Separation of flags: interface

Adjusted parameters for P4 neutral:seed, using binary Kraft costs,
requests by rational matrices, scores in ℕ, and only asking for
dimensions that are powers of two. Width bound not needed. These choices
are to be bridged from the precise assumption of the manuscript.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

variable {C : Ac} [Abel C] {n m : ℕ}
  {I J K : Type*} [Finite I] [Finite J] [Finite K]
  {P : C}

/-- Direct sum. -/
def direct {X : I → C} (F : ∀ i, NFlag n (Sb (X i))) :
    NFlag n (Sb (bipro X)) where
  ge k := Sb.prodPi (fun i => (F i).ge k)
  anti _ _ h := Sb.prodPi_le_prodPi.mpr (fun i => (F i).anti h)
  at_zero := by simp
  at_end := by simp

@[simp] theorem ge_direct {X : I → C} (F : ∀ i, NFlag n (Sb (X i))) (k) :
    (direct F).ge k = Sb.prodPi (fun i => (F i).ge k) := rfl

variable (F : NFlag n (Sb (copies I P))) (G : NFlag m (Sb (copies I P)))

def reindex (e : I ≃ J) : NFlag n (Sb (copies J P)) := F.along (copies.reindex P e)

def tile (e : K ≃ J × I) : NFlag n (Sb (copies K P)) :=
  (direct (fun _ => F)).along (copies.packProd P e)

def replicate (J : Type*) [Finite J] : NFlag n (Sb (copies (J × I) P)) :=
  F.tile (Equiv.refl _)

@[simp] theorem ge_reindex (e : I ≃ J) (k) :
    (F.reindex e).ge k = (F.ge k).reindex e := rfl

@[simp] theorem ge_tile (e : K ≃ J × I) (k) :
    (F.tile e).ge k = (F.ge k).tile e := rfl

@[simp] theorem ge_replicate (k) :
    (F.replicate J).ge k = (F.ge k).replicate J := rfl

/-- Replication with the other index active. -/
def other : NFlag n (Sb (copies (I × I) P)) :=
  (F.replicate I).reindex (Equiv.prodComm I I)

/-- Rational matrix loss predicate. -/
def MatLoss [QLinear C] (M : Matrix I I ℚ) (k : ℕ) : Prop :=
  Loss (bipro.scalar P M) F F k

variable [Measured C]

/-- Un-normalized exchange distance squared. -/
def switchCost : ℝ := (F.replicate I).cost F.other

def switchD1 : ℝ := (F.replicate I).d1 F.other

/-- Normalized exchange distance. -/
def switchRms : ℝ := (F.replicate I).rms F.other

theorem switchCost_nonneg : 0 ≤ F.switchCost := cost_nonneg ..

theorem switchRms_nonneg : 0 ≤ F.switchRms := rms_nonneg ..

theorem switchRms_sq : F.switchRms ^ 2 = F.switchCost / len C (copies (I × I) P) :=
  rms_sq ..

theorem switchD1_sq_le : F.switchD1 ^ 2 ≤ len C (copies (I × I) P) * F.switchCost := by
  simpa [switchD1, switchCost] using d1_sq_le (F.replicate I) F.other

theorem pairScale_tile (e : K ≃ J × I) :
    PairScale F G (F.tile e) (G.tile e) (Nat.card J) := by
  let := Fintype.ofFinite J
  intro i j
  unfold tile
  rw [pairScale_along, ge_direct, ge_direct, ← Sb.prodPi_inf]
  simp [mass_sb, Length.sb_prodPi, Nat.card_eq_fintype_card]

end OAI.NumberTheory.Langlands.NFlag

namespace OAI.NumberTheory.Langlands

open InformationTheory.Langlands

/-- Quantitative seed hypothesis in cost units. -/
def SeedAt (A : Ac) [Abel A] [Measured A] [QLinear A] (B : ℕ) : Prop :=
  ∀ d : ℕ, B ≤ d →
    ∀ (I : Type) [Fintype I], Fintype.card I = 2 ^ d →
    ∀ b : KraftBook (Matrix I I ℚ),
    ∃ P : A, 0 < len A P ∧
      ∃ (n : ℕ) (F : NFlag n (Sb (copies I P))),
      b.All (fun M k => F.MatLoss M (B * (k + 1))) ∧
        (d : ℝ) ≤ B * F.switchRms ^ 2

/-- Qualitative form. No quantitative uniformity in `A` claimed. -/
def HasSeed (A : Ac) [Abel A] [Measured A] [QLinear A] : Prop :=
  ∃ B, SeedAt A B

end OAI.NumberTheory.Langlands

