module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting

/-!
# Extension by an integral symbol

Given the finite cochains of a symbol, if they are integral continuous
cocycles vanishing at the real place, we can realize them literally in
a coefficient system extending the unit by the symbol's coefficient
system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix
namespace BSD.P4.Symbol
open Common
variable {V : Coeff}

structure Integral (s : Symbol V) : Prop where
  norm_le (ℓ : Nat.Primes) (g : GalAbs ℚ) (i) : ‖s.z ℓ g i‖ ≤ 1
  continuous (ℓ : Nat.Primes) : Continuous (s.z ℓ)
  cocycle (ℓ : Nat.Primes) (g h : GalAbs ℚ) :
    s.z ℓ (g * h) = V.actQ ℓ g *ᵥ s.z ℓ h + s.z ℓ g
  z_conj (ℓ : Nat.Primes) : s.z ℓ qbarConj = 0

namespace Integral
variable {s : Symbol V} (h : s.Integral) (ℓ : Nat.Primes)

def col (g : GalAbs ℚ) : Matrix V.ι Unit ℤ_[ℓ] :=
  Matrix.of fun i _ => ⟨_, h.norm_le ℓ g i⟩

lemma continuous_col : Continuous (h.col ℓ) :=
  continuous_matrix fun i _ =>
    ((continuous_apply i).comp (h.continuous ℓ)).subtype_mk _

lemma col_conj : h.col ℓ qbarConj = 0 := by
  ext i j
  apply Subtype.ext
  exact congrFun (h.z_conj ℓ) i


lemma col_mul (g g' : GalAbs ℚ) :
    h.col ℓ (g * g') = V.act ℓ g * h.col ℓ g' + h.col ℓ g := by
  let c := algebraMap ℤ_[ℓ] ℚ_[ℓ]
  apply map_injective (f := c) Subtype.val_injective
  beta_reduce
  rw [Matrix.map_add c (map_add c), Matrix.map_mul]
  ext i j
  exact congrFun (h.cocycle ℓ g g') i

lemma col_one : h.col ℓ 1 = 0 := by
  simpa using (h.col_mul ℓ 1 1).symm

/-- Literal cocycle extension in block coordinates. -/
@[instance_reducible] def E : Coeff where
  ι := V.ι.sum .one
  conj := fromBlocks V.conj 0 0 1
  act ℓ :=
    { toFun := fun g => fromBlocks (V.act ℓ g) (h.col ℓ g) 0 1
      map_one' := by simp [col_one, fromBlocks_one]
      map_mul' := by intros; rw [fromBlocks_multiply]; simp [col_mul] }
  continuous_act ℓ :=
    (V.continuous_act ℓ).matrix_fromBlocks (h.continuous_col ℓ) continuous_const continuous_const
  act_conj ℓ := by
    change fromBlocks _ _ _ _ = _
    rw [castInt_fromBlocks]
    simp [col_conj]


lemma act (g : GalAbs ℚ) :
    h.E.act ℓ g = fromBlocks (V.act ℓ g) (h.col ℓ g) 0 1 := rfl

lemma actQ (g : GalAbs ℚ) :
    h.E.actQ ℓ g = fromBlocks (V.actQ ℓ g) (Matrix.of fun i _ => s.z ℓ g i) 0 1 := by
  let c := algebraMap ℤ_[ℓ] ℚ_[ℓ]
  rw [Coeff.actQ_apply, act, fromBlocks_map, Matrix.map_zero c (map_zero c),
    Matrix.map_one c (map_zero c) (map_one c)]
  rfl

@[simps] def i : V ⟶ h.E :=
  ⟨fromRows 1 0, fun p g => by
    rw [act, castInt_fromRows, fromBlocks_mul_fromRows, fromRows_mul]
    simp⟩

@[simps] def p : h.E ⟶ Coeff.unit :=
  ⟨fromCols 0 1, fun p g => by
    rw [act, castInt_fromCols, fromCols_mul_fromBlocks, mul_fromCols]
    simp⟩

def splitting : Splitting h.i.matrix h.p.matrix :=
  .standard ..

lemma splitting_s : h.splitting.s = fromRows (0 : Matrix V.ι Unit ℤ) 1 := rfl

lemma invariant : h.E.conj * h.splitting.s = h.splitting.s := by
  rw [splitting_s]
  rw [show h.E.conj = fromBlocks V.conj 0 0 1 from rfl]
  rw [fromBlocks_mul_fromRows]
  simp


lemma actQ_vec (g : GalAbs ℚ) (x : V.ι → ℚ_[ℓ]) (y : ℚ_[ℓ]) :
    h.E.actQ ℓ g *ᵥ Sum.elim x (fun _ => y) =
      Sum.elim (V.actQ ℓ g *ᵥ x + y • s.z ℓ g) (fun _ => y) := by
  have e : (Matrix.of fun i (_ : Unit) => s.z ℓ g i) *ᵥ (fun _ => y) = y • s.z ℓ g := by
    ext
    simp [mulVec, dotProduct, mul_comm]
  rw [actQ, fromBlocks_mulVec]
  simp
  rw [← e]
  rfl

lemma i_vec {R : Type*} [Ring R] (x : V.ι → R) :
    h.i.matrix.castInt R *ᵥ x = Sum.elim x 0 := by
  rw [i_matrix, castInt_fromRows, fromRows_mulVec]
  simp

lemma p_vec (x : h.E.ι → ℤ) :
    h.p.matrix *ᵥ x = x ∘ Sum.inr := by
  rw [p_matrix, fromCols_mulVec]
  simp

def lift (R : Type*) [Ring R] : h.E.ι → R :=
  Sum.elim 0 (fun _ => 1)

lemma cast_s_col (R : Type*) [Ring R] :
    (fun i => (h.splitting.s.col () i : R)) = h.lift R := by
  rw [splitting_s]
  funext i; cases i
  · exact Int.cast_zero
  · exact Int.cast_one

lemma hears (g : GalAbs ℚ) :
    h.i.matrix.castInt _ *ᵥ s.z ℓ g =
      h.E.actQ ℓ g *ᵥ h.lift _ - h.lift _ := by
  rw [i_vec, lift, actQ_vec]
  simp
  funext i; cases i <;> simp

end BSD.P4.Symbol.Integral

end OAI.NumberTheory.BirchSwinnertonDyer
