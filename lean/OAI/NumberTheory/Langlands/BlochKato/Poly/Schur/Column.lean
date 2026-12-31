module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Schur.Central
public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.Representation.Stationary

/-!
# P9 Schur index corollary: the column calculation

Given a group representation in a matrix algebra over a central division algebra of finite rank,
we study its multiplicity in an arbitrary model over the center, after splitting.

Here multiplicity is in the sense of `Model.mult` (dimension of intertwiner space).
In the application that dimension will be finite. For the calculation here, we can
use just the `finrank` convention: if infinite-dimensional all the numbers related
by positive factors are simultaneously zero.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly.Schur

open Langlands

open Module
open scoped Matrix TensorProduct

variable {G B : Type} [Group G] [Field B]

abbrev Hom (U : FRep B G) (M : Model B G) := U.ρ.IntertwiningMap M.ρ

-- As FRep.piHom, for maps into possibly infinite-dimensional reps.
def piHom {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → FRep B G) (M : Model B G) :
    Hom (FRep.pi U) M ≃ₗ[B] ∀ i, Hom (U i) M where
  toFun f i := f.comp (FRep.single U i)
  invFun g := ∑ i, (g i).comp (FRep.proj U i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := DFunLike.ext _ _ fun x => by
    rw [Representation.IntertwiningMap.sum_apply]
    change ∑ i, f (FRep.single U i (x i)) = _
    rw [← map_sum, FRep.sum_single]
  right_inv g := funext fun i => DFunLike.ext _ _ fun x => by
    change (∑ j, _ : Hom (FRep.pi U) M) (FRep.single U i x) = _
    rw [Representation.IntertwiningMap.sum_apply]
    change ∑ j, g j ((FRep.single U i x) j) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h; simp [h]
    · simp

lemma mult_copies (U : FRep B G) (n : ℕ) (M : Model B G) :
    M.mult (U.copies n) = n * M.mult U := by
  refine ((piHom (fun _ : Fin n => U) M).finrank_eq).trans ?_
  rw [finrank, rank_fun, Cardinal.toNat_mul, Fintype.card_fin, Cardinal.toNat_natCast]
  rfl

variable (B) {t : ℕ} {Δ : Type} [DivisionRing Δ] [Algebra B Δ]
  [FiniteDimensional B Δ] (φ : G →* Mat t Δ)

/-- The column representation: restriction of the left action on Δ^t. -/
@[expose] public def column : FRep B G where
  V := Fin t → Δ
  ρ := {
    toFun := fun g => Matrix.mulVecBilin B B (φ g)
    map_one' := by rw [map_one]; exact LinearMap.ext fun v => Matrix.one_mulVec v
    map_mul' := fun g h => by
      rw [map_mul]; exact LinearMap.ext fun v => (Matrix.mulVec_mulVec v _ _).symm
  }

/-- Left regular action of the algebra along φ. -/
def regular : FRep B G where
  V := Mat t Δ
  ρ := ((Algebra.lsmul B B (Mat t Δ)).toMonoidHom).comp φ

variable {B}

lemma mult_regular (M : Model B G) :
    M.mult (regular B φ) = t * M.mult (column B φ) := by
  have e : (regular B φ).Iso ((column B φ).copies t) :=
    ⟨.mk (Matrix.transposeLinearEquiv (Fin t) (Fin t) B Δ) (fun _ => rfl)⟩
  exact ((M.ρ.homFromCongr e.some).finrank_eq).trans (mult_copies _ _ _)

section Column

variable (B)
local notation "U" => column B φ

/-- Right multiplication on the column. -/
def right (a : Δ) : (U).Hom U :=
  FRep.Hom.mk' _ _ (Algebra.lsmul B B (Fin t → Δ) (MulOpposite.op a))
    fun g v => (Matrix.mulVec_smul (φ g) (MulOpposite.op a) v).symm

variable {B}

-- Therefore column multiplicity has the dimension of Δ as a factor.
lemma dvd_mult (M : Model B G) : finrank B Δ ∣ M.mult U := by
  let R := right B φ
  let : Module Δ (Hom U M) := {
    smul := fun a f => f.comp (R a)
    smul_zero := fun _ => rfl
    smul_add := fun _ _ _ => rfl
    one_smul := fun f => DFunLike.ext _ _ fun v =>
      congrArg f (show R 1 v = v from funext fun i => mul_one _)
    mul_smul := fun a b f => DFunLike.ext _ _ fun v =>
      congrArg f (show R (a * b) v = R b (R a v) from funext fun i => (mul_assoc _ _ _).symm)
    zero_smul := fun f => DFunLike.ext _ _ fun v => by
      change f (R 0 v) = 0
      rw [show R 0 v = 0 from funext fun i => mul_zero _, map_zero]
    add_smul := fun a b f => DFunLike.ext _ _ fun v => by
      change f (R (a + b) v) = f (R a v) + f (R b v)
      rw [← map_add]
      exact congrArg f (funext fun i => mul_add _ _ _)
  }
  have : IsScalarTower B Δ (Hom U M) := ⟨fun c a f => DFunLike.ext _ _ fun v => by
    change f (R (c • a) v) = c • f (R a v)
    rw [← map_smul]
    exact congrArg f (funext fun i => mul_smul_comm _ _ _)⟩
  exact ⟨_, (finrank_mul_finrank B Δ (Hom U M)).symm⟩

end Column

variable {K : Type} [Field K] [Algebra B K] {n : ℕ}
  (e : (K ⊗[B] Mat t Δ) ≃ₐ[K] Mat n K)

@[expose] public def via : G →* Mat n K :=
  e.toMonoidHom.comp (Algebra.TensorProduct.includeRight.toMonoidHom.comp φ)

/-- The representation on K^n via the splitting e. -/
public abbrev splitColumn : FRep K G := column K (via φ e)

lemma base_regular :
    ((regular B φ).baseChange K).Iso (regular K (via φ e)) := by
  refine ⟨.mk e.toLinearEquiv fun g => LinearMap.ext fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | tmul c m =>
    change Mat t Δ at m
    change e (c ⊗ₜ[B] (φ g * m)) = e (1 ⊗ₜ[B] φ g) * e (c ⊗ₜ[B] m)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

lemma ratio (M : Model B G) :
    n * (M.baseChange K).mult (splitColumn φ e) = t * M.mult (column B φ) := by
  rw [splitColumn, ← mult_regular, ← mult_regular]
  exact (((M.baseChange K).ρ.homFromCongr (base_regular φ e).symm.some).finrank_eq).trans
    ((regular B φ).multIn_extendScalars K M.ρ)

/-- After splitting over an algebraically closed field,
column multiplicity is a multiple of the index `d`, independent of splitting
(and of coefficient embedding). -/
public theorem mult_split [Algebra.IsCentral B Δ] [NeZero t] (M : Model B G) :
    ∃ m : ℕ, ∀ {L : Type} [Field L] [Algebra B L] [IsAlgClosed L]
      (e : (L ⊗[B] Mat t Δ) ≃ₐ[L] Mat (t * index B Δ) L),
      (M.baseChange L).mult (splitColumn φ e) = index B Δ * m := by
  obtain ⟨m, hm⟩ := dvd_mult φ M
  refine ⟨m, ?_⟩
  intro L _ _ _ e
  obtain ⟨hd, hr, _⟩ := splitting B L Δ t
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (NeZero.pos t) hd)
  rw [ratio, hm, hr, sq, mul_assoc, mul_assoc]

end OAI.NumberTheory.Langlands.BlochKato.Poly.Schur
