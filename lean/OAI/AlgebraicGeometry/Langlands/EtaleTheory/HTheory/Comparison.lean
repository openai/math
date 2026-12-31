module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.EtaleLaws
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Fil
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Interface to the period morphism

`PeriodLaws` is what we need from the concrete construction: a semilinear
map from D (de Rham) to B ⊗ E (rational étale) on smooth proper schemes,
filtered, multiplicative, natural, with normalization on P¹.
It extends to B ⊗ D linearly.

`ComparisonAPI` specifies the result: given `DRLaws` on D and
`EtaleLaws` on E, this extension is a filtered bijection.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory
open scoped TensorProduct

variable {K R : Type} [Field K] [Field R]
variable (D : HTheory K K) (E : HTheory K R)
variable (B : Type) [Field B] [Algebra K B] [Algebra R B]

abbrev PeriodMap :=
  ∀ ⦃X : Over (spec K)⦄ (_ : SP X) (n : ℕ),
    D.H X n →ₛₗ[algebraMap K B] B ⊗[R] E.H X n

variable {B}

structure PeriodLaws (F : D.Filtration) (U : ℤ → AddSubgroup B)
    (cmp : PeriodMap D E B) : Prop where
  coeff : CoeffFil U
  constK (x : K) : algebraMap K B x ∈ U 0
  constR (x : R) : algebraMap R B x ∈ U 0
  one {X} (h : SP X) : cmp h 0 (D.H X).one = 1 ⊗ₜ (E.H X).one
  cup {X} (h : SP X) {i j k} (e : i + j = k) (x : D.H X i) (y : D.H X j) :
    cmp h k ((D.H X).cup e x y) =
      baseChange₂ B ((E.H X).cup e) (cmp h i x) (cmp h j y)
  pull {X Y} (hX : SP X) (hY : SP Y) (f : X ⟶ Y) {n} (x : D.H Y n) :
    cmp hX n (D.pull f n x) = (E.pull f n).baseChange B (cmp hY n x)
  filtered {X} (h : SP X) {n a} {x} :
    x ∈ F X n a → cmp h n x ∈ filScalar R U (E.H X n) a
  normalize (h : SP (proj K 2)) :
    ∃ τ : B, τ ≠ 0 ∧ τ ∈ U 1 ∧ τ⁻¹ ∈ U (-1) ∧
      cmp h 2 (D.c (proj K 2) (projO K 2)) = τ ⊗ₜ E.c (proj K 2) (projO K 2)

structure Compared (F : D.Filtration) (U : ℤ → AddSubgroup B)
    (cmp : PeriodMap D E B) {X : Over (spec K)} (h : SP X) : Prop where
  finite (n) : Module.Finite K (D.H X n)
  bijective (n) : Function.Bijective (extendSL (cmp h n))
  filtered_iff {n} (r : ℤ) (x : B ⊗[K] D.H X n) :
    extendSL (cmp h n) x ∈ filScalar R U (E.H X n) r ↔ x ∈ filTensor U (F X n) r

class ComparisonAPI : Prop where
  comparison
    {K R B : Type} [Field K] [IsAlgClosed K] [Field R] [Field B] [Algebra K B] [Algebra R B]
    {D : HTheory K K} {E : HTheory K R} {F : D.Filtration} {U : ℤ → AddSubgroup B}
    {cmp : PeriodMap D E B}
    (hd : D.DRLaws F) (he : E.EtaleLaws) (hp : PeriodLaws D E F U cmp)
    {X : Over (spec K)} (h : SP X) :
    Compared D E F U cmp h

variable {D E} {F : D.Filtration} {U : ℤ → AddSubgroup B} {cmp : PeriodMap D E B}

namespace PeriodLaws
variable (hp : PeriodLaws D E F U cmp) {X Y : Over (spec K)} (h : SP X)
include hp

lemma extend_filtered {n r} {x : B ⊗[K] D.H X n} (hx : x ∈ filTensor U (F X n) r) :
    extendSL (cmp h n) x ∈ filScalar R U (E.H X n) r :=
  hp.coeff.extend _ (fun _ _ => hp.filtered h) hx

lemma extend_one :
    extendSL (cmp h 0) (1 ⊗ₜ (D.H X).one) = 1 ⊗ₜ (E.H X).one := by
  rw [extendSL_tmul, one_smul, hp.one]

lemma extend_pull (hY : SP Y) (f : X ⟶ Y) {n} (x : B ⊗[K] D.H Y n) :
    extendSL (cmp h n) ((D.pull f n).baseChange B x) =
      (E.pull f n).baseChange B (extendSL (cmp hY n) x) := by
  induction x with
  | add _ _ hx hy => simpa using congrArg₂ (· + ·) hx hy
  | tmul => rw [LinearMap.baseChange_tmul, extendSL_tmul, hp.pull h hY,
      extendSL_tmul, map_smul]

lemma extend_cup {i j k} (e : i + j = k)
    (x : B ⊗[K] D.H X i) (y : B ⊗[K] D.H X j) :
    extendSL (cmp h k) (baseChange₂ B ((D.H X).cup e) x y) =
      baseChange₂ B ((E.H X).cup e) (extendSL (cmp h i) x) (extendSL (cmp h j) y) := by
  induction x with
  | add _ _ hx hy => simpa using congrArg₂ (· + ·) hx hy
  | tmul =>
    induction y with
    | add _ _ hx hy => simpa using congrArg₂ (· + ·) hx hy
    | tmul => simp [hp.cup, ← mul_smul, mul_comm]

end PeriodLaws

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
