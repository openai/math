module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Catalog

/-!
# Window algebra of a place-form basis

N (inverse frame) and F (frame = inverse matrix). Construct F by
the geometric denominator expansion, giving its pieces F₀ and F₁.
Perform matrix algebra on the windows, in sensor End(Band).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open P2 P3 Sense _root_.MeasureTheory MeasureTheory _root_.CategoryTheory CategoryTheory Common.Hodge
open scoped NNRat

lemma scalar_comm {A : Type*} [CommSemiring A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : A) (M : Matrix ι ι A) : Matrix.scalar ι x * M = M * Matrix.scalar ι x := by
  ext i j
  simp [Matrix.scalar_apply,mul_comm]


variable {R : Realization} {p : Nat.Primes}
  {ι : Type} [Fintype ι] [DecidableEq ι]

structure Scan (R : Realization) (p : Nat.Primes) where
  T : Twig R p
  c : ℝ
  s : Sample p

namespace Scan

open Kit
variable [R.World] (H : Scan R p) (n : ℕ)

abbrev amp : Kit p →+* End (H.T.grove n) :=
  (H.T.sap n).comp (pick H.c H.s)

abbrev M := Matrix ι ι (End (H.T.grove n))

abbrev m : Matrix ι ι (Kit p) →+* M (ι := ι) H n := (H.amp n).mapMatrix


def op (r : ℚ≥0) (X : Matrix ι ι (Kit p)) : M H n (ι := ι) :=
  Matrix.of fun i j => H.T.frac n (pick H.c H.s (X i j)) (H.s.coal r)

omit [Fintype ι] [DecidableEq ι] in
lemma loss_op (r) (X : Matrix ι ι (Kit p)) (i j) :
    Loss (H.op n r X i j) (scorch p r) :=
  H.T.loss_frac n (H.s.coal_hot r) _

lemma denom (r) :
    H.m n (Matrix.scalar ι (Kit.z p r)) =
      Matrix.scalar ι (H.T.sap n (H.s.coal r)) := by
  change Matrix.map _ _ = _
  rw [cast_scalar,RingHom.comp_apply,pick_z]

lemma unit (r) : IsUnit (H.m n (Matrix.scalar ι (Kit.z p r))) := by
  rw [denom]
  exact (H.T.unit_sap n (H.s.coal_hot r)).map _

lemma clear (r) (X : Matrix ι ι (Kit p)) :
    H.m n (Matrix.scalar ι (Kit.z p r)) * H.op n r X = H.m n X := by
  rw [denom,Matrix.scalar_apply]
  ext i j
  rw [Matrix.diagonal_mul]
  exact H.T.mul_frac n (H.s.coal_hot r) _

lemma op_zero (X : Matrix ι ι (Kit p)) : H.op n 0 X = H.m n X := by
  simpa only [denom,Sample.coal_zero,map_one,one_mul] using H.clear n 0 X

omit [Fintype ι] [DecidableEq ι] in
lemma op_split (r) (X : Matrix ι ι (Kit p)) (i j) :
    H.op n r X i j =
      H.T.flint n (piece H.c false) H.s r (X i j false) +
      H.T.flint n (piece H.c true) H.s r (X i j true) := by
  rw [op,Matrix.of_apply,Twig.flint,Twig.flint,Twig.frac,Twig.frac,Twig.frac,
    ← mul_add,← map_add]
  rfl


lemma congr (x y : Kit p) (h : ∀ i w, WInt.map p n (x i w) = WInt.map p n (y i w)) :
    H.m n (Matrix.scalar ι x) = H.m n (Matrix.scalar ι y) := by
  change Matrix.map _ _ = Matrix.map _ _
  rw [cast_scalar,cast_scalar]
  refine congrArg _ (H.T.sap_congr n ?_)
  ext θ
  rw [Mist.red_apply,Mist.red_apply]
  change WInt.map _ _ (Kit.sum _ _ _ θ) = WInt.map _ _ (Kit.sum _ _ _ θ)
  rw [sum_eq,sum_eq,value,RingHom.comp_apply,RingHom.comp_apply]
  rw [← sub_eq_zero, ← map_sub,← map_sub,WInt.map_eq_zero]
  have hv := h (test H.c θ) (H.s θ).place
  rw [← sub_eq_zero, ← map_sub,WInt.map_eq_zero] at hv
  simpa only [map_pow,map_natCast] using! (map_dvd (Frame.twist (H.s θ).adjust⁻¹) hv)

end Scan


variable (p) in
lemma kit_power (r : ℚ≥0) (n : ℕ) : Kit.z p (r * n) = Kit.z p r ^ n := by
  ext i w
  simp [Kit.z,Kit.both,AInf.zPow_mul_natCast]


open Kit _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Frame

def splitOp [R.World] (H : Scan R p) (n : ℕ) (r : ℚ≥0)
    (X Y : Matrix ι ι (Kit p)) : H.M n (ι := ι) :=
  H.op n r X + p.val • H.op n (r*n) Y

lemma clear_split [R.World] (H : Scan R p) (r) (n : ℕ) (Z : Matrix ι ι (Kit p)) (a b) :
    H.m (n+1) (Matrix.scalar ι (Kit.z p (r*(↑(n+1:ℕ))))) *
      splitOp H (n+1) r (Matrix.scalar ι a * Z) (Matrix.scalar ι b * Z) =
      H.m (n+1) (Matrix.scalar ι (Kit.z p r ^ n*a + (p : Kit p)*b) * Z) := by
  have e (x y : H.M (n+1) (ι := ι)) : x * (p.val • y) = p.val • (x*y) :=
    map_nsmul (AddMonoidHom.mulLeft x) _ _
  rw [splitOp,mul_add,e,H.clear,kit_power,pow_succ,map_mul,map_mul,
    mul_assoc,H.clear,← map_mul,← map_nsmul,← map_add,← mul_assoc,
    ← smul_mul_assoc,← add_mul, ← map_mul,← map_nsmul,← map_add,nsmul_eq_mul]


theorem shard [R.World] (V : Frame.Global p ι) (hw : Frame.weight V)
    (c : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ X Y, ∀ H : Scan R p,
      splitOp H n (Knee.length p c) X Y * H.op n 0 (N V c) = 1 ∧
      H.op n 0 (N V c) * splitOp H n (Knee.length p c) X Y = 1 := by
  obtain (_|n) := n
  · omega
  obtain ⟨C,u,v⟩ := N_clear V c hw
  choose a b e using fun i => Knee.expansion p c i n
  let r := Knee.length p c
  let w := Kit.z p r ^ n * both a + (p : Kit p)*both b
  let q : Kit p →+* _ := Matrix.scalar ι
  refine ⟨q (both a) * C,q (both b) * C,fun H => ?_⟩
  let m := H.m (ι := ι) (n+1)
  let z := Kit.z p (r*((n+1:ℕ):ℚ≥0))
  have last : m (q z) = m (q w * q (d p c)) := by
    rw [← map_mul]
    refine H.congr _ _ _ fun i l => ?_
    rw [show z = Kit.z p r ^ (n+1) from kit_power ..]
    simp only [w,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.natCast_apply,
      ContinuousMap.pow_apply,ContinuousMap.mul_apply,ContinuousMap.add_apply,
      ContinuousMap.natCast_apply]
    exact e i

  have clear : m (q z) * splitOp H (n+1) r (q (both a) * C) (q (both b) * C) =
      m (q w * C) := clear_split ..
  have unit : IsUnit (m (q z)) := H.unit ..
  rw [H.op_zero]
  constructor
  · apply unit.mul_right_inj.mp
    rw [mul_one,← mul_assoc,clear,← map_mul,mul_assoc,v]
    exact last.symm
  · apply unit.mul_right_inj.mp
    rw [mul_one,← mul_assoc,← map_mul,scalar_comm,map_mul,mul_assoc,
      clear,← map_mul,← mul_assoc,← scalar_comm,mul_assoc,u]
    exact last.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
