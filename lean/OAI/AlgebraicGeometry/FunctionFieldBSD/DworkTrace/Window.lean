module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Weighted
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Matrix

/-!
# Dagger estimates on window matrices

Window Frobenius expands exponents by p up to exponentially
decaying tails. With potential ⌊|j|/b⌋ (b large), matrix coefficients
pay for potential differences and are still small outside boundedly
many columns. This gives uniform Gauss bounds on the characteristic
polynomial at radius p; and inverse cost estimates, losing the
maximum potential (we choose b large compared to the window size
divided by target precision).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open La

variable {p M c b : ℕ} [Fact p.Prime] {I : Type}

def Dagger (V : Coefs p I) (c : ℕ) : Prop :=
  ∀ i j (k : ℤ) (n : ℕ), c*n < k.natAbs → (p:ℤ_[p])^n ∣ V i j k

def fro (V : Coefs p I) (M : ℕ) (u : ℚ_[p]) : Matrix (I × win M) (I × win M) ℚ_[p] :=
  u • ((winMat V M).map PadicInt.Coe.ringHom)

private def potential (b : ℕ) (x : I × win M) : ℤ :=
  ((x.2.val.natAbs / b : ℕ) : ℤ)

private def discount (b : ℕ) (x : I × win M) : ℤ :=
  if x.2.val ∈ win (4*b) then -4 else 0

variable {V : Coefs p I} {u : ℚ_[p]}

private lemma tail (hd : Dagger V c) (hb : c < b) (x y : I × win M) :
    Prec (2*potential b y - potential b x - 1) (winMat V M x y : ℚ_[p]) := by
  unfold potential
  let a := y.2.val.natAbs / b
  let d := x.2.val.natAbs / b
  change Prec (2*a-d-1) _
  by_cases t : 2*a < d+1
  · exact (Prec.integer _).weaken (by omega)
  have ineq : 2*a*b ≤ (p*y.2.val).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,mul_assoc]
    exact Nat.mul_le_mul (Fact.out : p.Prime).two_le (Nat.div_mul_le_self ..)
  have tri := Int.natAbs_sub_le x.2.val (x.2.val-p*y.2.val)
  rw [sub_sub_cancel] at tri
  have : 2*(a:ℤ)-d-1 = ((2*a-(d+1) : ℕ):ℤ) := by omega
  rw [this,Prec.coe_dvd]
  refine hd _ _ _ _ (lt_of_le_of_lt (Nat.mul_le_mul_right _ hb.le) ?_)
  have : x.2.val.natAbs < d*b+b := Nat.lt_div_mul_add (by omega)
  have eq : b*(2*a-(d+1)) + (d*b+b) = 2*a*b := by
    rw [mul_comm b,← add_one_mul,← add_mul,Nat.sub_add_cancel (by omega)]
  omega

private lemma entry (hd : Dagger V c) (hb : c < b) (hu : Prec (-1) u) (x y : I × win M) :
    Prec (discount b y + potential b y - potential b x + 1) (fro V M u x y) := by
  refine (hu.mul (tail hd hb x y)).weaken ?_
  unfold discount potential
  split
  · have := Nat.zero_le (y.2.val.natAbs / b); omega
  · rename_i h
    rw [win,Set.mem_Ioo] at h
    have : 4 ≤ y.2.val.natAbs / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega

private lemma discount_nonpos (b : ℕ) (x : I × win M) : discount b x ≤ 0 := by
  unfold discount; split <;> decide

variable [Fintype I]

def floorCost (I : Type) [Fintype I] (b : ℕ) : ℤ :=
  Fintype.card (I × win (4*b)) * (-4)

private lemma sum_discount (M b : ℕ) :
    floorCost I b ≤ ∑ x : I × win M, discount b x := by
  unfold floorCost discount
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonpos_right (Int.ofNat_le.mpr ?_) (by decide)
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective
    (fun x => (x.val.1, ⟨x.val.2.val,(Finset.mem_filter.mp x.property).2⟩)) ?_
  rintro ⟨⟨_,⟨_,_⟩⟩,_⟩ ⟨⟨_,⟨_,_⟩⟩,_⟩
  simp

variable [DecidableEq I]

def fred (V : Coefs p I) (M : ℕ) (u : ℚ_[p]) : Polynomial ℚ_[p] :=
  (fro V M u).charpolyRev

lemma fred_bound (hd : Dagger V c) (hu : Prec (-1) u) (M : ℕ) :
    Bound (floorCost I (c+1)) (fred V M u) :=
  (char_bound _ _ _ (discount_nonpos _) (entry hd (Nat.lt_succ_self _) hu)).weaken
    (sum_discount M _)

/-- Column relation for a row in the square. -/
def Columns (P V : Coefs p I) (diag e : I → ℕ) (u : ℚ_[p]) : Prop :=
  (∀ i, e i ≤ 1) ∧ (∀ i, diag i = p ^ e i) ∧
  (∀ i j k, (P i j k : ℚ_[p]) = u * V i j k * (p : ℚ_[p]) ^ e j)

def weight (e : I → ℕ) (M : ℕ) : ℕ := ∑ x : I × win M, e x.1

variable {P : Coefs p I} {diag e : I → ℕ}

private lemma factor (col : Columns P V diag e u) (M z : ℕ) :
    (PadicInt.Coe.ringHom.mapMatrix (hor P diag M z)) =
      (1 - (z:ℚ_[p]) • fro V M u) *
        Matrix.diagonal (fun x => (p:ℚ_[p]) ^ e x.1) := by
  ext x y
  have hcol (i j : I) (k : ℤ) :
      PadicInt.Coe.ringHom (P i j k) =
        u * PadicInt.Coe.ringHom (V i j k) * (p : ℚ_[p]) ^ e j := col.2.2 i j k
  simp [hor, fro, winMat, col.2.1, hcol, Matrix.one_apply, Matrix.diagonal_apply]
  split
  · subst y; simp [sub_mul,mul_assoc]
  · simp [mul_assoc]

theorem hor_cost (col : Columns P V diag e u)
    (hd : Dagger V c) (hb : c < b) (hu : Prec (-1) u)
    {z n : ℕ} (nz : (fred V M u).eval (z:ℚ_[p]) ≠ 0)
    (small : ((fred V M u).eval (z:ℚ_[p])).valuation ≤
      floorCost I b - 1 - ((M/b : ℕ):ℤ) + n) :
    InvCost (hor P diag M z) n ∧
    ((hor P diag M z).det.valuation : ℤ) =
      ((fred V M u).eval (z:ℚ_[p])).valuation + weight e M := by
  have eq : ((hor P diag M z).det : ℚ_[p]) = (fred V M u).eval (z:ℚ_[p]) * p^weight e M := by
    change PadicInt.Coe.ringHom _ = _
    rw [RingHom.map_det, factor col, Matrix.det_mul, Matrix.det_diagonal,
        fred,PolyFrac.eval_det,weight, Finset.prod_pow_eq_pow_sum]
  have det : (hor P diag M z).det ≠ 0 := fun h =>
    mul_ne_zero nz (pow_ne_zero _ (NeZero.ne _)) (eq.symm.trans (by rw [h,PadicInt.coe_zero]))
  have val := congrArg Padic.valuation eq
  rw [PadicInt.valuation_coe, Padic.valuation_mul nz (pow_ne_zero _ (NeZero.ne _)),
    Padic.valuation_pow,Padic.valuation_p,mul_one] at val
  refine ⟨weighted_inv _ (fun y => discount b y + e y.1) (potential b)
    (show 0 ≤ 1+((M/b : ℕ):ℤ) by positivity) ?_ ?_ det ?_, val⟩
  · intro x y
    change Prec _ ((PadicInt.Coe.ringHom.mapMatrix (hor P diag M z)) x y)
    rw [factor col, Matrix.mul_diagonal, Matrix.sub_apply,Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply]
    have mon : Prec (discount b y + potential b y - potential b x)
        (if x=y then (1:ℚ_[p]) else 0) := by
      split
      · subst x; exact Prec.one.weaken (by have := discount_nonpos b y; omega)
      · exact Prec.zero
    exact ((mon.sub (((Prec.nat z).mul (entry hd hb hu x y)).weaken (by omega))).mul
      (Prec.prime.pow _)).weaken (by omega)
  · intro x y
    have hy : potential b y ≤ ((M/b : ℕ):ℤ) := by
      obtain ⟨l,r⟩ := y.2.property
      exact Int.ofNat_le.mpr (Nat.div_le_div_right (by omega))
    have hx : 0 ≤ potential b x := Int.natCast_nonneg _
    have := discount_nonpos b y
    have := col.1 y.1
    omega
  · have := sum_discount (I:=I) M b
    rw [val, Finset.sum_add_distrib, weight, Nat.cast_sum]
    omega

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
