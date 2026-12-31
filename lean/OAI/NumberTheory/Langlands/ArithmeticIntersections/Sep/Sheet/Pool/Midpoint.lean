module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Calibrator.Calibration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Pool.PoolOrigin

/-!
# From approximate to exact midpoint valuation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sheet
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type}
  {s : Assay F B} {p : B → ℕ+} {S : Sheet F} {A D E A' D' : Row s.C}

namespace Pool
variable [CharZero F] {x y : S.Pool s p}


variable {P : S.Palette p}

lemma mismatch_low (z : S.Pool s p) {L : ℝ}
    (h : ∀ z, |u P (x*z)-u P (y*z)| ≤ L)
    {j m : ℕ} :
    |u P (x^(j+m+m) * y^j * z) - u P (x^(j+m) * y^(j+m) * z)| ≤ m*L := by
  suffices ∀ w, |u P (x^m*w)-u P (y^m*w)| ≤ m*L by
    convert this (x^(j+m) * y^j * z) using 4 <;> simp only [pow_add] <;> ac_rfl
  have k : Calibrator.Cost (u P) x y L := fun w => by linarith [(abs_le.mp (h w)).2]
  have t : Calibrator.Cost (u P) y x L := fun w => by linarith [(abs_le.mp (h w)).1]
  intro w
  exact abs_le.mpr (by constructor <;> linarith [k.pow m w,t.pow m w])

lemma mismatch_side (z : S.Pool s p) {L ε : ℝ} (he : 0 < ε)
    (h : ∀ z, |u P (x*z)-u P (y*z)| ≤ L)
    {i j n : ℕ} (t : i+j=n+n) (a : j ≤ i) :
    |u P (x^i * y^j * z) - u P (x^n * y^n * z)| ≤ ε*(i-(j:ℝ))^2 + L^2/ε := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
  have : i = j+m+m := by omega
  subst i
  apply (mismatch_low z h).trans
  push_cast
  rw [← sub_le_iff_le_add', le_div_iff₀ he]
  nlinarith [sq_nonneg (ε*m-L/2), sq_nonneg (ε*m)]

/-- Compare a repeated pair to a tensor-balanced product. The quadratic
penalty for imbalance is a supersolution of the coin-flip recurrence. -/
lemma walk (a : x.grade = y.grade) (d : x.dim = y.dim) (z : S.Pool s p)
    {L ε : ℝ} (he : 0 < ε) (h : ∀ z, |u P (x*z)-u P (y*z)| ≤ L)
    {i j n k : ℕ} (t : k+i+j=n+n) :
    |u P ((x+y)^k * x^i * y^j * z) - u P (x^n * y^n * z)| ≤
      ε*(i-(j:ℝ))^2 + L^2/ε + k*(P.k+ε) := by
  induction k generalizing i j with
  | zero =>
    rw [zero_add] at t
    rw [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero]
    rcases le_total j i with s|s
    · exact mismatch_side z he h t s
    · rw [mul_comm (x^i),mul_comm (x^n),sub_sq_comm]
      exact mismatch_side z he (fun z => (abs_sub_comm ..).trans_le (h z))
        ((add_comm ..).trans t) s
  | succ k ih =>
    let w := (x+y)^k * x^i * y^j * z
    have ha : (x*w).grade = (y*w).grade := by simp [a]
    have hd : (x*w).dim = (y*w).dim := by simp [d]
    obtain ⟨l,r⟩ := abs_le.mp (u_add P ha hd)
    rw [show (x+y)^k.succ * x^i * y^j * z = (x+y) * w by
      dsimp [w]; rw [pow_succ']; ac_rfl, plus_mul a]
    have hx := ih (i := i+1) (j := j) (by omega)
    have hy := ih (i := i) (j := j+1) (by omega)
    rw [show (x+y)^k * x^(i+1) * y^j * z = x*w by dsimp [w]; rw [pow_succ]; ac_rfl,
      abs_le] at hx
    rw [show (x+y)^k * x^i * y^(j+1) * z = y*w by dsimp [w]; rw [pow_succ]; ac_rfl,
      abs_le] at hy
    push_cast at hx hy ⊢
    exact abs_le.mpr (by constructor <;> linarith)

variable (H : Calibrator (u P : S.Pool s p → ℝ))

def MidBound (c : ℝ) : Prop :=
  ∀ x y : S.Pool s p, x.grade = y.grade → x.dim = y.dim →
    |H.h (x+y)-(H.h x+H.h y)/2| ≤ c

lemma crude : MidBound H (P.k + 2) := by
  intro x y a d
  obtain ⟨L,_,h⟩ := substitution P a
  obtain ⟨n,big⟩ := exists_nat_gt (L^2)
  have w := fun z => walk a d z zero_lt_one h (i := 0) (j := 0) (n := n) (k := n+n)
    (by simp)
  simp only [pow_zero,mul_one] at w
  have t := H.bound w
  rw [H.mul,H.pow,H.pow,H.pow, abs_le] at t
  push_cast at t
  have hn : (0 : ℝ) < n := (sq_nonneg _).trans_lt big
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ hn).mp <;> linarith

lemma h_repeat (n) (x : S.Pool s p) : H.h (rep n * x) = H.h x :=
  H.eq (fun z => by rw [mul_assoc,u_repeat])

lemma h_double (x : S.Pool s p) : H.h (x+x) = H.h x := by
  simpa only [rep_add,rep_one,plus_mul rfl, one_mul] using h_repeat H (1+1) x

/-- Squaring strictly improves a uniform midpoint defect since one
of the two children is a repetition. -/
lemma improve {c} (h : MidBound H c) : MidBound H (3*c/4) := by
  intro x y a d
  have b : (x*x).grade = (x*y).grade := by simp [a]
  have e : (x*x).grade = (y*y).grade := by simp [a]
  have outer := h (x*x+y*y) (x*y+x*y) (by simp [a])
    (by rw [dim_add e,dim_add rfl]; simp [d])
  rw [four e b b, flip (e.symm.trans b), h_double, H.mul x y] at outer
  have eq : (x*x+x*y)+(x*y+y*y) = (x+y)*(x+y) := by
    rw [plus_mul a,mul_plus x a,mul_plus y a,mul_comm y x]
  rw [eq,H.mul,abs_le] at outer
  have inner := h _ _ e (by simp [d])
  rw [H.mul x x,H.mul y y,abs_le] at inner
  exact abs_le.mpr (by constructor <;> linarith)

lemma midpoint (a : x.grade = y.grade) (d : x.dim = y.dim) :
    H.h (x+y) = (H.h x + H.h y)/2 := by
  let b := {c | MidBound H c}
  have good : MidBound H (sInf b) :=
    fun _ _ u v => le_csInf (s := b) ⟨_,crude H⟩ (fun _ h => h _ _ u v)
  have bdd : BddBelow b := ⟨0,fun _ h => (abs_nonneg _).trans (h _ _ a d)⟩
  have k : sInf b ≤ 3*sInf b/4 := csInf_le bdd (improve H good)
  linarith [abs_le.mp (good _ _ a d)]

lemma delta {z w : S.Pool s p}
    (a : x.grade = y.grade) (b : x.grade = z.grade) (c : x.grade = w.grade)
    (d : x.dim = y.dim) (e : z.dim = w.dim) :
    H.h (x+z) - H.h (y+z) = H.h (x+w) - H.h (y+w) := by
  have az := a.symm.trans b
  have aw := a.symm.trans c
  have eq : (x+z)+(y+w) = (x+w)+(y+z) := by
    rw [four b a c, four c a b, flip (b.symm.trans c)]
  have t := congrArg H.h eq
  rw [midpoint H (by simp [a]) (by rw [dim_add b,dim_add aw,d,e]),
      midpoint H (x := x+w) (by simp [a]) (by rw [dim_add c,dim_add az,d,e])] at t
  linarith

lemma delta_many {z w : S.Pool s p} (n : ℕ+)
    (a : x.grade = y.grade) (b : x.grade = z.grade) (c : x.grade = w.grade)
    (d : x.dim = y.dim) (e : n.val*x.dim + z.dim = x.dim + w.dim) :
    H.h (rep n*x+z) - H.h (rep n*y+z) = n.val*(H.h (x+w)-H.h (y+w)) := by
  induction n using PNat.recOn generalizing z with
  | one =>
    simp only [rep_one,one_mul]
    simpa using delta H a b c d (by simpa using e)
  | succ n ih =>
    simp at e
    have r : (rep n : S.Pool s p).grade = (1 : S.Pool s p).grade := by simp
    have rx : (rep n*x).grade = x.grade := by simp
    have ry : (rep n*y).grade = y.grade := by simp
    have yz := a.symm.trans b
    have t := ih (z := x+z) (by simp) (by rw [dim_add b]; linarith)
    have v := delta H (z := rep n*y+z) a (by simp [a]) c d (by
      rw [dim_add (ry.trans yz),dim_mul,dim_rep,← d]; linarith)
    rw [← assoc (ry.trans a.symm) b,flip (ry.trans a.symm),
      assoc (a.trans ry.symm) (ry.trans yz)] at t
    rw [rep_add,rep_one,plus_mul r,plus_mul r,one_mul,one_mul,assoc rx b,
      flip ry,assoc ry.symm (ry.trans yz)]
    simp
    linarith

lemma blend (a : x.grade = y.grade) (d : x.dim = y.dim) (n m : ℕ+) :
    (n.val + (m.val : ℝ)) * H.h (rep n*x + rep m*y) = n.val * H.h x + m.val * H.h y := by
  let k : ℕ+ := ⟨n.val + m.val - 1, by have := n.pos; have := m.pos; omega⟩
  have len : (n.val : ℝ) + m.val = 1 + k.val := by
    exact_mod_cast (show n.val + m.val = 1 + k.val by dsimp [k]; have := n.pos; omega)
  have t : n.val*x.dim + m.val*x.dim = x.dim + (rep k*x).dim := by
    rw [← add_mul,len,add_mul,one_mul,dim_mul,dim_rep]
  have c : x.grade = (rep k*x).grade := by simp
  have l := delta_many H (z := rep m*y) n a (by simp [a]) c d
    (by rw [dim_mul,dim_rep,← d,t])
  have r := delta_many H (z := rep n*x) m a (by simp) c d
    (by rw [dim_mul,dim_rep,add_comm,t])
  have nm : (rep n : S.Pool s p).grade = (rep m : S.Pool s p).grade := by simp
  rw [← plus_mul nm y, ← rep_add,h_repeat] at l
  rw [← plus_mul nm.symm x, ← rep_add,h_repeat,
    flip (show (rep m*y).grade = (rep n*x).grade by simp [a])] at r
  linear_combination m.val*l - n.val*r

/-- Exact pair valuation with row-dimension weights. -/
lemma balanced (a : x.grade = y.grade) :
    (x+y).dim * H.h (x+y) = x.dim * H.h x + y.dim * H.h y := by
  obtain ⟨n,e⟩ := exists_nat x
  obtain ⟨m,d⟩ := exists_nat y
  have t := blend H (x := rep m*x) (y := rep n*y) (by simp [a])
    (by simp [e,d,mul_comm]) n m
  rw [← mul_assoc,← mul_assoc, mul_comm (rep m) (rep n),
    ← mul_plus _ a, ← rep_mul,h_repeat,h_repeat,h_repeat] at t
  rwa [dim_add a,e,d]

end Pool
end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
