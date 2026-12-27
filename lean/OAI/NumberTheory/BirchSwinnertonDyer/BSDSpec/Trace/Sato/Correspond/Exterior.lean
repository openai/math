module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Correspond.Boundary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Lefschetz
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Exterior cohomology in marked coordinates
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato.Correspond

open Matrix
open scoped Kronecker

open ExteriorAlgebra Numeric.Cartan

abbrev E (I : Type) := ExteriorAlgebra ℂ (I → ℂ)
abbrev Deg (I : Type) (d : ℕ) := ⋀[ℂ]^d (I → ℂ)

variable {I : Type} [Fintype I] [DecidableEq I]
variable {J : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Fintype K] [DecidableEq K]
variable {a b : ℕ}

def e (i : I) : E I := ι ℂ (Pi.single i 1)
def cap (i : I) : E I →ₗ[ℂ] E I := c (LinearMap.proj i : Module.Dual ℂ (I → ℂ))
def pb (A : Matrix I J ℂ) : E I →ₐ[ℂ] E J :=
  ExteriorAlgebra.map (Matrix.toLin' Aᵀ)

omit [Fintype I] [DecidableEq I] in
lemma leftInduction {P : E I → Prop}
    (scalar : ∀ r : ℂ, P (algebraMap ℂ (E I) r)) (add : ∀ x y, P x → P y → P (x + y))
    (left : ∀ v x, P x → P (ι ℂ v * x)) (x : E I) : P x :=
  CliffordAlgebra.left_induction (P := P) 0 scalar add (fun _ _ => left _ _) x

omit [Fintype K] [DecidableEq K] in
lemma pb_pb (A : Matrix I J ℂ) (B : Matrix J K ℂ) (x : E I) :
    pb B (pb A x) = pb (A * B) x := by
  rw [← AlgHom.comp_apply]
  unfold pb
  rw [map_comp_map, transpose_mul, toLin'_mul]

lemma pb_one (x : E I) : pb (1 : Mat I) x = x := by
  unfold pb
  rw [transpose_one, toLin'_one, ExteriorAlgebra.map_id]; rfl

section
omit [Fintype J] [DecidableEq J]

lemma pb_ι (A : Matrix I J ℂ) (v) : pb A (ι ℂ v) = ι ℂ (Aᵀ *ᵥ v) := map_apply_ι _ _

lemma pb_deg (A : Matrix I J ℂ) {x : E I} (hx : x ∈ Deg I a) : pb A x ∈ Deg J a := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap => rw [AlgHom.commutes]; exact scalars.mpr ⟨_, rfl⟩
  | add _ _ _ _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
  | mem_mul _ hw n _ _ ih =>
    obtain ⟨w, rfl⟩ := hw
    rw [map_mul, pb_ι, Nat.succ_eq_add_one, add_comm]
    exact cup (gen _) ih
end

lemma expand (v : I → ℂ) : ι ℂ v = ∑ i, v i • e i := by
  simp only [e, ← map_smul, ← map_sum]
  congr 1
  ext; simp [Pi.single_apply]

lemma pb_e (A : Matrix I J ℂ) (i : I) : pb A (e i) = ∑ j, A i j • e j := by
  rw [e, pb_ι, expand]
  simp

section
omit [Fintype I] [DecidableEq I]

lemma sign {x y : E I} (hx : x ∈ Deg I a) (hy : y ∈ Deg I b) :
    x * y = (-1 : ℂ) ^ (a * b) • (y * x) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap => rw [zero_mul, pow_zero, one_smul, Algebra.commutes]
  | add _ _ _ _ _ ih jh => rw [add_mul, ih, jh, mul_add, smul_add]
  | mem_mul _ hw n _ _ ih =>
    obtain ⟨w, rfl⟩ := hw
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, Numeric.Cartan.flip _ hy,
      smul_mul_assoc, mul_assoc,
      smul_smul, Nat.succ_mul, pow_add]

lemma even_center {x : E I} (hx : x ∈ Deg I (2*a)) (z : E I) : z * x = x * z := by
  induction z using leftInduction with
  | scalar => exact Algebra.commutes _ _
  | add _ _ i j => rw [add_mul, mul_add, i, j]
  | left _ _ j => rw [mul_assoc, j, ← mul_assoc, Numeric.Cartan.flip _ hx, pow_mul, neg_one_sq,
    one_pow, one_smul, mul_assoc]

lemma cap_ι (i : I) (v) (z : E I) : cap i (ι ℂ v * z) = v i • z - ι ℂ v * cap i z :=
  rule _ _ _

lemma cap_scalar (i : I) (a) : cap i (algebraMap ℂ (E I) a) = 0 := const _ _

end

section
omit [Fintype I]

lemma e_deg (i : I) : e i ∈ Deg I 1 := gen _

lemma cap_e (i k : I) (z : E I) :
    cap i (e k * z) = (if i = k then z else 0) - e k * cap i z := by
  rw [e, cap_ι, Pi.single_apply]
  split <;> simp
end

omit [Fintype J] [DecidableEq J] in
lemma cap_pb (A : Matrix I J ℂ) (j : J) (x) :
    cap j (pb A x) = ∑ i, A i j • pb A (cap i x) := by
  induction x using leftInduction with
  | scalar => simp [cap_scalar]
  | add _ _ i k => simp only [map_add, i, k, smul_add, Finset.sum_add_distrib]
  | left v x ix =>
    rw [map_mul, pb_ι, cap_ι, ix]
    simp only [cap_ι, map_sub, map_mul, map_smul, pb_ι, smul_sub, Finset.sum_sub_distrib,
      smul_smul, ← Finset.sum_smul, Finset.mul_sum]
    simp only [mul_smul_comm]
    rfl

/-! ### Rational classes -/

section
omit [Fintype I]

/-- Basis words and rational combinations. -/
inductive Q : E I → Prop
  | scalar (a : ℂ) (ha : a ∈ q) : Q (algebraMap ℂ (E I) a)
  | add {x y} : Q x → Q y → Q (x+y)
  | letter (i) {x} : Q x → Q (e i * x)

variable {x y : E I}

lemma Q.one : Q (1 : E I) := by
  simpa using Q.scalar (I := I) 1 q.one_mem

lemma Q.zero : Q (0 : E I) := by
  simpa using Q.scalar (I := I) 0 q.zero_mem

lemma Q.e (i : I) : Q (Correspond.e i) := by simpa using Q.letter i Q.one

lemma Q.smul {r} (hr : r ∈ q) (hx : Q x) : Q (r • x) := by
  induction hx with
  | scalar _ ha =>
    rw [Algebra.smul_def, ← map_mul]
    exact Q.scalar _ (q.mul_mem hr ha)
  | add _ _ i j => rw [smul_add]; exact i.add j
  | letter _ _ i => rw [← mul_smul_comm]; exact i.letter _

lemma Q.sub (hx : Q x) (hy : Q y) : Q (x-y) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y]
  exact hx.add (hy.smul (q.neg_mem q.one_mem))

lemma Q.mul (hx : Q x) (hy : Q y) : Q (x*y) := by
  induction hx with
  | scalar _ ha =>
    rw [← Algebra.smul_def]; exact hy.smul ha
  | add _ _ i j => rw [add_mul]; exact i.add j
  | letter _ _ i => rw [mul_assoc]; exact i.letter _

lemma Q.pow (hx : Q x) (n : ℕ) : Q (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Q.one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma Q.cap (i) (hx : Q x) : Q (Correspond.cap i x) := by
  induction hx with
  | scalar => rw [cap_scalar]; exact Q.zero
  | add _ _ i j => rw [map_add]; exact i.add j
  | letter _ hx h =>
    rw [cap_e]
    exact Q.sub (by split; exact hx; exact Q.zero) (Q.letter _ h)

lemma Q.sum {T : Type} [Fintype T] {f : T → E I}
    (h : ∀ i, Q (f i)) : Q (∑ i, f i) :=
  Finset.sum_induction _ Q (fun _ _ => Q.add) Q.zero (fun i _ => h i)

lemma Q.constant (hx : Q x) : algebraMapInv x ∈ q := by
  induction hx with
  | scalar _ ha => rwa [algebraMap_leftInverse]
  | add _ _ i j => rw [map_add]; exact q.add_mem i j
  | letter =>
    simp [Correspond.e, algebraMapInv]
end

lemma Q.pull {x : E I} (hx : Q x) {A : Matrix I J ℂ}
    (h : ∀ i j, A i j ∈ q) : Q (pb A x) := by
  induction hx with
  | scalar _ ha => rw [AlgHom.commutes]; exact Q.scalar _ ha
  | add _ _ i j => rw [map_add]; exact i.add j
  | letter _ _ i =>
    rw [map_mul, pb_e]
    exact Q.mul (Q.sum fun _ => Q.smul (h _ _) (Q.e _)) i

lemma ratio {x : E I} (hx : x ∈ Deg I a) (hne : x ≠ 0)
    {r : ℂ} (hq : Q x) (hy : Q (r • x)) : r ∈ q := by
  induction a generalizing x with
  | zero =>
    obtain ⟨t, rfl⟩ := scalars.mp hx
    have ht : t ≠ 0 := fun h => hne (by rw [h, map_zero])
    have f := hy.constant
    have g := hq.constant
    rw [map_smul, algebraMap_leftInverse, smul_eq_mul] at f
    rw [algebraMap_leftInverse] at g
    exact mul_div_cancel_right₀ r ht ▸ q.div_mem f g
  | succ a ih =>
    obtain ⟨i, hi⟩ : ∃ i, cap i x ≠ 0 := by
      by_contra! hh
      have hc i : c ((Pi.basisFun ℂ I).coord i) x = 0 := by
        rw [show (Pi.basisFun ℂ I).coord i = LinearMap.proj i by
          ext v; simp [Module.Basis.coord_apply]]
        exact hh i
      have hn : ((a + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
      apply smul_ne_zero hn hne
      rw [← euler (Pi.basisFun ℂ I) hx]
      simp only [hc, mul_zero, Finset.sum_const_zero]
    apply ih (lower _ hx) hi (hq.cap i)
    rw [← map_smul]; exact hy.cap i

/-! ### Integration against a rational volume choice -/

structure Volume (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) where
  ω : E I
  dim : Fintype.card I = 2*d
  deg : ω ∈ Deg I (2*d)
  rat : Q ω
  ne : ω ≠ 0

namespace Volume

variable {d : ℕ} (V : Volume I d)

def read : E I →ₗ[ℂ] ℂ := (Module.Projective.exists_dual_eq_one ℂ V.ne).choose

lemma read_volume : V.read V.ω = 1 := (Module.Projective.exists_dual_eq_one ℂ V.ne).choose_spec

lemma reconstruct {x} (hx : x ∈ Deg I (2*d)) : V.read x • V.ω = x := by
  let ω : Deg I (2*d) := ⟨_, V.deg⟩
  have hne : ω ≠ 0 := fun h => V.ne (congrArg Subtype.val h)
  have rank : Module.finrank ℂ (Deg I (2*d)) = 1 := by
    rw [exteriorPower.finrank_eq]; simp [V.dim]
  have mem : (⟨_, hx⟩ : Deg I (2*d)) ∈ Submodule.span ℂ {ω} := by
    rw [(finrank_eq_one_iff_of_nonzero ω hne).mp rank]; trivial
  obtain ⟨r, h⟩ := Submodule.mem_span_singleton.mp mem
  have e : r • V.ω = x := congrArg Subtype.val h
  rw [← e, map_smul, read_volume, smul_eq_mul, mul_one]

lemma rational {x} (hx : x ∈ Deg I (2*d)) (hq : Q x) : V.read x ∈ q :=
  ratio V.deg V.ne V.rat ((V.reconstruct hx).symm ▸ hq)

lemma kill (v) : ι ℂ v * V.ω = 0 := by
  have rk : Module.finrank ℂ (Deg I (1 + 2*d)) = 0 := by
    rw [exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card, V.dim,
      Nat.choose_eq_zero_of_lt (by omega)]
  have : Subsingleton (Deg I (1 + 2*d)) := by
    exact Module.finrank_zero_iff.mp rk
  exact Subtype.ext_iff.mp (Subsingleton.elim (⟨_, cup (gen v) V.deg⟩ : Deg _ _) 0)

omit [Fintype K] [DecidableEq K] in
/-- Pullbacks agree when maps differ through I, after cupping with the point class. -/
lemma same (D : Matrix I K ℂ) (A B : Matrix J K ℂ) (L : Matrix J I ℂ)
    (h : A - B = L * D) (x : E J) :
    pb A x * pb D V.ω = pb B x * pb D V.ω := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap => rw [AlgHom.commutes, AlgHom.commutes]
  | add _ _ i j => rw [map_add, map_add, add_mul, add_mul, i, j]
  | mul _ _ i j =>
    have c (z) := even_center (pb_deg D V.deg) z
    rw [map_mul, map_mul, mul_assoc, mul_assoc, j, c, ← mul_assoc, i, mul_assoc]
  | ι v =>
    rw [← sub_eq_zero, ← sub_mul, pb_ι, pb_ι, ← map_sub, ← sub_mulVec, ← transpose_sub, h,
      transpose_mul, ← mulVec_mulVec, ← pb_ι, ← map_mul, V.kill, map_zero]

end Volume

end BSDSpec.Trace.Sato.Correspond

/-! ## Divisor to point class -/

namespace BSDSpec.Trace.Sato.Correspond

open Matrix
open scoped Kronecker

open ExteriorAlgebra Numeric.Cartan

variable {I : Type} [Fintype I] [DecidableEq I]
variable {J : Type} [Fintype J] [DecidableEq J]
variable {N : Motion I} {d : ℕ}

/-- Rational Hodge class (invariant under rotations). -/
structure Class (N : Motion I) (d : ℕ) (x : E I) : Prop where
  deg : x ∈ Deg I (2*d)
  rat : Q x
  hodge (s) : pb (N s) x = x

/-- Class of an alternating matrix. -/
def theta (P : Mat I) : E I :=
  (2 : ℂ)⁻¹ • ∑ i, ∑ j, P i j • (e i * e j)

lemma theta_deg (P : Mat I) : theta P ∈ Deg I 2 :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (cup (e_deg _) (e_deg _)))

private lemma reverse {A B M : Type} [Fintype A] [Fintype B] [AddCommMonoid M]
    (f : A → A → B → B → M) : ∑ i, ∑ j, ∑ k, ∑ l, f i j k l =
      ∑ l, ∑ k, ∑ j, ∑ i, f i j k l := by
  conv_lhs =>
    enter [2,i]
    arg 2
    ext j
    rw [Finset.sum_comm]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  exact fun _ _ => Finset.sum_comm

lemma pb_theta (A : Matrix I J ℂ) (P : Mat I) :
    pb A (theta P) = theta (Aᵀ * P * A) := by
  rw [theta, theta, map_smul]
  congr 1
  simp only [map_smul, map_sum, map_mul, pb_e, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.smul_sum, mul_apply, transpose_apply,
    Finset.sum_smul, smul_smul]
  rw [reverse]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  ac_rfl

lemma Divisor.cls {P} (h : Divisor N P) : Class N 1 (theta P) where
  deg := theta_deg P
  rat := Q.smul (q.inv_mem (by norm_num)) (Q.sum fun _ => Q.sum fun _ =>
    Q.smul (h.rat _ _) (Q.mul (Q.e _) (Q.e _)))
  hodge s := by rw [pb_theta, h.hodge]

variable {P : Mat I}

lemma cap_theta (hs : Pᵀ = -P) (k : I) :
    cap k (theta P) = ι ℂ (P k) := by
  have one : cap k 1 = 0 := by simpa using cap_scalar k 1
  have ee j : cap k (e j) = if k = j then 1 else 0 := by
    simpa [one] using cap_e k j 1
  have sk (i : I) : P i k = -P k i := congrArg (fun A => A k i) hs
  rw [expand]
  simp only [theta, map_smul, map_sum, cap_e, ee, mul_ite, mul_one, mul_zero,
    smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [sk, neg_smul, Finset.sum_neg_distrib]
  module

lemma theta_power (m : ℕ) : theta P ^ m ∈ Deg I (2*m) := by
  induction m with
  | zero => rw [pow_zero, mul_zero]; exact unit
  | succ m ih => rw [pow_succ, Nat.mul_succ]; exact cup ih (theta_deg P)

lemma cap_power (hs : Pᵀ = -P) (i : I) (m : ℕ) :
    cap i (theta P ^ (m+1)) = (m+1 : ℂ) • (ι ℂ (P i) * theta P ^ m) := by
  induction m with
  | zero => simp [cap_theta hs]
  | succ m ih =>
    have leib (x) : cap i (theta P * x) = cap i (theta P) * x + theta P * cap i x := by
      simpa [cap] using leibniz (LinearMap.proj i) (theta_deg P) x
    rw [pow_succ', leib, cap_theta hs, ih, mul_smul_comm, ← mul_assoc]
    rw [← even_center (a := 1) (theta_deg P), mul_assoc, ← pow_succ']
    rw [add_smul (m.succ : ℂ), one_smul, Nat.cast_succ, add_comm]

lemma theta_nonzero (hs : Pᵀ = -P) (hne : P.det ≠ 0)
    {m : ℕ} (hm : 2*m ≤ Fintype.card I) : theta P ^ m ≠ 0 := by
  induction m with
  | zero => rw [pow_zero]; exact one_ne_zero
  | succ m ih =>
    intro hz
    have eZ i : ι ℂ (P i) * theta P ^ m = 0 := by
      have st := cap_power hs i m
      rw [hz, map_zero] at st
      exact (smul_eq_zero.mp st.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)
    have all_vanish (v : I → ℂ) : ι ℂ v * theta P ^ m = 0 := by
      have sur : ∀ v, ∃ u, u ᵥ* P = v := by
        intro v
        exact ⟨v ᵥ* P⁻¹, by rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne),
          vecMul_one]⟩
      obtain ⟨u,rfl⟩ := sur v
      rw [show u ᵥ* P = ∑ i, u i • P i by ext; simp [vecMul, dotProduct]]
      simp [Finset.sum_mul, eZ]
    have ne : (Fintype.card I : ℂ) - (↑(2*m : ℕ) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast show Fintype.card I ≠ 2*m by omega)
    apply smul_ne_zero ne (ih (by omega))
    rw [← reverse_euler (Pi.basisFun ℂ I) (theta_power m)]
    simp [all_vanish]

/-- An invariant volume. -/
structure Point (N : Motion I) (d : ℕ) extends Volume I d where
  hodge (s) : pb (N s) ω = ω

/-- Nondegenerate divisor gives a volume.
Thus for this integration choice, divisor d-th power is *exactly* the point class. -/
def Divisor.point (h : Divisor N P) (hne : P.det ≠ 0) (hd : Fintype.card I = 2*d) :
    Point N d where
  ω := theta P ^ d
  dim := hd
  deg := theta_power d
  rat := h.cls.rat.pow d
  ne := theta_nonzero h.skew hne hd.ge
  hodge s := by rw [map_pow, h.cls.hodge]

lemma Divisor.even (h : Divisor N P) (hne : P.det ≠ 0) :
    ∃ d, Fintype.card I = 2*d := by
  rcases Nat.even_or_odd (Fintype.card I) with ⟨d,h⟩|tiny
  · exact ⟨d, by omega⟩
  · have hu := Matrix.det_transpose P
    rw [h.skew, det_neg, tiny.neg_one_pow, neg_one_mul] at hu
    exact (hne (neg_eq_self.mp hu)).elim

omit [DecidableEq I] in
lemma Divisor.copies (h : Divisor N P) (n) :
    Divisor (N.times n) (copies n P) where
  rat i j := by
    change (1 : Mat (Fin n)) i.1 j.1 * P i.2 j.2 ∈ q
    exact q.mul_mem (by rw [one_apply]; split <;> simp) (h.rat ..)
  skew := by
    change (1 : Mat (Fin n))ᵀ ⊗ₖ Pᵀ = _
    rw [transpose_one, h.skew]
    ext; simp [Correspond.copies]
  hodge s := by
    change ((1 : Mat (Fin n))ᵀ ⊗ₖ (N s)ᵀ) * (1 ⊗ₖ P) * (1 ⊗ₖ _) = _
    rw [transpose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, h.hodge, one_mul, one_mul]
    rfl

lemma det_copies (hne : P.det ≠ 0) (n) : (copies n P).det ≠ 0 := by
  rw [copies, det_kronecker, det_one, one_pow, one_mul]
  exact pow_ne_zero _ hne

/-! ### Integration on the product -/

def x : Matrix I (Twice I) ℂ := fromCols 1 0
def y : Matrix I (Twice I) ℂ := fromCols 0 1
def diff : Matrix I (Twice I) ℂ := fromCols (-1) 1
def graph (F : Mat I) : Matrix (Twice I) I ℂ := fromRows 1 F

section
omit [Fintype I]
lemma rat_x (i : I) (j) : x i j ∈ q := by
  cases j <;> rename_i j <;> by_cases h : i = j <;> simp [h, x]
lemma rat_y (i : I) (j) : y i j ∈ q := by
  cases j <;> rename_i j <;> by_cases h : i = j <;> simp [h, y]
lemma rat_diff (i : I) (j) : diff i j ∈ q := by
  cases j <;> rename_i j <;> by_cases h : i = j <;> simp [h, diff]
end

lemma x_both (g : Mat I) : x * both g = g * x := by
  rw [x, both, fromCols_mul_fromBlocks, mul_fromCols]
  simp
lemma y_both (g : Mat I) : y * both g = g * y := by
  rw [y, both, fromCols_mul_fromBlocks, mul_fromCols]
  simp
lemma diff_both (g : Mat I) : diff * both g = g * diff := by
  rw [diff, both, fromCols_mul_fromBlocks, mul_fromCols]
  simp

lemma x_graph (F : Mat I) : x (I := I) * graph F = (1 : Mat I) := by
  rw [x, graph, fromCols_mul_fromRows]; simp
lemma y_graph (F : Mat I) : y * graph F = F := by
  rw [y, graph, fromCols_mul_fromRows]; simp

lemma Divisor.delta (h : Divisor N P) :
    Divisor N.twice (diffᵀ * P * diff) where
  rat i j := by
    rw [mul_apply]
    exact q.sum_mem fun _ _ => q.mul_mem
      (by rw [mul_apply]; exact q.sum_mem fun _ _ => q.mul_mem (rat_diff ..) (h.rat ..))
      (rat_diff ..)
  skew := by
    rw [transpose_mul, transpose_mul, h.skew, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  hodge s := by
    change (both (N s))ᵀ * _ * both (N s) = _
    calc
      _ = ((diff (I := I)) * both (N s))ᵀ * P * ((diff (I := I)) * both (N s)) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (diff (I := I))ᵀ * ((N s)ᵀ * P * N s) * (diff (I := I)) := by
        rw [diff_both, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [h.hodge]

/- A common pull-to-graph identity. -/
lemma Volume.restrict (V : Volume I d) (F : Mat I) (a : E (Twice I)) :
    a * pb (diff * first F) V.ω =
    pb x (pb (graph F) a) * pb (diff * first F) V.ω := by
  rw [pb_pb]
  conv_lhs => arg 1; rw [← pb_one a]
  apply V.same _ _ _ (fromRows 0 1)
  rw [graph, x, fromRows_mul_fromCols, diff, first,
    fromCols_mul_fromBlocks, fromRows_mul_fromCols]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]

lemma Volume.product_ne (V : Volume I d) : pb x V.ω * pb y V.ω ≠ 0 := by
  intro h
  have eq_zero : pb y V.ω = 0 := by
    apply pair (Pi.basisFun ℂ (Twice I)) (2*d) _ (pb_deg y V.deg)
    · intro a ha
      rw [← even_center (pb_deg y V.deg)]
      have f := V.restrict (0 : Mat I) a
      have D : diff * first (0 : Mat I) = y (I := I) := by
        rw [diff, first, fromCols_mul_fromBlocks]; simp [y]
      rw [D] at f
      rw [f, ← V.reconstruct (pb_deg _ ha), map_smul, smul_mul_assoc, h, smul_zero]
    · simp [Twice, V.dim]
  apply V.ne
  have zero := congrArg (pb (graph (1 : Mat I))) eq_zero
  rw [pb_pb, y_graph, pb_one, map_zero] at zero
  exact zero

/-- Product point class and integration convention. -/
def Point.product (V : Point N d) : Point N.twice (2*d) where
  ω := pb x V.ω * pb y V.ω
  dim := by simp [Twice, V.dim]; omega
  deg := by rw [two_mul (2*d)]; exact cup (pb_deg _ V.deg) (pb_deg _ V.deg)
  rat := (V.rat.pull rat_x).mul (V.rat.pull rat_y)
  ne := V.toVolume.product_ne
  hodge s := by
    change pb (both (N s)) _ = _
    rw [map_mul, pb_pb, pb_pb, x_both, y_both, ← pb_pb, ← pb_pb, V.hodge]

/-- Pairing with the graph class (pullback of point class) is integration on graph. -/
lemma Point.formula (V : Point N d) (F : Mat I)
    {a : E (Twice I)} (ha : a ∈ Deg (Twice I) (2*d)) :
    V.product.read (a * pb (first F) (pb diff V.ω)) = V.read (pb (graph F) a) := by
  rw [pb_pb, V.toVolume.restrict]
  set r := V.read (pb (graph F) a)
  have f : pb (graph F) a = r • V.ω := (V.toVolume.reconstruct (pb_deg _ ha)).symm
  have h : diff * first F - y (I := I) = -F * x := by
    rw [diff, first, fromCols_mul_fromBlocks, x, mul_fromCols, y]
    ext _ (i|i) <;> simp
  have c := even_center (pb_deg x V.deg)
  rw [f, map_smul, smul_mul_assoc, ← c, V.toVolume.same x _ _ _ h, c, map_smul,
    show pb x V.ω * pb y V.ω = V.product.ω from rfl, Volume.read_volume, smul_eq_mul, mul_one]

end BSDSpec.Trace.Sato.Correspond

end OAI.NumberTheory.BirchSwinnertonDyer
