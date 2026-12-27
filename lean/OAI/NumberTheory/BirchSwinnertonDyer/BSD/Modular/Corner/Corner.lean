module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj

/-!
# Matrix corner lemma for Galois actions of Cayley–Hamilton type

Suppose that in an algebra, we have a Galois action satisfying the
quadratic relation dictated by a scalar trace and cyclotomic determinant.
A residual irreducibility condition manifests as certain test matrix
products having unit entries. Then this action comes via an actual
matrix algebra embedded in our algebra; we give explicit formulas.
This works integrally. Plain algebra (no deformation theory).

Main results: `Corner.embed` (when given a known matrix model)
and `Corner.lift` (constructs a model over Cp).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Corner

open Common

variable {p : Nat.Primes} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

theorem injective_mat (hinj : Function.Injective (algebraMap R A))
    (f : Mat R →ₐ[R] A) : Function.Injective f := by
  suffices ∀ m, f m = 0 → m = 0 from
    fun a b e => sub_eq_zero.mp (this _ (by rw [map_sub, e, sub_self]))
  intro m hm
  ext i j
  apply hinj
  simp only [Matrix.zero_apply, map_zero, ← f.commutes]
  have : algebraMap R (Mat R) (m i j) =
      ∑ k, Matrix.single k i 1 * m * Matrix.single j k 1 := by
    simp only [Matrix.single_mul_mul_single, one_mul, mul_one]
    rw [Matrix.sum_single_eq_diagonal (fun _ => m i j)]
    ext a b
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  rw [this]
  simp only [map_sum, map_mul, hm, mul_zero, zero_mul, Finset.sum_const_zero]

/-- Formula data: a trace function; `h` is for 1/2. -/
structure Shape (R : Type*) [CommRing R] where
  tr : Gℚ → R
  h : R
  half : h + h = 1

namespace Shape

variable (t : Shape R)

def a (g : Gℚ) : R := t.h * (t.tr g + t.tr (qbarConj * g))
def d (g : Gℚ) : R := t.h * (t.tr g - t.tr (qbarConj * g))

theorem a_add_d (g : Gℚ) : t.a g + t.d g = t.tr g := by
  unfold a d
  linear_combination t.tr g * t.half

def k (g h : Gℚ) : R := t.a (g * h) - t.a g * t.a h
def k' (g h : Gℚ) : R := t.d (g * h) - t.d g * t.d h

end Shape

/-- Pivot: `x,y` witness a unit upper and unit lower entry respectively.
`b` gauges the normalization of upper/lower rows; `c` follows. -/
structure Pivot (t : Shape R) where
  x : Gℚ
  y : Gℚ
  b : Rˣ
  c : Rˣ
  bc : t.k x y = b * (c : R)
  unit : IsUnit (t.k' y x)

def Pivot.mat {t : Shape R} (v : Pivot t) (g : Gℚ) : Mat R :=
  !![t.a g, ↑(v.c⁻¹) * t.k g v.y; ↑(v.b⁻¹) * t.k v.x g, t.d g]

variable (p) [Algebra ℤ_[p] R]

/-- Action satisfying the quadratic relation. -/
structure Model (t : Shape R) (A : Type*) [Ring A] [Algebra R A] where
  r : Gℚ →* A
  ch (g) : r g + algebraMap ℤ_[p] R (cyc ℚ p g) • r g⁻¹ = t.tr g • (1 : A)

variable {p}

namespace Model

variable {t : Shape R} (m : Model p t A) (v : Pivot t)

def e : A := t.h • (1 + m.r qbarConj)
def f : A := 1 - m.e

theorem e_add_f : m.e + m.f = 1 := add_sub_cancel _ _

theorem ce : m.r qbarConj * m.e = m.e := by
  rw [e, mul_smul_comm, mul_add, ← map_mul, qbarConj_mul_qbarConj, map_one, mul_one, add_comm]

theorem ec : m.e * m.r qbarConj = m.e := by
  rw [e, smul_mul_assoc, add_mul, ← map_mul, qbarConj_mul_qbarConj, map_one, one_mul, add_comm]

theorem f_eq : m.f = t.h • (1 - m.r qbarConj) := by
  rw [f, sub_eq_iff_eq_add, e, ← smul_add, sub_add_add_cancel, smul_add, ← add_smul, t.half, one_smul]

theorem cf : m.r qbarConj * m.f = -m.f := by
  rw [f_eq, mul_smul_comm, mul_sub, ← map_mul, qbarConj_mul_qbarConj, map_one,
    mul_one, ← smul_neg, neg_sub]

theorem fc : m.f * m.r qbarConj = -m.f := by
  rw [f_eq, smul_mul_assoc, sub_mul, ← map_mul, qbarConj_mul_qbarConj, map_one,
    one_mul, ← smul_neg, neg_sub]

theorem ee : m.e * m.e = m.e := by
  rw [show m.e * m.e = t.h • (1 + m.r qbarConj) * m.e from rfl,
    smul_mul_assoc, add_mul, ce, one_mul, smul_add, ← add_smul, t.half, one_smul]

theorem ef : m.e * m.f = 0 := by rw [f, mul_sub, ee, mul_one, sub_self]
theorem fe : m.f * m.e = 0 := by rw [f, sub_mul, ee, one_mul, sub_self]
theorem ff : m.f * m.f = m.f := by
  rw [show m.f * m.f = (1 - m.e) * m.f from rfl, sub_mul, ef, one_mul, sub_zero]

private theorem chc (g : Gℚ) :
    m.r qbarConj * m.r g - algebraMap ℤ_[p] R (cyc ℚ p g) • (m.r g⁻¹ * m.r qbarConj) =
      t.tr (qbarConj * g) • (1 : A) := by
  simpa [map_mul, sub_eq_add_neg] using m.ch (qbarConj * g)

theorem ege (g : Gℚ) : m.e * m.r g * m.e = t.a g • m.e := by
  have e1 := congrArg (· * m.e) (m.ch g)
  have e2 := congrArg (· * m.e) (m.chc g)
  simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, mul_assoc, ce] at e1 e2
  conv_lhs => lhs; lhs; rw [e]
  rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, add_mul, one_mul,
    Shape.a, mul_smul, add_smul, ← e1, ← e2]
  congr 1
  abel

theorem fgf (g : Gℚ) : m.f * m.r g * m.f = t.d g • m.f := by
  have e1 := congrArg (· * m.f) (m.ch g)
  have e2 := congrArg (· * m.f) (m.chc g)
  simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, mul_assoc, cf, mul_neg, smul_neg] at e1 e2
  conv_lhs => lhs; lhs; rw [f_eq]
  rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, sub_mul, one_mul,
    Shape.d, mul_smul, sub_smul, ← e1, ← e2]
  congr 1
  abel

def upper (g : Gℚ) : A := m.e * m.r g * m.f
def lower (g : Gℚ) : A := m.f * m.r g * m.e

theorem upper_lower (g h : Gℚ) :
    m.upper g * m.lower h = t.k g h • m.e := by
  unfold upper lower
  rw [← mul_assoc, ← mul_assoc, mul_assoc (_ * m.r g), ff, f, mul_sub,
    mul_one, sub_mul, sub_mul, ege, smul_mul_assoc, smul_mul_assoc, ege,
    mul_assoc m.e (m.r g), ← map_mul, ege, Shape.k, sub_smul, mul_smul]

theorem lower_upper (g h : Gℚ) :
    m.lower g * m.upper h = t.k' g h • m.f := by
  unfold upper lower
  rw [← mul_assoc, ← mul_assoc, mul_assoc (_ * m.r g), ee,
    show m.e = 1 - m.f by rw [f, sub_sub_cancel], mul_sub, mul_one,
    sub_mul, sub_mul, fgf, smul_mul_assoc, smul_mul_assoc, fgf,
    mul_assoc m.f (m.r g), ← map_mul, fgf, Shape.k', sub_smul, mul_smul]

def i : A := (↑v.b⁻¹ : R) • m.upper v.x
def j : A := (↑v.c⁻¹ : R) • m.lower v.y

theorem ei : m.e * m.i v = m.i v := by
  rw [i, upper, mul_smul_comm, ← mul_assoc, ← mul_assoc, ee]

theorem ie : m.i v * m.e = 0 := by
  rw [i, upper, smul_mul_assoc, mul_assoc, fe, mul_zero, smul_zero]

theorem fi : m.f * m.i v = 0 := by
  rw [i, upper, mul_smul_comm, ← mul_assoc, ← mul_assoc, fe, zero_mul, zero_mul, smul_zero]

theorem «if» : m.i v * m.f = m.i v := by
  rw [i, upper, smul_mul_assoc, mul_assoc, ff]

theorem fj : m.f * m.j v = m.j v := by
  rw [j, lower, mul_smul_comm, ← mul_assoc, ← mul_assoc, ff]

theorem jf : m.j v * m.f = 0 := by
  rw [j, lower, smul_mul_assoc, mul_assoc, ef, mul_zero, smul_zero]

theorem ej : m.e * m.j v = 0 := by
  rw [j, lower, mul_smul_comm, ← mul_assoc, ← mul_assoc, ef, zero_mul, zero_mul, smul_zero]

theorem je : m.j v * m.e = m.j v := by
  rw [j, lower, smul_mul_assoc, mul_assoc, ee]

theorem ii : m.i v * m.i v = 0 := by
  conv_lhs => rhs; rw [← ei]
  rw [← mul_assoc, ie, zero_mul]

theorem jj : m.j v * m.j v = 0 := by
  conv_lhs => rhs; rw [← fj]
  rw [← mul_assoc, jf, zero_mul]

theorem ij : m.i v * m.j v = m.e := by
  rw [i, j, mul_smul_comm, smul_mul_assoc, upper_lower, v.bc,
    mul_smul, ← mul_smul (↑v.b⁻¹ : R), Units.inv_mul, one_smul,
    ← mul_smul, Units.inv_mul, one_smul]

theorem ji : m.j v * m.i v = m.f := by
  obtain ⟨d, hd, h⟩ : ∃ d : R, IsUnit d ∧ m.j v * m.i v = d • m.f := by
    rw [j, i, mul_smul_comm, smul_mul_assoc, lower_upper, ← mul_smul, ← mul_smul]
    exact ⟨_, (v.b⁻¹.isUnit.mul v.c⁻¹.isUnit).mul v.unit, rfl⟩
  apply hd.smul_left_cancel.mp
  calc d • (m.j v * m.i v)
      = (d • m.f) * m.j v * m.i v := by rw [smul_mul_assoc, fj, smul_mul_assoc]
    _ = d • m.f := by rw [← h, mul_assoc (m.j v), ij, je]

def build (P : Mat R) : A :=
  P 0 0 • m.e + P 0 1 • m.i v + P 1 0 • m.j v + P 1 1 • m.f

theorem build_add (P Q : Mat R) :
    m.build v (P+Q) = m.build v P + m.build v Q := by
  simp only [build, Matrix.add_apply, add_smul]
  abel

theorem build_scalar (x : R) :
    m.build v (algebraMap R _ x) = algebraMap R _ x := by
  simp [build, Matrix.algebraMap_matrix_apply, ← smul_add,
    e_add_f, Algebra.algebraMap_eq_smul_one]

theorem build_mul (P Q : Mat R) :
    m.build v (P*Q) = m.build v P * m.build v Q := by
  simp only [build, Matrix.mul_apply, Fin.sum_univ_two, add_mul, mul_add,
    smul_mul_smul_comm, ee, ef, ei, ej, fe, ff, fi, fj,
    ie, «if», ii, ij, je, jf, ji, jj,
    add_smul, smul_zero, zero_add, add_zero]
  abel

def embed : Mat R →ₐ[R] A where
  toFun := m.build v
  map_one' := by simpa only [map_one] using m.build_scalar v 1
  map_zero' := by simpa only [map_zero] using m.build_scalar v 0
  map_add' := m.build_add v
  map_mul' := m.build_mul v
  commutes' := m.build_scalar v

private theorem upper_form (g : Gℚ) :
    m.upper g = (↑v.c⁻¹ * t.k g v.y) • m.i v := by
  calc m.upper g
      = m.upper g * m.j v * m.i v := by rw [mul_assoc, ji, upper, mul_assoc _ m.f, ff]
    _ = _ := by rw [j, mul_smul_comm, upper_lower, ← mul_smul, smul_mul_assoc, ei]

private theorem lower_form (g : Gℚ) :
    m.lower g = (↑v.b⁻¹ * t.k v.x g) • m.j v := by
  calc m.lower g
      = m.j v * (m.i v * m.lower g) := by rw [← mul_assoc, ji, lower, ← mul_assoc, ← mul_assoc, ff]
    _ = _ := by rw [i, smul_mul_assoc, upper_lower, ← mul_smul, mul_smul_comm, je]

theorem embed_mat (g : Gℚ) : m.embed v (v.mat g) = m.r g := by
  change m.build v _ = _
  simp [build, Pivot.mat]
  rw [← ege, ← upper_form, ← lower_form, ← fgf, upper, lower, add_assoc (_ + _),
    ← mul_add, ← mul_add, e_add_f, mul_one, mul_one, ← add_mul, e_add_f, one_mul]

theorem embed_sign : m.embed v (signMat R) = m.r qbarConj := by
  have hc : m.r qbarConj = m.e + -m.f := by
    rw [← mul_one (m.r qbarConj), ← e_add_f m, mul_add, ce, cf]
  change m.build v _ = _
  simp [build, signMat, hc]

theorem mat_trace (g : Gℚ) : (v.mat g).trace = t.tr g := by
  simp [Matrix.trace_fin_two, Pivot.mat, t.a_add_d]

include m in
theorem det (hinj : Function.Injective (algebraMap R A)) (g : Gℚ) :
    (v.mat g).det = algebraMap ℤ_[p] R (cyc ℚ p g) := by
  have adj (B : Mat R) : B.adjugate = algebraMap R _ B.trace - B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.algebraMap_matrix_apply, Matrix.trace_fin_two]
  have eq := congrArg (m.embed v) (v.mat g).mul_adjugate
  rw [adj, mat_trace, ← Algebra.algebraMap_eq_smul_one,
    map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, embed_mat,
    Algebra.algebraMap_eq_smul_one (t.tr g), ← m.ch, add_sub_cancel_left,
    mul_smul_comm, ← map_mul, mul_inv_cancel, map_one,
    ← Algebra.algebraMap_eq_smul_one] at eq
  exact hinj eq.symm

end Model

section shadows

variable [TopologicalSpace R]

/-- Known model lifting a trace. -/
structure Shadow (t : Shape R) (ρ : GRep Gℚ R) : Prop where
  conj : ρ qbarConj = signMat R
  tr (g : Gℚ) : t.tr g = ρ.tr g

namespace Shadow

variable {t : Shape R} {ρ : GRep Gℚ R} (s : Shadow t ρ)
include s

theorem a (g : Gℚ) : t.a g = ρ g 0 0 := by
  simp only [Shape.a, s.tr, GRep.tr, map_mul, s.conj,
    Matrix.trace_fin_two, Matrix.mul_apply]
  simp [signMat]
  linear_combination (ρ g 0 0) * t.half

theorem d (g : Gℚ) : t.d g = ρ g 1 1 := by
  rw [← add_right_inj (t.a g), Shape.a_add_d, s.a, s.tr, GRep.tr, Matrix.trace_fin_two]

theorem k (g h : Gℚ) : t.k g h = ρ g 0 1 * ρ h 1 0 := by
  simp [Shape.k, s.a, Matrix.mul_apply]

theorem k' (g h : Gℚ) : t.k' g h = ρ g 1 0 * ρ h 0 1 := by
  simp [Shape.k', s.d, Matrix.mul_apply]

theorem pivot {x y : Gℚ} (hx : IsUnit (ρ x 0 1)) (hy : IsUnit (ρ y 1 0)) :
    ∃ v : Pivot t, ∀ g, v.mat g = ρ g := by
  refine ⟨⟨x,y,hx.unit,hy.unit, s.k x y,
    by rw [s.k']; exact hy.mul hx⟩, fun g => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pivot.mat, s.a, s.d, s.k]
  · rw [mul_comm _ (ρ y 1 0)]
    exact hy.unit.inv_mul_cancel_left _
  · exact hx.unit.inv_mul_cancel_left _

end Shadow

end shadows

variable (X : Start p)

def shape (h2 : IsUnit (2 : ℤ_[p])) (tr : Gℚ → R) : Shape R where
  tr := tr
  h := algebraMap ℤ_[p] R (h2.unit⁻¹).val
  half := by
    rw [← map_add, ← two_mul,
      show 2 * (h2.unit⁻¹).val = 1 from h2.unit.mul_inv, map_one]

theorem embed (h2 : IsUnit (2 : ℤ_[p])) [TopologicalSpace R] (ρ : GRep Gℚ R)
    (conj : ρ qbarConj = signMat R) (ux : ∃ x, IsUnit (ρ x 0 1)) (uy : ∃ y, IsUnit (ρ y 1 0))
    (r : Gℚ →* A)
    (ch : ∀ g, r g + algebraMap ℤ_[p] R (cyc ℚ p g) • r g⁻¹ = ρ.tr g • (1 : A)) :
    ∃ f : Mat R →ₐ[R] A, ∀ g, f (ρ g) = r g := by
  have s : Shadow (shape h2 ρ.tr) ρ := ⟨conj, fun _ => rfl⟩
  obtain ⟨_, hx⟩ := ux
  obtain ⟨_, hy⟩ := uy
  obtain ⟨v,h⟩ := s.pivot hx hy
  let m : Model p (shape h2 ρ.tr) A := ⟨r, ch⟩
  exact ⟨m.embed v, fun g => by rw [← h]; exact m.embed_mat v g⟩

private theorem cp_pivot {tr : Gℚ → Cp p} (red : ∀ g, Reduces (tr g) (X.r.tr g)) :
    ∃ v : Pivot (shape X.two_unit tr), ∀ g i j, Reduces (v.mat g i j) (X.r g i j) := by
  let t := shape X.two_unit tr
  let r := shape X.two_unit X.r.tr
  have s : Shadow r X.r := ⟨X.conj, fun _ => rfl⟩

  have rh : Reduces t.h r.h := Reduces.zcp (X.two_unit.unit⁻¹).val
  have ra (g) : Reduces (t.a g) (r.a g) := rh.mul ((red _).add (red _))
  have rd (g) : Reduces (t.d g) (r.d g) := rh.mul ((red _).sub (red _))
  have rk (g h) : Reduces (t.k g h) (X.r g 0 1 * X.r h 1 0) := by
    rw [← s.k]
    exact (ra _).sub ((ra _).mul (ra _))
  have rk' (g h) : Reduces (t.k' g h) (X.r g 1 0 * X.r h 0 1) := by
    rw [← s.k']
    exact (rd _).sub ((rd _).mul (rd _))
  obtain ⟨x,hx⟩ := X.upper
  obtain ⟨y,hy⟩ := X.lower
  let b : Cp p := (X.r x 0 1).val
  let c := b⁻¹ * t.k x y
  have rb : Reduces b (X.r x 0 1) := by simp [b, Reduces]
  have rc : Reduces c (X.r y 1 0) := by
    simpa only [inv_mul_cancel_left₀ hx] using (rb.inv hx).mul (rk x y)
  refine ⟨⟨x,y, Units.mk0 b (rb.ne_zero hx), Units.mk0 c (rc.ne_zero hy),
    (mul_inv_cancel_left₀ (rb.ne_zero hx) _).symm,
    isUnit_iff_ne_zero.mpr ((rk' ..).ne_zero (mul_ne_zero hy hx))⟩, fun g i j => ?_⟩
  fin_cases i <;> fin_cases j
  · change Reduces (t.a g) (X.r g 0 0)
    rw [← s.a]
    exact ra g
  · change Reduces (c⁻¹ * t.k g y) (X.r g 0 1)
    have e := (rc.inv hy).mul (rk g y)
    rwa [mul_comm _ (X.r y 1 0), inv_mul_cancel_left₀ hy] at e
  · change Reduces (b⁻¹ * t.k x g) (X.r g 1 0)
    simpa only [inv_mul_cancel_left₀ hx] using (rb.inv hx).mul (rk x g)
  · change Reduces (t.d g) (X.r g 1 1)
    rw [← s.d]
    exact rd g

/-- A faithful Cayley-Hamilton action with scalar traces determines
a lift over Cp. -/
theorem lift {tr : Gℚ → Cp p} (cont : Continuous tr)
    (red : ∀ g, Reduces (tr g) (X.r.tr g))
    [Nontrivial A] [Algebra (Cp p) A]
    (r : Gℚ →* A)
    (ch : ∀ g, r g + algebraMap ℤ_[p] (Cp p) (cyc ℚ p g) • r g⁻¹ = tr g • (1 : A)) :
    ∃ ρ, X.Lift ρ ∧ ρ.tr = tr := by
  let t := shape X.two_unit tr
  obtain ⟨v,hv⟩ := cp_pivot X red
  let m : Model p t A := ⟨r, ch⟩
  have ha := (algebraMap (Cp p) A).injective
  have hi := injective_mat ha (m.embed v)
  have hcont : Continuous v.mat := by
    have : Continuous (shape X.two_unit tr).tr := cont
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Pivot.mat, Shape.k, Shape.a, Shape.d] <;> fun_prop
  let ρ : GRep Gℚ (Cp p) :=
    { toFun := v.mat
      continuous_toFun := hcont
      map_one' := hi (by rw [m.embed_mat, map_one, map_one])
      map_mul' := fun _ _ => hi (by rw [map_mul, m.embed_mat, m.embed_mat, m.embed_mat, map_mul]) }
  refine ⟨ρ, ⟨m.det v ha, hi ?_, hv⟩, funext (Model.mat_trace v)⟩
  change m.embed v (v.mat _) = _
  rw [m.embed_mat, m.embed_sign]

end Corner
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
