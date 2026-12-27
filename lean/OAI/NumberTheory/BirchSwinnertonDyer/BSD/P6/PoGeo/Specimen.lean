module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Homogenize
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open MvPolynomial

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {d : ℕ}

/-- Degree of the branch polynomial. -/
def branchDegree (d : ℕ) : ℕ := (d+1)+(d+1)

theorem branchDegree_pos (d : ℕ) : 0 < branchDegree d := by unfold branchDegree; omega

/-- CY double cover input polynomial. The use of Poly ensures strict base change. -/
@[ext]
structure Specimen (d : ℕ) (R : Type) [CommRing R] where
  q : Poly (Fin d) R
  deg_le : q.degree ≤ branchDegree d

namespace Specimen

@[instance_reducible]
def bc (p : Specimen d R) (f : R →+* S) : Specimen d S :=
  ⟨p.q.bc f, (Poly.degree_bc_le _ _).trans p.deg_le⟩

@[simp]
theorem bc_q (p : Specimen d R) (f : R →+* S) : (p.bc f).q = p.q.bc f := rfl

@[simp]
theorem bc_id (p : Specimen d R) : p.bc (.id R) = p := rfl

@[simp]
theorem bc_bc (p : Specimen d R) (f : R →+* S) (g : S →+* T) :
    (p.bc f).bc g = p.bc (g.comp f) := rfl

theorem bc_inj {f : R →+* S} (hf : Function.Injective f)
    {p p' : Specimen d R} (h : p.bc f = p'.bc f) : p = p' :=
  Specimen.ext (Poly.bc_inj hf (congrArg Specimen.q h))

def Q (p : Specimen d R) : MvPolynomial (Fin (d+1)) R :=
  raise 0 (branchDegree d) p.q.val

theorem homog (p : Specimen d R) : p.Q.IsHomogeneous (branchDegree d) :=
  raise_homog _ p.deg_le

theorem bc_Q (p : Specimen d R) (f : R →+* S) :
    (p.bc f).Q = MvPolynomial.map f p.Q := by simp [Q, raise_map]

def chart (p : Specimen d R) (i : Fin (d+1)) : MvPolynomial (Fin d) R :=
  lower i p.Q

@[simp]
theorem chart_zero (p : Specimen d R) : p.chart 0 = p.q.val := lower_raise ..

theorem Q_inj {p p' : Specimen d R} (h : p.Q = p'.Q) : p = p' := by
  apply Specimen.ext
  rw [← Poly.val_inj, ← chart_zero, ← chart_zero, chart, chart, h]

theorem bc_chart (p : Specimen d R) (f : R →+* S) (i : Fin (d+1)) :
    (p.bc f).chart i = MvPolynomial.map f (p.chart i) := by
  rw [chart, chart, bc_Q, lower_map]

theorem eval_chart (p : Specimen d R) (i : Fin (d+1)) (x : Fin d → R) :
    eval x (p.chart i) = eval (i.insertNth 1 x) p.Q := eval_lower ..

@[simp]
theorem eval_Q_cons (p : Specimen d R) (x : Fin d → R) :
    eval (Fin.cons 1 x) p.Q = eval x p.q.val := by
  rw [← chart_zero, eval_chart, Fin.insertNth_zero]
  rfl

/-- Good polynomial in every fiber (and base ring a Q-algebra). -/
structure Good (p : Specimen d R) : Prop where
  charZero {k : Type} [Field k] (f : R →+* k) : CharZero k
  grad {k : Type} [Field k] (f : R →+* k) (x : Fin (d+1) → k) :
    (∀ i, eval x (pderiv i (p.bc f).Q) = 0) → x = 0

theorem Good.bc {p : Specimen d R} (hp : p.Good) (f : R →+* S) :
    (p.bc f).Good where
  charZero g := hp.charZero (g.comp f)
  grad g x := hp.grad (g.comp f) x

def ofHomog (q : MvPolynomial (Fin (d+1)) R) (hq : q.IsHomogeneous (branchDegree d)) :
    Specimen d R where
  q := Poly.of (lower 0 q)
  deg_le := by
    rw [Poly.degree, Poly.val_of]
    exact (lower_degree_le _ _).trans hq.totalDegree_le

@[simp] theorem ofHomog_Q (q : MvPolynomial (Fin (d+1)) R)
    (hq : q.IsHomogeneous (branchDegree d)) :
    (ofHomog q hq).Q = q := by
  unfold Q
  change raise _ _ (Poly.of _).val = _
  rw [Poly.val_of, raise_lower _ hq]

end Specimen

/-- Signs of the split Fermat polynomial, including positive homogenizer. -/
def fermatSign (R : Type) [CommRing R] (i : Fin (d+1)) : R :=
  if i.val ≤ d / 2 then 1 else -1

def fermat (d : ℕ) (R : Type) [CommRing R] : Specimen d R :=
  Specimen.ofHomog
    (∑ i, C (fermatSign R i) * X i ^ branchDegree d)
    (by
      rw [← mem_homogeneousSubmodule]
      exact Submodule.sum_mem _ fun _ _ => isHomogeneous_C_mul_X_pow ..)

theorem fermat_Q : (fermat d R).Q =
    ∑ i, C (fermatSign R i) * X i ^ branchDegree d := by rw [fermat, Specimen.ofHomog_Q]

theorem fermat_q : (fermat d R).q.val =
    1 + ∑ i : Fin d, C (fermatSign R i.succ) * X i ^ branchDegree d := by
  rw [← Specimen.chart_zero, Specimen.chart, fermat_Q,
    Fin.sum_univ_succAbove _ 0]
  simp only [map_add, map_mul, map_pow, map_sum, lower_X_self, lower_X_succ, lower_C]
  simp [fermatSign]

@[simp]
theorem map_fermatSign (f : R →+* S) (i : Fin (d+1)) :
    f (fermatSign R i) = fermatSign S i := by unfold fermatSign; split <;> simp

@[simp]
theorem bc_fermat (d : ℕ) (f : R →+* S) : (fermat d R).bc f = fermat d S := by
  apply Specimen.Q_inj
  simp [Specimen.bc_Q, fermat_Q]

/-- Special cusp root input, degree strictly below $d+1$. -/
@[ext]
structure BaseLeaf (d : ℕ) (R : Type) [CommRing R] where
  g : Poly (Fin d) R
  deg_le : g.degree ≤ d

namespace BaseLeaf

@[instance_reducible]
def bc (b : BaseLeaf d R) (f : R →+* S) : BaseLeaf d S :=
  ⟨b.g.bc f, (Poly.degree_bc_le _ _).trans b.deg_le⟩

@[simp]
theorem bc_g (b : BaseLeaf d R) (f : R →+* S) : (b.bc f).g = b.g.bc f := rfl

@[simp]
theorem bc_id (b : BaseLeaf d R) : b.bc (.id R) = b := rfl

@[simp]
theorem bc_bc (b : BaseLeaf d R) (f : R →+* S) (h : S →+* T) :
    (b.bc f).bc h = b.bc (h.comp f) := rfl

theorem descend (b : BaseLeaf d S) {f : R →+* S} (hf : Function.Injective f)
    (h : ∀ x ∈ b.g.coefficients, x ∈ Set.range f) :
    ∃ c : BaseLeaf d R, c.bc f = b := by
  obtain ⟨g, hg⟩ := b.g.descend hf h
  have hd : g.degree ≤ d := by rw [← Poly.degree_bc g hf, hg]; exact b.deg_le
  exact ⟨⟨g, hd⟩, BaseLeaf.ext hg⟩

def G (b : BaseLeaf d R) : MvPolynomial (Fin (d+1)) R :=
  raise 0 (d+1) b.g.val

theorem homog (b : BaseLeaf d R) : b.G.IsHomogeneous (d+1) :=
  raise_homog _ (b.deg_le.trans (Nat.le_succ _))

theorem G_factor (b : BaseLeaf d R) : b.G = raise 0 d b.g.val * X 0 :=
  raise_succ _ b.deg_le

theorem bc_G (b : BaseLeaf d R) (f : R →+* S) :
    (b.bc f).G = MvPolynomial.map f b.G := by simp [G, raise_map]

@[simp] theorem lower_G (b : BaseLeaf d R) : lower 0 b.G = b.g.val := lower_raise ..

@[simp]
theorem eval_G_cons (b : BaseLeaf d R) (x : Fin d → R) :
    eval (Fin.cons 1 x) b.G = eval x b.g.val := by
  rw [← lower_G, eval_lower, Fin.insertNth_zero]
  rfl

def square (b : BaseLeaf d R) : Specimen d R :=
  Specimen.ofHomog (b.G * b.G) (b.homog.mul b.homog)

theorem square_Q (b : BaseLeaf d R) : b.square.Q = b.G ^ 2 := by
  rw [square, Specimen.ofHomog_Q, pow_two]

@[simp]
theorem square_q (b : BaseLeaf d R) : b.square.q.val = b.g.val ^ 2 := by
  rw [← Specimen.chart_zero, Specimen.chart, square_Q, map_pow, lower_G]

@[simp]
theorem bc_square (b : BaseLeaf d R) (f : R →+* S) : b.square.bc f = (b.bc f).square := by
  apply Specimen.Q_inj
  rw [Specimen.bc_Q, square_Q, square_Q, bc_G, map_pow]

end BaseLeaf

open scoped Polynomial

/-- CY family with polynomial coefficients and smooth auxiliary fiber at z=1. -/
@[ext]
structure Blueprint (d : ℕ) (R : Type) [CommRing R] extends Specimen d R[X] where
  at_one : toSpecimen.bc (Polynomial.evalRingHom 1) = fermat d R

namespace Blueprint

/-- Base change in R (not strict). -/
def bc (b : Blueprint d R) (f : R →+* S) : Blueprint d S where
  toSpecimen := b.toSpecimen.bc (Polynomial.mapRingHom f)
  at_one := by
    have : (Polynomial.evalRingHom 1).comp (Polynomial.mapRingHom f)
        = f.comp (Polynomial.evalRingHom 1) := by ext <;> simp
    rw [Specimen.bc_bc, this, ← Specimen.bc_bc, b.at_one, bc_fermat]

@[simp] theorem bc_toSpecimen (b : Blueprint d R) (f : R →+* S) :
    (b.bc f).toSpecimen = b.toSpecimen.bc (Polynomial.mapRingHom f) := rfl

def atZero (b : Blueprint d R) : Specimen d R :=
  b.toSpecimen.bc (Polynomial.evalRingHom 0)

@[simp] theorem bc_atZero (b : Blueprint d R) (f : R →+* S) :
    (b.bc f).atZero = b.atZero.bc f := by
  rw [atZero, bc_toSpecimen, atZero, Specimen.bc_bc, Specimen.bc_bc]
  congr 1
  ext <;> simp

end Blueprint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
