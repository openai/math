module

public import OAI.NumberTheory.BirchSwinnertonDyer.SurfaceCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSD.Common BSDSpec.P8.VII Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

namespace PairPt

def quad (s t : R) : R[X] := X ^ 2 - C s * X + C t
def lin (a b : R) : R[X] := C a * X + C b

variable (s t a b : R)

@[simp] theorem map_quad (f : R →+* S) : (quad s t).map f = quad (f s) (f t) := by
  simp [quad]
@[simp] theorem map_lin (f : R →+* S) : (lin a b).map f = lin (f a) (f b) := by
  simp [lin]

theorem quad_deg_le : (quad s t).natDegree ≤ 2 := by
  unfold quad; compute_degree!

@[simp] theorem quad_coeff_two : (quad s t).coeff 2 = 1 := by
  simp [quad, coeff_X_pow]
@[simp] theorem quad_coeff_one : (quad s t).coeff 1 = -s := by
  simp [quad, coeff_X_pow, coeff_C]
@[simp] theorem quad_coeff_zero : (quad s t).coeff 0 = t := by
  simp [quad]

theorem quad_monic : (quad s t).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (quad_deg_le _ _) (quad_coeff_two _ _)

theorem quad_deg [Nontrivial R] : (quad s t).natDegree = 2 :=
  natDegree_eq_of_le_of_coeff_ne_zero (quad_deg_le _ _) (by simp)

@[simp] theorem lin_coeff_one : (lin a b).coeff 1 = a := by
  simp [lin, coeff_C]
@[simp] theorem lin_coeff_zero : (lin a b).coeff 0 = b := by
  simp [lin]

theorem lin_degree : (lin a b).degree < 2 := by
  unfold lin; compute_degree!

theorem quad_eq {u : R[X]} (hd : u.natDegree ≤ 2) (hc : u.coeff 2 = 1) :
    quad (-u.coeff 1) (u.coeff 0) = u := by
  ext n
  rcases le_or_gt n 2 with h | h
  · interval_cases n <;> simp [hc]
  · rw [coeff_eq_zero_of_natDegree_lt ((quad_deg_le _ _).trans_lt h),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)]

theorem lin_eq {v : R[X]} (hd : v.degree < 2) :
    lin (v.coeff 1) (v.coeff 0) = v := by
  ext n
  rcases lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h' : 2 ≤ (n : WithBot ℕ) := by exact_mod_cast h
    rw [coeff_eq_zero_of_degree_lt ((lin_degree _ _).trans_le h'),
      coeff_eq_zero_of_degree_lt (hd.trans_le h')]

end PairPt

/-- Mumford pairs of degree 2, in coefficient coordinates. -/
@[ext] structure PairPt (R : Type) [CommRing R] where
  s : R
  t : R
  a : R
  b : R
  dvd : PairPt.quad s t ∣ quintic R - (PairPt.lin a b) ^ 2

namespace PairPt

variable (p : PairPt R)

def u : R[X] := quad p.s p.t
def v : R[X] := lin p.a p.b

theorem divides : p.u ∣ quintic R - p.v ^ 2 := p.dvd
theorem monic : p.u.Monic := quad_monic _ _
@[simp] theorem udeg [Nontrivial R] : p.u.natDegree = 2 := quad_deg _ _
theorem vdeg : p.v.degree < 2 := lin_degree _ _

theorem ext_uv {p q : PairPt R} (hu : p.u = q.u) (hv : p.v = q.v) : p = q := by
  ext
  · simpa [u] using congrArg (fun w => w.coeff 1) hu
  · simpa [u] using congrArg (fun w => w.coeff 0) hu
  · simpa [v] using congrArg (fun w => w.coeff 1) hv
  · simpa [v] using congrArg (fun w => w.coeff 0) hv

theorem exists_of {w z : R[X]} (hd : w.natDegree ≤ 2) (hc : w.coeff 2 = 1)
    (hv : z.degree < 2) (h : w ∣ quintic R - z ^ 2) :
    ∃ p : PairPt R, p.u = w ∧ p.v = z := by
  refine ⟨⟨-w.coeff 1, w.coeff 0, z.coeff 1, z.coeff 0, ?_⟩, quad_eq hd hc, lin_eq hv⟩
  rwa [quad_eq hd hc, lin_eq hv]

variable {K : Type} [Field K]

@[simps] def toMum (p : PairPt K) : Mum K where
  u := p.u
  v := p.v
  monic := p.monic
  udeg := p.udeg.le
  vdeg := by rw [degree_eq_natDegree p.monic.ne_zero, udeg]; exact p.vdeg
  dvd := p.divides

theorem toMum_injective : Function.Injective (toMum (K := K)) :=
  fun _ _ h => ext_uv (congrArg Mum.u h) (congrArg Mum.v h)

theorem exists_toMum {d : Mum K} (h : d.u.natDegree = 2) : ∃ p, toMum p = d := by
  have hc : d.u.coeff 2 = 1 := by rw [← h]; exact d.monic
  have hv : d.v.degree < 2 := by
    simpa [degree_eq_natDegree d.monic.ne_zero, h] using d.vdeg
  obtain ⟨p, hp, hp'⟩ := exists_of h.le hc hv d.dvd
  exact ⟨p, Mum.ext hp hp'⟩

@[simps] def map (i : R →+* S) (p : PairPt R) : PairPt S where
  s := i p.s
  t := i p.t
  a := i p.a
  b := i p.b
  dvd := by simpa using dvd_quintic_map p.dvd i

@[simp] theorem map_u (i : R →+* S) : (p.map i).u = p.u.map i := by simp [u]
@[simp] theorem map_v (i : R →+* S) : (p.map i).v = p.v.map i := by simp [v]

end PairPt

namespace PairSpace

open PairPt

local notation "X'" => MvPolynomial.X

variable (R)

abbrev P := MvPolynomial (Fin 4) R

def rem : Polynomial (P R) :=
  (quintic _ - (lin (X' 2) (X' 3)) ^ 2) %ₘ quad (X' 0) (X' 1)

def rel : Ideal (P R) := Ideal.span (Set.range (rem R).coeff)

abbrev Coord := P R ⧸ rel R

variable {R}

theorem kills (f : P R →+* S) :
    rel R ≤ RingHom.ker f ↔ quad (f (X' 0)) (f (X' 1)) ∣
      quintic _ - (lin (f (X' 2)) (f (X' 3))) ^ 2 := by
  have : rel R ≤ RingHom.ker f ↔ (rem R).map f = 0 := by
    simp [rel, Ideal.span_le, Set.range_subset_iff, Polynomial.ext_iff, coeff_map]
  rw [this, rem, map_modByMonic f (quad_monic ..), map_quad,
    modByMonic_eq_zero_iff_dvd (quad_monic ..)]
  simp

def universal (R : Type) [CommRing R] : PairPt (Coord R) where
  s := Ideal.Quotient.mk _ (X' 0)
  t := Ideal.Quotient.mk _ (X' 1)
  a := Ideal.Quotient.mk _ (X' 2)
  b := Ideal.Quotient.mk _ (X' 3)
  dvd := (kills _).mp (by simp)

theorem bijective (f : R →+* S) :
    Function.Bijective (fun i : {i : Coord R →+* S // i.comp (algebraMap R _) = f} =>
      (universal R).map i.val) := by
  constructor
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ h
    change (universal R).map i = (universal R).map j at h
    congr 1
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      exact DFunLike.congr_fun (hi.trans hj.symm) r
    · intro n
      fin_cases n
      · exact congrArg PairPt.s h
      · exact congrArg PairPt.t h
      · exact congrArg PairPt.a h
      · exact congrArg PairPt.b h
  · intro p
    let g : P R →+* S := MvPolynomial.eval₂Hom f ![p.s, p.t, p.a, p.b]
    have hg : rel R ≤ RingHom.ker g := by
      rw [kills]
      simpa [g] using p.dvd
    let i := Ideal.Quotient.lift (rel R) g fun _ hx => hg hx
    have hi : i.comp (algebraMap R _) = f := by
      ext r
      change i (Ideal.Quotient.mk _ (MvPolynomial.C r)) = _
      simp [i, g]
    refine ⟨⟨i, hi⟩, ?_⟩
    ext <;> simp [i, universal, g]

end PairSpace

open PairSpace in
/-- Space of Mumford pairs. -/
@[instance_reducible]
def pair (R : Type) [CommRing R] : Sch R where
  pt {S} _ _ := PairPt S
  map i _ := PairPt.map i
  representable := ⟨.affine (algebraMap R (Coord R))
    (fun f => (Equiv.ofBijective _ (bijective f)).symm) (by
      intro S T _ _ f g j h x
      let i := (Equiv.ofBijective _ (bijective f)).symm x
      have e := (Equiv.ofBijective _ (bijective f)).apply_symm_apply x
      exact congrArg Subtype.val (((Equiv.ofBijective _ (bijective g)).symm_apply_eq
        (y := ⟨_, ringHom_triangle i.property h⟩)).mpr (congrArg (PairPt.map j) e.symm)))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
