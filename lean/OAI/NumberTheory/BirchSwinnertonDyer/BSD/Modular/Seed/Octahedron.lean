module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.NumberTheory.Padics.Hensel

/-!
# The octahedral section

The seed will use a finite-image lift, not the elliptic curve lift.
We construct a section of reduction on GL₂ at 3, using matrices
that conjugate the three quaternion axes into each other up to sign.

Also: the half-weight ⟨−⟩^{1/2} on 3-adic units (extended by zero).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.Modular.Seed

abbrev R₃ := ℤ_[3]
abbrev k₃ := ZMod 3
abbrev mod₃ : R₃ →+* k₃ := PadicInt.toZMod

open PadicInt


theorem unit₃ {x : R₃} : IsUnit x ↔ mod₃ x ≠ 0 := by
  rw [Ne, ← RingHom.mem_ker, mod₃, ker_toZMod]
  exact (not_not (a := IsUnit x)).symm

theorem small₃ {x : R₃} : ‖x‖ < 1 ↔ mod₃ x = 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (PadicInt.norm_le_one _),
    Ne, ← PadicInt.isUnit_iff, unit₃, not_ne_iff]

open Polynomial in
theorem root₃ {x : R₃} (h : mod₃ x = 1) :
    ∃ y : R₃, y^2 = x ∧ mod₃ y = 1 := by
  let f : R₃[X] := X^2 - C x
  have h' : ‖aeval (1 : R₃) (derivative f)‖ = 1 := by
    rw [← PadicInt.isUnit_iff, unit₃]
    simp [f]
    decide
  obtain ⟨y, hy, hmod,_⟩ := hensels_lemma (F := f) (a := (1 : R₃)) (by
    rw [h',one_pow, small₃]
    simp [f,h])
  rw [h', small₃, map_sub,map_one,sub_eq_zero] at hmod
  refine ⟨y,?_,hmod⟩
  simpa [f,sub_eq_zero] using hy

private theorem cases₃ (x : k₃) : x = 0 ∨ x = 1 ∨ x = -1 := by
  revert x
  decide

def ω₃ : k₃ →*₀ R₃ where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    have h : (-1 : k₃) ≠ 1 := by decide
    rcases cases₃ x with rfl | rfl | rfl <;>
      rcases cases₃ y with rfl | rfl | rfl <;> simp [h]

@[simp] theorem ω₃_neg_one : ω₃ (-1) = -1 := rfl

@[simp] theorem mod₃_ω₃ (x) : mod₃ (ω₃ x) = x := by
  rcases cases₃ x with rfl | rfl | rfl <;> simp

theorem ω₃_sq {x} (hx : x ≠ 0) : (ω₃ x)^2 = 1 := by
  rcases (cases₃ x).resolve_left hx with rfl | rfl <;> simp

theorem square₃ {x : k₃} (hx : x ≠ 0) : x^2 = 1 := by
  rcases (cases₃ x).resolve_left hx with rfl | rfl <;> simp

theorem half_root (x : R₃) :
    ∃! y, y^2 = ω₃ (mod₃ x)*x ∧ mod₃ y = (mod₃ x)^2 := by
  by_cases hx : mod₃ x = 0
  · simp [hx]
    exact ⟨0,⟨rfl,map_zero _⟩,fun _ h => h.1⟩
  rw [square₃ hx]
  obtain ⟨y,h,hy⟩ := root₃ (x := ω₃ (mod₃ x)*x) (by
    rw [map_mul,mod₃_ω₃,← sq,square₃ hx])
  refine ⟨y,⟨h,hy⟩,?_⟩
  rintro z ⟨e,hz⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans h.symm) with rfl | rfl
  · rfl
  · rw [map_neg,hy] at hz
    exact False.elim ((by decide : (-1 : k₃) ≠ 1) hz)

def half : R₃ →*₀ R₃ where
  toFun x := (half_root x).exists.choose
  map_zero' := (half_root _).unique (half_root _).exists.choose_spec (by simp)
  map_one' := (half_root _).unique (half_root _).exists.choose_spec (by simp)
  map_mul' x y := (half_root _).unique (half_root _).exists.choose_spec (by
    rw [mul_pow, map_mul,map_mul,map_mul,
      (half_root x).exists.choose_spec.1,(half_root y).exists.choose_spec.1,
      (half_root x).exists.choose_spec.2,(half_root y).exists.choose_spec.2]
    constructor <;> ring)

theorem half_sq (x) : (half x)^2 = ω₃ (mod₃ x)*x :=
  (half_root x).exists.choose_spec.1

theorem mod₃_half (x) : mod₃ (half x) = (mod₃ x)^2 :=
  (half_root x).exists.choose_spec.2

theorem half_zero {x} (h : mod₃ x = 0) : half x = 0 := by
  simpa [h] using half_sq x

theorem half_dvd (x y) : x - y ∣ half x - half y := by
  by_cases e : mod₃ x = mod₃ y
  · by_cases hy : mod₃ y = 0
    · simp [half_zero (e.trans hy), half_zero hy]
    have hu : IsUnit (half x + half y) := by
      rw [unit₃, map_add, mod₃_half, mod₃_half,e,square₃ hy]
      decide
    rw [← hu.dvd_mul_left, ← sq_sub_sq, half_sq, half_sq, e, ← mul_sub]
    exact dvd_mul_left _ _
  exact (unit₃.mpr (by rwa [map_sub,sub_ne_zero])).dvd

theorem continuous_half : Continuous half := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  obtain ⟨u,h⟩ := half_dvd x y
  rw [dist_eq_norm_sub, dist_eq_norm_sub,h,norm_mul,NNReal.coe_one,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

theorem half_congr (n) {x y} (h : toZModPow n x = toZModPow n y) :
    toZModPow n (half x) = toZModPow n (half y) := by
  obtain ⟨u,e⟩ := half_dvd x y
  rw [← sub_eq_zero, ← map_sub,e,map_mul,map_sub,h,sub_self,zero_mul]

end BSD.Modular.Seed
end

namespace BSD.Modular.Seed
open Matrix

namespace Octahedron

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

abbrev red : Mat R₃ →+* Mat k₃ := mod₃.mapMatrix

def a : R₃ := half (-2)

theorem a_sq : a^2 = -2 := by
  rw [a,half_sq,map_neg,map_ofNat,show (-2:k₃) = 1 by decide,map_one,one_mul]

theorem a_mod : mod₃ a = 1 := by
  rw [a,mod₃_half,map_neg,map_ofNat]
  decide

def I : Mat R₃ := !![0,-a; a,0]
def J : Mat R₃ := !![1,1; 1,-1]
def K : Mat R₃ := !![1,-1; -1,-1]

def Axis (g : Mat R₃) : Prop :=
  g = I ∨ g = J ∨ g = K ∨ g = -I ∨ g = -J ∨ g = -K

theorem Axis.neg {g} (h : Axis g) : Axis (-g) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Axis]

structure Good (g : Mat R₃) : Prop where
  det : g.det^2 = 1
  perm (x) : Axis x → ∃ y, Axis y ∧ g*x = y*g


variable {g h : Mat R₃}

theorem Good.one : Good 1 := ⟨by simp, fun x hx => ⟨x,hx,by simp⟩⟩

theorem Good.mul (hg : Good g) (hh : Good h) : Good (g*h) := by
  refine ⟨by rw [det_mul,mul_pow,hg.det,hh.det,one_mul],fun x hx => ?_⟩
  obtain ⟨y,hy,e⟩ := hh.perm x hx
  obtain ⟨z,hz,f⟩ := hg.perm y hy
  exact ⟨z,hz, by rw [mul_assoc,e,← mul_assoc,f,mul_assoc]⟩

theorem signed_one {x} (hx : x^2 = 1) : x = ω₃ (mod₃ x) := by
  rcases sq_eq_one_iff.mp hx with rfl | rfl <;> simp

theorem Good.sign (hg : Good g) : g.det = ω₃ (red g).det :=
  (signed_one hg.det).trans (congrArg _ (mod₃.map_det g))

theorem axis_unique {x y} (hx : x=J ∨ x=K) (hy : Axis y) (e : red x = red y) : x=y := by
  have h : (mod₃ (x 0 0), mod₃ (x 0 1)) = (mod₃ (y 0 0), mod₃ (y 0 1)) :=
    congrArg (fun m : Mat k₃ => (m 0 0,m 0 1)) e
  rcases hx with rfl | rfl <;>
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
  all_goals simp [I,J,K,show (1:k₃) ≠ -1 by decide, show (-1:k₃) ≠ 1 by decide] at h

theorem centralizer (hj : g*J = J*g) (hk : g*K = K*g) :
    g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 = g 1 1 := by
  have h := congrArg (fun m => (m 0 0, m 0 1)) hj
  have h' := congrArg (fun m => m 0 1) hk
  simp [mul_apply, Fin.sum_univ_two,J,K] at h h'
  grind

theorem Good.kernel (hg : Good g) (e : red g = 1) : g = 1 := by
  have comm (x) (hx : x=J ∨ x=K) : g*x = x*g := by
    obtain ⟨y,hy,eq⟩ := hg.perm x (by rcases hx with rfl|rfl <;> simp [Axis])
    have h := congrArg red eq
    rw [map_mul,map_mul,e,one_mul,mul_one] at h
    exact eq.trans (by rw [axis_unique hx hy h])
  obtain ⟨b,c,d⟩ := centralizer (comm J (.inl rfl)) (comm K (.inr rfl))
  have h := hg.sign
  rw [e,det_one,map_one,det_fin_two,b,d,zero_mul,sub_zero,← sq] at h
  have f : mod₃ (g 1 1) = 1 := congrArg (fun m : Mat k₃ => m 1 1) e
  have a : g 1 1 = 1 := (signed_one h).trans (by rw [f,map_one])
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b,c,d,a]

theorem good_of {i j k} (hd : g.det^2=1)
    (hi : Axis i) (hj : Axis j) (hk : Axis k)
    (ei : g*I=i*g) (ej : g*J=j*g) (ek : g*K=k*g) : Good g := by
  refine ⟨hd,fun x hx => ?_⟩
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨i,hi,ei⟩
  · exact ⟨j,hj,ej⟩
  · exact ⟨k,hk,ek⟩
  · exact ⟨_,hi.neg,by rw [mul_neg,neg_mul,ei]⟩
  · exact ⟨_,hj.neg,by rw [mul_neg,neg_mul,ej]⟩
  · exact ⟨_,hk.neg,by rw [mul_neg,neg_mul,ek]⟩

def Lift (x) := ∃ g, Good g ∧ red g = x

theorem Lift.one : Lift 1 := ⟨1,Good.one,map_one _⟩

theorem Lift.mul {x y} (hx : Lift x) (hy : Lift y) : Lift (x*y) := by
  rcases hx with ⟨g,hg,rfl⟩
  rcases hy with ⟨h,hh,rfl⟩
  exact ⟨_,hg.mul hh,map_mul _ _ _⟩

theorem red_two (u v w z) :
    red !![u,v; w,z] = !![mod₃ u,mod₃ v; mod₃ w,mod₃ z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl


theorem neg_two (u v w z : R₃) : -!![u,v; w,z] = !![-u,-v; -w,-z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem lift_swap : Lift !![0,1;1,0] := by
  refine ⟨!![0,1;1,0], ?_, by rw [red_two]; simp⟩
  apply good_of (i := -I) (j := -K) (k := -J) (by simp)
    (by simp [Axis]) (by simp [Axis]) (by simp [Axis]) <;>
    simp [I,J,K]

theorem good_D : Good !![1,0;0,-1] := by
  apply good_of (i := -I) (j := K) (k := J) (by simp)
    (by simp [Axis]) (by simp [Axis]) (by simp [Axis]) <;>
    simp [I,J,K]

theorem red_D : red !![1,0;0,-1] = !![1,0;0,-1] := by
  rw [red_two]
  simp

theorem lift_D : Lift !![1,0;0,-1] := ⟨_,good_D,red_D⟩

private theorem mat_congr {u v w z u' v' w' z' : R₃}
    (h₁:u=u') (h₂:v=v') (h₃:w=w') (h₄:z=z') :
    !![u,v; w,z] = !![u',v'; w',z'] := by rw [h₁,h₂,h₃,h₄]

/-- A lift of the upper transvection. -/
def T (b : R₃) := !![-b,b*(a+1); b*(a-1),-b]

theorem good_T {b} (hb : 2*b=1) : Good (T b) := by
  have det : (T b).det = 1 := by
    rw [T,det_fin_two_of]
    grind [a_sq]
  apply good_of (i := J) (j := -K) (k := -I)
    (by rw [det,one_pow]) (by simp [Axis]) (by simp [Axis]) (by simp [Axis]) <;>
    simp only [I,J,K,T,neg_two,mul_fin_two] <;>
    apply mat_congr <;> grind [a_sq]

theorem lift_T : Lift !![1,1;0,1] := by
  have : IsUnit (2:R₃) := unit₃.mpr (by rw [map_ofNat]; decide)
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp this
  have bm : mod₃ b = -1 := by
    have h := congrArg mod₃ hb
    rwa [map_mul,map_ofNat,map_one,show (2:k₃) = -1 by decide,neg_one_mul,
      neg_eq_iff_eq_neg] at h
  refine ⟨_,good_T hb,?_⟩
  rw [T,red_two]
  simp [bm,a_mod]
  decide

theorem upper (x) : Lift !![1,x;0,1] := by
  rcases cases₃ x with rfl | rfl | rfl
  · simpa [one_fin_two] using Lift.one
  · exact lift_T
  convert lift_T.mul lift_T using 1
  rw [mul_fin_two]
  simp
  decide

theorem lower (x) : Lift !![1,0;x,1] := by
  have h := (lift_swap.mul (upper x)).mul lift_swap
  rw [mul_fin_two,mul_fin_two] at h
  simpa using h

theorem diag (x y) (hx : x ≠ 0) (hy : y ≠ 0) : Lift !![x,0;0,y] := by
  have h z (hz : z ≠ 0) : Lift !![1,0;0,z] := by
    rcases (cases₃ z).resolve_left hz with rfl | rfl
    · simpa [one_fin_two] using Lift.one
    exact lift_D
  have g := ((lift_swap.mul (h x hx)).mul lift_swap).mul (h y hy)
  rw [mul_fin_two,mul_fin_two,mul_fin_two] at g
  simpa using g

theorem lifting (x : GL (Fin 2) k₃) : Lift (x : Mat k₃) := by
  refine diagonal_transvection_induction_of_det_ne_zero Lift _ x.det_ne_zero ?_ ?_
    (fun _ _ _ _ => Lift.mul)
  · intro d hd
    rw [det_diagonal,Fin.prod_univ_two,mul_ne_zero_iff] at hd
    convert diag _ _ hd.1 hd.2 using 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨i,j,h,c⟩
    change Lift (transvection i j c)
    fin_cases i <;> fin_cases j <;> try exact absurd rfl h
    · convert upper c using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [transvection]
    · convert lower c using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [transvection]

theorem unique (x : GL (Fin 2) k₃) :
    ∃! g, Good g ∧ red g = (x : Mat k₃) := by
  obtain ⟨g,hg,eg⟩ := lifting x
  refine ⟨g,⟨hg,eg⟩,?_⟩
  rintro h ⟨hh,eh⟩
  obtain ⟨k,hk,ek⟩ := lifting x⁻¹
  have hk1 : h*k = 1 := (hh.mul hk).kernel (by rw [map_mul,eh,ek]; simp)
  have hk2 : k*g = 1 := (hk.mul hg).kernel (by rw [map_mul,eg,ek]; simp)
  rw [← one_mul g, ← hk1, mul_assoc, hk2, mul_one]

end Octahedron

open Octahedron

public section

/-- The octahedral section. -/
def octahedral : GL (Fin 2) k₃ →* GL (Fin 2) R₃ :=
  MonoidHom.toHomUnits
  { toFun := fun x => (lifting x).choose
    map_one' := (unique _).unique (lifting _).choose_spec ⟨Good.one,map_one _⟩
    map_mul' := fun x y => (unique _).unique (lifting _).choose_spec
      ⟨(lifting x).choose_spec.1.mul (lifting y).choose_spec.1, by
        rw [map_mul,(lifting x).choose_spec.2,(lifting y).choose_spec.2]; rfl⟩ }

theorem mod₃_octahedral (x) :
    GeneralLinearGroup.map mod₃ (octahedral x) = x :=
  Units.ext (lifting x).choose_spec.2

theorem det_octahedral (x) :
    ((octahedral x).val).det = ω₃ x.val.det := by
  have h := (lifting x).choose_spec.1.sign
  rw [(lifting x).choose_spec.2] at h
  exact h

theorem octahedral_diag {x : GL (Fin 2) k₃} (hx : x.val = !![1,0;0,-1]) :
    (octahedral x).val = !![1,0;0,-1] :=
  (unique _).unique (lifting x).choose_spec ⟨good_D,red_D.trans hx.symm⟩

end
end BSD.Modular.Seed

end OAI.NumberTheory.BirchSwinnertonDyer
