module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Hit.Sample
import Mathlib.NumberTheory.FLT.Polynomial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic

/-!
# A discriminant criterion for good mod-3 image

In the [switching family](Binary.lean) the discriminant is c Z⁵,
where c is a nonzero constant and Z is nonconstant, separable and
coprime to the coefficient A. Each zero has order five, so the
discriminant is not a polynomial cube. `Sharp.no_flex` also rules
out polynomial roots of the flex equation.

`Ready.specialize` uses [Hilbert specialization](../Hit/Sample.lean)
to keep both polynomials (the flex polynomial and X³ − Δ) free of
rational roots in the same fiber. This excludes both small-image
alternatives at 3. See [`Turn.switch`](Travel.lean) for the application
and its sources.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial

namespace BSD.Modular.Switch.Turn

variable {S R : Type} [CommRing S] [CommRing R]

def delta (A B : S) := -16*(4*A^3 + 27*B^2)
def flex (A B x : S) := 3*x^4 + 6*A*x^2 + 12*B*x - A^2

theorem map_delta (f : S →+* R) (A B : S) : f (delta A B) = delta (f A) (f B) := by
  simp [delta, map_ofNat]

theorem map_flex (f : S →+* R) (A B x : S) :
    f (flex A B x) = flex (f A) (f B) (f x) := by simp [flex, map_ofNat]

variable {K L : Type} [Field K] [Field L]

structure SharpAt (A B Z : K[X]) (c : K) : Prop where
  nc : c ≠ 0
  eqn : delta A B = C c * Z^5
  pos : 0 < Z.natDegree
  sep : IsCoprime Z (derivative Z)
  clean : IsCoprime Z A

def Sharp (A B : K[X]) : Prop := ∃ Z c, SharpAt A B Z c

variable {A B Z : K[X]} {c : K}

theorem Sharp.map (h : Sharp A B) (f : K →+* L) : Sharp (A.map f) (B.map f) := by
  obtain ⟨Z,c,H⟩ := h
  refine ⟨Z.map f, f c, (map_ne_zero f).mpr H.nc, ?_, by rw [natDegree_map]; exact H.pos,
    ?_, H.clean.map (mapRingHom f)⟩
  · change delta (mapRingHom f A) (mapRingHom f B) = _
    rw [← map_delta, H.eqn]
    simp
  · rw [derivative_map]
    exact H.sep.map (mapRingHom f)

namespace SharpAt

theorem mult_pow (z : K) (p : K[X]) (n : ℕ) :
    rootMultiplicity z (p^n) = n * rootMultiplicity z p := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hp : p = 0
    · simp [hp]
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, Nat.succ_mul]

variable (H : SharpAt A B Z c)
include H

theorem nz : Z ≠ 0 := ne_zero_of_natDegree_gt H.pos

theorem nd : delta A B ≠ 0 := by
  rw [H.eqn]
  exact mul_ne_zero (C_ne_zero.mpr H.nc) (pow_ne_zero _ H.nz)

theorem five {z : K} (hz : Z.eval z = 0) : rootMultiplicity z (delta A B) = 5 := by
  have h1 : rootMultiplicity z Z = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable H.sep z) ((rootMultiplicity_pos H.nz).mpr hz)
  rw [H.eqn, rootMultiplicity_mul (by rw [← H.eqn]; exact H.nd), mult_pow, h1, rootMultiplicity_C]

theorem root [IsAlgClosed K] : ∃ z, Z.eval z = 0 :=
  IsAlgClosed.exists_root _ (by rw [degree_eq_natDegree H.nz]; exact_mod_cast H.pos.ne')

variable [CharZero K] {x d h : K[X]}

theorem no_zero (hd : d = 3*x^2 + A) (hr : d^2 = 12*h*x)
    (he : delta A B = 8*d^3 - 432*h^2)
    (z : K) : h.eval z ≠ 0 := by
  intro hz
  have hd0 : d.eval z = 0 := by
    simpa [hz] using congrArg (eval z) hr
  have hz0 : Z.eval z = 0 := by
    rw [H.eqn] at he
    simpa [hd0, hz, H.nc] using congrArg (eval z) he
  have hx : x.eval z ≠ 0 := by
    intro hx
    rw [hd] at hd0
    have ha : A.eval z = 0 := by simpa [hx] using hd0
    simpa [hz0, ha] using H.clean.map (evalRingHom z)
  have he' : delta A B * x^2 = d^3 * (8*x^2-3*d) := by
    rw [he]
    linear_combination 3*(d^2+12*h*x)*hr
  have ne : delta A B * x^2 ≠ 0 := mul_ne_zero H.nd
    (pow_ne_zero _ (by rintro rfl; simp at hx))
  have := congrArg (rootMultiplicity z) he'
  rw [rootMultiplicity_mul ne, H.five hz0, mult_pow, rootMultiplicity_eq_zero hx,
    rootMultiplicity_mul (he' ▸ ne), mult_pow,
    rootMultiplicity_eq_zero (p := 8*x^2-3*d) (by simp [IsRoot, hd0, hx])] at this
  omega

theorem impossible [IsAlgClosed K] (hd : d = 3*x^2 + A) (hr : d^2 = 12*h*x)
    (he : delta A B = 8*d^3 - 432*h^2) : False := by
  have hn := H.no_zero hd hr he
  obtain ⟨z,hz⟩ := H.root
  obtain ⟨v,rfl⟩ : ∃ v, h = C v := by
    refine ⟨_, eq_C_of_degree_eq_zero ?_⟩
    by_contra hh
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hh
    exact hn _ ht
  have hv : v ≠ 0 := by simpa using hn z
  rw [H.eqn] at he
  have hd0 : d ≠ 0 := by
    intro hh
    have := congrArg (eval z) he.symm
    norm_num [hz, hh, hv] at this
  have hp : C c * Z^5 + C (432*v^2) * 1^3 + C (-8) * d^3 = 0 := by
    rw [he]
    simp only [map_mul, map_ofNat, map_pow, map_neg]
    ring
  exact H.pos.ne' (Polynomial.flt_catalan (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) H.nz one_ne_zero hd0 isCoprime_one_right H.nc
    (by simp [hv]) (by norm_num) hp).1

end SharpAt

theorem Sharp.no_cube [IsAlgClosed K] (h : Sharp A B) (x : K[X]) : x^3 ≠ delta A B := by
  obtain ⟨Z,c,H⟩ := h
  obtain ⟨z,hz⟩ := H.root
  intro e
  have := H.five hz
  rw [← e, SharpAt.mult_pow] at this
  omega

theorem Sharp.no_flex [CharZero K] [IsAlgClosed K] (h : Sharp A B) (x : K[X]) :
    flex A B x ≠ 0 := by
  obtain ⟨Z,c,H⟩ := h
  intro hf
  unfold flex at hf
  apply H.impossible (x := x) (h := x^3+A*x+B) rfl
  · linear_combination -hf
  · unfold delta
    linear_combination 72*(x^2+A)*hf

/-! Arithmetic specialization. -/

open Hit

def cubeTest (a b : ℚ[X]) : ℚ[X][X] := X^3 - C (delta a b)
def flexTest (a b : ℚ[X]) : ℚ[X][X] :=
  X^4 + (C (2*a)*X^2 + C (4*b)*X - C (C (1/3)*a^2))

variable {a b : ℚ[X]}

theorem cube_spec (f : ℚ →+* R) (t x : R) :
    (spec (cubeTest a b) f t).eval x =
      x^3 - delta (a.eval₂ f t) (b.eval₂ f t) := by
  simp [spec, cubeTest, delta]

theorem cube_deriv (f : ℚ →+* R) (t x : R) :
    (derivative (spec (cubeTest a b) f t)).eval x = 3*x^2 := by
  norm_num [spec, cubeTest]

theorem flex_spec (f : ℚ →+* R) (t x : R) :
    3*(spec (flexTest a b) f t).eval x = flex (a.eval₂ f t) (b.eval₂ f t) x := by
  have he : 3 * f (1/3) = 1 := by
    rw [← map_ofNat f, ← map_mul]
    norm_num
  simp [spec, flexTest, flex, -one_div]
  linear_combination -(a.eval₂ f t)^2*he

theorem flex_deriv (f : ℚ →+* R) (t x : R) :
    (derivative (spec (flexTest a b) f t)).eval x =
      4*(x^3+(a.eval₂ f t)*x+b.eval₂ f t) := by
  simp [spec, flexTest, derivative_pow]
  ring

structure Ready (a b : ℚ[X]) : Prop where
  ne : delta (a.eval 0) (b.eval 0) ≠ 0
  over : Sharp (a.map (algebraMap ℚ (AlgebraicClosure ℚ))) (b.map (algebraMap ℚ _))

namespace Ready

private theorem cz (f : ℚ →+* K) : CharZero K := by
  refine charZero_of_inj_zero fun n hn => ?_
  rw [← map_natCast f, map_eq_zero] at hn
  exact_mod_cast hn

theorem ne₂ (h : Ready a b) (f : ℚ →+* K) :
    delta (a.eval₂ f 0) (b.eval₂ f 0) ≠ 0 := by
  have := (map_ne_zero f).mpr h.ne
  rw [map_delta, ← eval₂_at_apply, ← eval₂_at_apply, map_zero] at this
  exact this

private theorem embed_aux {M : Type} [Field M] [Algebra M K] [IsAlgClosed K] :
    Nonempty (AlgebraicClosure M →+* K) :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure M →ₐ[M] K).toRingHom⟩

theorem sharp (h : Ready a b) [IsAlgClosed K] (f : ℚ →+* K) :
    Sharp (a.eval₂ (C.comp f) X) (b.eval₂ (C.comp f) X) := by
  let := cz f
  obtain ⟨g⟩ := embed_aux (M := ℚ) (K := K)
  have := h.over.map g
  rw [map_map, map_map,
    show g.comp _ = f from Subsingleton.elim _ _] at this
  exact this

theorem thin_cube (h : Ready a b) : Thin (cubeTest a b) where
  monic := monic_X_pow_sub (by compute_degree!)
  simple {k} _ f x := by
    let := cz f
    rw [cube_spec, cube_deriv]
    intro hx
    have nx : x ≠ 0 := by rintro rfl; exact h.ne₂ f (by simpa using hx)
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ nx)
  generic f x := by
    rw [cube_spec]
    exact sub_ne_zero.mpr ((h.sharp f).no_cube _)

theorem thin_flex (h : Ready a b) : Thin (flexTest a b) where
  monic := monic_X_pow_add (by compute_degree!)
  simple {k} _ f x hx := by
    rw [flex_deriv]
    have hx' : flex (a.eval₂ f 0) (b.eval₂ f 0) x = 0 := by rw [← flex_spec, hx, mul_zero]
    let := cz f
    splash [b.eval₂ f 0, a.eval₂ f 0, x] using [hx', h.ne₂ f]
  generic f x hx := by
    let := cz f
    apply (h.sharp f).no_flex x
    rw [← flex_spec, hx, mul_zero]

open Filter in
theorem specialize (h : Ready a b) :
    ∀ᶠ t in sample, ∀ x, x^3 ≠ delta (a.eval t) (b.eval t) ∧ flex (a.eval t) (b.eval t) x ≠ 0 := by
  filter_upwards [h.thin_cube.avoids, h.thin_flex.avoids] with t hc hf x
  constructor
  · specialize hc x
    rw [cube_spec] at hc
    exact sub_ne_zero.mp hc
  · change flex (a.eval₂ (RingHom.id _) t) (b.eval₂ (RingHom.id _) t) x ≠ 0
    rw [← flex_spec]
    exact mul_ne_zero (by norm_num) (hf x)

end Ready

end BSD.Modular.Switch.Turn

end OAI.NumberTheory.BirchSwinnertonDyer
