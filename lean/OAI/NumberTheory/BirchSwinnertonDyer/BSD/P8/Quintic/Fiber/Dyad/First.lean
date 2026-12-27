module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Dyad.Model
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! # The leading term of formal trace -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Dyad
open Common CategoryTheory Cubic IsLocalRing
open scoped LocalIntAlgebra

open QuadraticAlgebra

variable {A : Type} [CommRing A] [Algebra O A]
variable {B : Type} [CommRing B] [Algebra O B]

namespace QA
variable {a b : A}

def push (f : A →ₐ[O] B) (c d : B) (hc : f a = c) (hd : f b = d) :
    QuadraticAlgebra A a b →ₐ[O] QuadraticAlgebra B c d where
  toFun z := ⟨f z.re, f z.im⟩
  map_add' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [hc, hd]
  commutes' y := by
    change (⟨f (algebraMap O A y), f 0⟩ : QuadraticAlgebra B c d) =
      ⟨algebraMap O B y, 0⟩
    rw [f.commutes, map_zero]

def ev (r : A) (h : r*r = a+b*r) : QuadraticAlgebra A a b →ₐ[O] A :=
  (QuadraticAlgebra.lift ⟨r, by simpa using h⟩).restrictScalars O

lemma eval (r : A) (h : r*r = a+b*r) (z) :
    ev r h z = z.re + z.im*r := by
  change z.re • (1 : A) + _ = _
  simp

omit [Algebra O A] in
lemma isLocal [IsLocalRing A] (ha : a ∈ maximalIdeal A) (hb : b ∈ maximalIdeal A) :
    IsLocalRing (QuadraticAlgebra A a b) := by
  have h (x : QuadraticAlgebra A a b) :
      x ∈ nonunits _ ↔ residue A x.re = 0 := by
    change ¬ IsUnit x ↔ _
    rw [isUnit_iff_norm_isUnit, ← residue_ne_zero_iff_isUnit, not_not, norm_def]
    simp [(residue_eq_zero_iff _).mpr ha, (residue_eq_zero_iff _).mpr hb]
  exact .of_nonunits_add fun x y hx hy => (h _).mpr (by
    simp [(h x).mp hx, (h y).mp hy])

lemma finite [Module.Finite O A] : Module.Finite O (QuadraticAlgebra A a b) :=
  .trans A _

end QA

variable [IsLocalRing A] [Module.Finite O A]

omit [Algebra O A] [Module.Finite O A] in
lemma quo {c : A} (h : c ∈ maximalIdeal A) :
    IsLocalRing (A ⧸ Ideal.span {c}) := by
  have : Nontrivial (A ⧸ Ideal.span {c}) := Ideal.Quotient.nontrivial_iff.mpr
    (fun e => h ((Ideal.span_singleton_eq_top).mp e))
  exact .of_surjective' _ Ideal.Quotient.mk_surjective

/-- The square-zero mixed term vanishes. Test over A[ε]; the sum of points with
parameters t and ε has parameter z. Setting t to zero shows ε−z ∈ (t). -/
lemma Param.add_null {t d : A} {p q} (hp : Param t p) (hq : Param d q)
    (hd : d*d = 0) (htd : t*d = 0) :
    Param (t+d) (p+q) := by
  let D := QuadraticAlgebra A 0 0
  have : IsLocalRing D := QA.isLocal (Ideal.zero_mem _) (Ideal.zero_mem _)
  have : Module.Finite O D := QA.finite
  let i := IsScalarTower.toAlgHom O A D
  have hx := hp.map i
  obtain ⟨y, hy⟩ := form (ω : D) (by rw [sq, omega_mul_omega_eq_mk]; exact dvd_zero _)
  obtain ⟨z, hz⟩ := hx.add hy
  let r := Ideal.Quotient.mkₐ O (Ideal.span {i t})
  have : IsLocalRing (D ⧸ Ideal.span {i t}) := quo hx.1
  have hzε : i t ∣ z-ω := by
    have h := hx.map r
    have : r (i t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [this] at h
    have k := hz.map r
    rw [map_add, h.determines Param.zero, zero_add] at k
    have kk : r (z-ω) = 0 := by rw [map_sub, k.unique (hy.map r), sub_self]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp kk)
  obtain ⟨c, hc⟩ := (algebraMap_dvd_iff.mp hzε).2
  change z.im - 1 = t*c at hc
  have val (a : A) (ha : a*a=0) {q} (hq : Param a q) :
      Param (z.re + z.im*a) (p+q) := by
    let φ : D →ₐ[O] A := QA.ev a (by simp [ha])
    have u := hx.map φ
    have v := hy.map φ
    rw [show φ (i t) = t by
      rw [QA.eval]
      change t + 0*a = t
      ring] at u
    rw [show φ ω = a by rw [QA.eval]; simp] at v
    have h := hz.map φ
    rwa [map_add, u.determines hp, v.determines hq, QA.eval] at h
  have h := val 0 (mul_zero _) Param.zero
  rw [add_zero, mul_zero, add_zero] at h
  rw [show t+d = z.re+z.im*d by rw [hp.unique h]; linear_combination -d*hc - c*htd]
  exact val d hd hq

lemma Param.trace_null {t d : A} {p q} (hp : Param t p) (hq : Param (-t + d) q)
    (ht : t^3 = 0) (hd : d*d = 0) (htd : t*d = 0) :
    Param d (p+q) := by
  obtain ⟨r, hr⟩ := form d (by rw [sq, hd]; exact dvd_zero _)
  have h := (hp.neg ht).add_null hr hd (by rw [neg_mul, htd, neg_zero])
  rwa [hq.determines h, add_neg_cancel_left]

abbrev L (A : Type) [CommRing A] := QuadraticAlgebra A 10 2

instance : IsLocalRing (L A) :=
  QA.isLocal (by rw [show (10:A) = 2*5 by ring]; exact (maximalIdeal A).mul_mem_right _ two_mem)
    two_mem

instance : Module.Finite O (L A) := QA.finite

section
omit [IsLocalRing A] [Module.Finite O A]

def σ : L A →ₐ[O] L A where
  toFun := star
  map_add' := star_add
  map_zero' := star_zero _
  map_one' := star_one _
  map_mul' _ _ := star_mul' _ _
  commutes' x := by
    change star (⟨algebraMap O A x, 0⟩ : L A) = ⟨algebraMap O A x, 0⟩
    ext <;> simp

def jump (a : A) : L A := ⟨0, a⟩

omit [Algebra O A] in
lemma sq_jump (a : A) : jump a ^ 2 = 2 * ⟨5*a^2, a^2⟩ := by
  ext <;> simp [jump, sq] <;> ring

abbrev j : A →ₐ[O] L A := IsScalarTower.toAlgHom ..

lemma fold (a : A) : σ (jump a) = -jump a + j (2*a) := by
  change star (jump a) = -jump a + ⟨2*a, 0⟩
  ext <;> simp [jump]

lemma flip_jump (a : A) : σ (σ (jump a)) = jump a := star_star _

end

/-- Reduction modulo 2π. -/
lemma trace_first (a : A) {p q z}
    (hp : Param (jump a) p)
    (hq : Param (σ (jump a)) q)
    (hz : Param z (p+q)) :
    4 ∣ z.re - 2*a := by
  let w : L A := ⟨0, 2⟩
  have hw : w ∈ maximalIdeal (L A) := by
    have : w = 2*ω := by ext <;> simp [w]
    exact this ▸ (maximalIdeal (L A)).mul_mem_right _ two_mem
  have : IsLocalRing (L A ⧸ Ideal.span {w}) := quo hw
  let f := Ideal.Quotient.mkₐ O (Ideal.span {w})
  have mod (x) (hx : w ∣ x) : f x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
  rw [fold] at hq
  have h := hq.map f
  rw [map_add, map_neg] at h
  have ht : f (jump a)^3 = 0 := by
    rw [← map_pow, pow_succ, sq_jump]
    apply mod
    refine ⟨⟨5*a^3, a^3⟩, ?_⟩
    ext <;> simp [jump, w] <;> ring
  have hd : f (j (2*a)) * f (j (2*a)) = 0 := by
    have : IsUnit (5 : L A) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      rw [show (5 : L A) = 1+2*2 by ring]
      simp [(residue_eq_zero_iff _).mpr two_mem]
    apply (this.map f).mul_right_inj.mp
    rw [mul_zero, ← map_mul, ← map_mul]
    apply mod
    refine ⟨⟨-2*a^2, a^2⟩, ?_⟩
    change 5 * (⟨2*a, 0⟩ * (⟨2*a, 0⟩ : L A)) = _
    ext <;> simp [w] <;> ring
  have htd : f (jump a)*f (j (2*a)) = 0 := by
    rw [← map_mul]
    apply mod
    refine ⟨⟨a^2, 0⟩, ?_⟩
    change jump a * ⟨2*a, 0⟩ = _
    ext <;> simp [w, jump]
    ring
  have h₁ := hz.map f
  rw [map_add] at h₁
  have e : f (z-j (2*a)) = 0 := by
    rw [map_sub, h₁.unique ((hp.map f).trace_null h ht hd htd), sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)
  change 4 ∣ (z-j (2*a)).re
  exact ⟨5*c.im, by rw [hc]; simp [w]; ring⟩

/-- The higher-order correction quartered: trace of the point of parameter
πa has parameter 2a+4b. -/
def Ripple (a b : A) :=
  ∃ p, Param (jump a) p ∧ Param (j (2*a+4*b)) (p+E.mapPts σ p)

lemma ripple (reg : IsLeftRegular (2:A)) (a : A) : ∃ b, Ripple a b := by
  obtain ⟨p, hp⟩ := form (jump a) ⟨_, sq_jump a⟩
  have hq := hp.map σ
  obtain ⟨z, hz⟩ := hp.add hq
  have hqp := hq.map σ
  rw [flip_jump] at hqp
  have h := hz.map σ
  rw [map_add, hqp.determines hp, add_comm] at h
  have e : -z.im = z.im := congrArg im (h.unique hz)
  have ei : z.im = 0 := reg (by linear_combination -e)
  obtain ⟨b, hb⟩ := trace_first a hp hq hz
  have ej : j (2*a+4*b) = z := by
    ext
    · change 2*a+4*b = _; linear_combination -hb
    · exact ei.symm
  exact ⟨b, p, hp, ej.symm ▸ hz⟩

lemma Ripple.unique (reg : IsLeftRegular (2:A)) {a b c : A}
    (h : Ripple a b) (k : Ripple a c) : b = c := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨q, hq, k⟩ := k
  rw [hp.determines hq] at h
  have e : 2*a+4*b = 2*a+4*c := congrArg re (h.unique k)
  exact reg (reg (by linear_combination e))

lemma Ripple.map [IsLocalRing B] [Module.Finite O B] {a b : A}
    (f : A →ₐ[O] B) (h : Ripple a b) : Ripple (f a) (f b) := by
  let g : L A →ₐ[O] L B := QA.push f _ _ (map_ofNat ..) (map_ofNat ..)
  have jump' : g (jump a) = jump (f a) := by
    change (⟨f 0, f a⟩ : L B) = _
    rw [map_zero]; rfl
  have j' (x) : g (j x) = j (f x) := by
    change (⟨f x, f 0⟩ : L B) = _
    rw [map_zero]; rfl
  obtain ⟨p, hp, h⟩ := h
  have hp' := hp.map g
  rw [jump'] at hp'
  have hq := (hp.map σ).map g
  rw [fold, map_add, map_neg, jump', j', map_mul, map_ofNat, ← fold] at hq
  have e := h.map g
  rw [j', map_add, map_mul, map_mul, map_ofNat, map_ofNat, map_add (E.mapPts g), hq.determines (hp'.map σ)] at e
  exact ⟨_, hp', e⟩

/-- It is integral-Lipschitz: test over A with a root of Z(Z−(x−y)). -/
lemma Ripple.contract (reg : IsLeftRegular (2:A)) {x y b c : A}
    (h : Ripple x b) (k : Ripple y c) :
    x-y ∣ b-c := by
  by_cases hd : IsUnit (x-y)
  · exact hd.dvd
  let D := QuadraticAlgebra A 0 (x-y)
  have : IsLocalRing D := QA.isLocal (Ideal.zero_mem _) hd
  have : Module.Finite O D := QA.finite
  have r : IsLeftRegular (2:D) := by
    intro u v e
    change 2*u = 2*v at e
    have er := congrArg re e
    have ei := congrArg im e
    simp [D] at er ei
    exact QuadraticAlgebra.ext (reg er) (reg ei)
  obtain ⟨z, hz⟩ := ripple r ⟨y, 1⟩
  have hx := hz.map (QA.ev (x-y) (by ring))
  have hy := hz.map (QA.ev 0 (by ring))
  rw [QA.eval, QA.eval] at hx hy
  simp at hx hy
  rw [h.unique reg hx, k.unique reg hy]
  exact ⟨z.im, by ring⟩

/-- Trace catches every formal parameter divisible by two, by
successive approximation. -/
lemma formal_trace (reg : IsLeftRegular (2:A)) (x : A) :
    ∃ p : E.pts (L A), Param (j (2*x)) (p+E.mapPts σ p) := by
  choose err h using ripple reg
  obtain ⟨a, ha⟩ := fixed (fun t => x - 2*err t) (by
    intro t u
    obtain ⟨d, e⟩ := (h t).contract reg (h u)
    exact ⟨-d, by linear_combination -2*e⟩)
  obtain ⟨p, -, hp⟩ := h a
  rw [show 2*x = 2*a+4*err a by linear_combination 2*ha]
  exact ⟨p, hp⟩

theorem trace_surjective [Finite (ResidueField A)] (reg : IsLeftRegular (2:A))
    (ur : Ideal.span {(2 : A)} = maximalIdeal A) (p : E.pts A) :
    ∃ z : E.pts (L A), z+E.mapPts σ z = E.mapPts j p := by
  obtain ⟨q, e⟩ := half_mod p
  obtain ⟨t, ht⟩ := Param.of_red e
  obtain ⟨x, rfl⟩ : 2 ∣ t := Ideal.mem_span_singleton.mp (ur.symm ▸ ht.1)
  obtain ⟨r, hr⟩ := formal_trace reg x
  have hj : σ.comp j = (j : A →ₐ[O] L A) := AlgHom.ext fun a => by
    change star (⟨a, 0⟩ : L A) = ⟨a, 0⟩
    ext <;> simp
  refine ⟨r+E.mapPts j q, ?_⟩
  rw [map_add, GS.mapPts_mapPts, hj, add_add_add_comm, hr.determines (ht.map j),
    map_sub, map_add, sub_add_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Dyad
