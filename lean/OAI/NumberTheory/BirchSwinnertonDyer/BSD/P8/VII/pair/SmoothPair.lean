module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Pair

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.pair

open BSD.Common BSDSpec.P8.VII AlgebraicGeometry Polynomial PairPt

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem universal (R : Type) [CommRing R] :
    Sch.Univ (X := pair R) (a := algebraMap R _) (PairSpace.universal R) :=
  Sch.univ_iff.mpr fun _ => PairSpace.bijective _

instance : (pair R).Aff := (universal R).aff

instance : LocallyOfFiniteType (pair R).scheme.hom := lft (universal R)

/-! ### Infinitesimal lift -/

theorem bezout [Healthy T] {u v w : T[X]} (h : quintic T - v ^ 2 = u * w) :
    ∃ a b c, w * a + 2 * v * b + u * c = 1 := by
  have := Healthy.map (C : T →+* T[X])
  obtain ⟨d, hd⟩ := (Healthy.two (R := T[X])).exists_left_inv
  obtain ⟨p, q, hp⟩ := Healthy.separable T
  rw [sub_eq_iff_eq_add.mp h, map_add, derivative_mul, derivative_pow] at hp
  norm_num [map_ofNat] at hp
  refine ⟨q * derivative u, d * p * v + q * derivative v, p * w + q * derivative w, ?_⟩
  linear_combination hp + p * v ^ 2 * hd

variable {i : S →+* T} (hs : Function.Surjective i) (h : RingHom.ker i ^ 2 = ⊥)

include h in
theorem square_zero {p q : S[X]} (hp : p.map i = 0) (hq : q.map i = 0) :
    p * q = 0 := by
  ext n
  rw [coeff_mul, coeff_zero]
  rw [sq] at h
  simp only [Polynomial.ext_iff, coeff_map, coeff_zero] at hp hq
  exact Finset.sum_eq_zero fun _ _ => h.le (Ideal.mul_mem_mul (hp _) (hq _))

theorem remainder [Nontrivial S] {p u : S[X]} (hp : p.map i = 0) (hu : u.Monic) :
    ∃ r q, r.map i = 0 ∧ q.map i = 0 ∧ r.degree < u.degree ∧ r + u * q = p :=
  ⟨_, _, by simp [map_modByMonic _ hu, hp],
    by simp [map_divByMonic _ hu, hp], degree_modByMonic_lt _ hu, modByMonic_add_div ..⟩

include hs h

/-- Given lifts of `u, v, w` with `f = v^2 + u*w` modulo the square-zero ideal,
correct `u` and `v` to make the divisibility hold. -/
theorem correct [Healthy T] [Nontrivial S] {u v w : S[X]} (hu : u.Monic)
    (hw : quintic T - (v.map i) ^ 2 = (u.map i) * (w.map i)) :
    ∃ r t, r.map i = 0 ∧ t.map i = 0 ∧ r.degree < u.degree ∧ t.degree < u.degree ∧
      u + r ∣ quintic S - (v + t) ^ 2 := by
  let e := quintic S - v ^ 2 - u * w
  have he : e.map i = 0 := by simp [e, hw]
  obtain ⟨a, b, c, hab⟩ := bezout hw
  obtain ⟨a, rfl⟩ := Polynomial.map_surjective i hs a
  obtain ⟨b, rfl⟩ := Polynomial.map_surjective i hs b
  obtain ⟨c, rfl⟩ := Polynomial.map_surjective i hs c
  have bz : e * (1 - (w * a + 2 * v * b + u * c)) = 0 :=
    square_zero h he (by simp [hab])
  obtain ⟨r, p, hr, hp, dr, rp⟩ := remainder (show (e * a).map i = 0 by simp [he]) hu
  obtain ⟨t, q, ht, hq, dt, tq⟩ := remainder (show (e * b).map i = 0 by simp [he]) hu
  let z := e * c + w * p + 2 * v * q
  have hz : z.map i = 0 := by simp [z, he, hp, hq]
  have hz' : w * r + 2 * v * t + u * z = e := by
    unfold z
    linear_combination w * rp + 2 * v * tq - bz
  refine ⟨r, t, hr, ht, dr, dt, w + z, ?_⟩
  unfold e at hz'
  linear_combination -hz' - square_zero h ht ht - square_zero h hr hz

theorem lift [Healthy T] [Nontrivial S] (x : PairPt T) :
    ∃ y, PairPt.map i y = x := by
  obtain ⟨s, hs'⟩ := hs x.s
  obtain ⟨t, ht⟩ := hs x.t
  obtain ⟨a, ha⟩ := hs x.a
  obtain ⟨b, hb⟩ := hs x.b
  have qu : (quad s t).map i = x.u := by rw [map_quad, hs', ht]; rfl
  have lv : (lin a b).map i = x.v := by rw [map_lin, ha, hb]; rfl
  obtain ⟨w, hw⟩ := x.divides
  obtain ⟨w, rfl⟩ := Polynomial.map_surjective i hs w
  rw [← qu, ← lv] at hw
  obtain ⟨r, z, hr, hz, dr, dz, dvd⟩ := correct hs h (quad_monic ..) hw
  have dq : (quad s t).degree = 2 := by
    simp [degree_eq_natDegree (quad_monic ..).ne_zero, quad_deg]
  rw [dq] at dr dz
  have d : (quad s t + r).natDegree ≤ 2 := by
    apply natDegree_le_of_degree_le
    exact (degree_add_le ..).trans (max_le dq.le dr.le)
  have c : (quad s t + r).coeff 2 = 1 := by
    rw [coeff_add, quad_coeff_two, coeff_eq_zero_of_degree_lt dr, add_zero]
  obtain ⟨y, u, v⟩ := exists_of d c
    ((degree_add_le ..).trans_lt (max_lt (lin_degree ..) dz)) dvd
  exact ⟨y, ext_uv (by rw [map_u, u, Polynomial.map_add, hr, add_zero, qu])
    (by rw [map_v, v, Polynomial.map_add, hz, add_zero, lv])⟩

omit hs h

instance [Healthy R] [IsNoetherianRing R] : Smooth (pair R).scheme.hom := by
  apply smooth_of_lifts
  intro S T _ _ _ _ f i _ hs h p
  have := Healthy.map (i.comp f)
  exact lift hs h p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.pair
