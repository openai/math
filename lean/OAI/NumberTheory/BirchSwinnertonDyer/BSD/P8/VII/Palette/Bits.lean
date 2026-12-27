module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Palette.Cartwheel

/-! # Dyadic bits -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Palette
open BSDSpec.P8.VII P6.Star.Two
open Polynomial IsLocalRing

local notation "k" => ZMod 2

section

variable {F : Type} [Field F]

def act (u : Sq F) : k →+ Sq F :=
  letI : Module k (Sq F) := AddCommGroup.zmodModule Sq.two_nsmul
  (smulAddHom k (Sq F)).flip u

lemma act_apply (u : Sq F) (i : k) : act u i = i.val • u := by
  let : Module k (Sq F) := AddCommGroup.zmodModule Sq.two_nsmul
  change i • u = _
  rw [← Nat.cast_smul_eq_nsmul k, ZMod.natCast_zmod_val]

/-- Independence of three square classes. -/
def Triple (a b c : Sq F) : Prop :=
  ∀ i j l, act a i + act b j + act c l = 0 → i = 0 ∧ j = 0 ∧ l = 0

end

section

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

/-- Relation on (local unit square class, dyadic bit). -/
private def Bit (ξ : Sq F) (x : LocalRes F) : Prop :=
  ∃ u r : LocalInt F, (u : F) ≠ 0 ∧ ξ = sc (u : F) ∧
    u ^ 31 = 1 + 2 * r ∧ x = residue _ r

variable (h2 : (2 : LocalRes F) = 0)

private lemma Bit.zero : Bit 0 (0 : LocalRes F) :=
  ⟨1,0,one_ne_zero,sc_one.symm,by simp,(map_zero _).symm⟩

include h2

private lemma Bit.add {ξ η : Sq F} {x y : LocalRes F}
    (h : Bit ξ x) (g : Bit η y) : Bit (ξ + η) (x + y) := by
  obtain ⟨u,r,hu,rfl,p,rfl⟩ := h
  obtain ⟨v,s,hv,rfl,q,rfl⟩ := g
  refine ⟨u*v,r+s+2*r*s,mul_ne_zero hu hv,(sc_mul hu hv).symm,?_,?_⟩
  · rw [mul_pow,p,q]; ring
  · simp only [map_add,map_mul,map_ofNat,h2,zero_mul,add_zero]

private lemma Bit.smul {ξ : Sq F} {x : LocalRes F} (h : Bit ξ x)
    (n : ℕ) : Bit (n • ξ) (n • x) := by
  induction n with
  | zero => simp only [zero_smul]; exact Bit.zero
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact ih.add h2 h

private lemma Bit.eq_zero (hm : maximalIdeal (LocalInt F) = Ideal.span {2})
    {x : LocalRes F} (h : Bit 0 x) : x = 0 := by
  obtain ⟨u,r,-,e,p,rfl⟩ := h
  obtain ⟨s,rfl⟩ : IsSquare u := by
    obtain ⟨z,hz⟩ := (sc_eq_zero _).mp e.symm
    have g : ‖z‖ ≤ 1 := by
      have f : ‖z‖ * ‖z‖ ≤ 1 := by rw [← norm_mul, ← hz]; exact u.property
      nlinarith
    exact ⟨⟨z,g⟩,Subtype.ext hz⟩

  rw [mul_pow] at p
  generalize s ^ 31 = y at p
  have g : (2 : LocalInt F) ∣ y - 1 := by
    rw [← Ideal.mem_span_singleton, ← hm, ← residue_eq_zero_iff]
    apply sq_eq_zero_iff.mp
    rw [← map_pow, sub_sq, pow_two y, p]
    simp only [one_pow, mul_one, map_add, map_one, map_sub, map_mul, map_ofNat,h2,
      zero_mul, add_zero, sub_zero, one_add_one_eq_two]
  obtain ⟨t,ht⟩ := g
  rw [sub_eq_iff_eq_add.mp ht] at p
  have hr : r = 2 * (t+t^2) := by
    apply mul_left_cancel₀ (two_ne_zero' (LocalInt F))
    linear_combination -p
  rw [hr,map_mul,map_ofNat,h2,zero_mul]

private def four (F : Type) [NontriviallyNormedField F] [LocalFld F] :=
  Ideal.Quotient.mk (Ideal.span ({4} : Set (LocalInt F)))

private lemma of_four {u r : LocalInt F}
    (h : four F (u^31) = four F (1+2*r)) : Bit (sc (u : F)) (residue _ r) := by
  rw [four,Ideal.Quotient.eq,Ideal.mem_span_singleton] at h
  obtain ⟨a,ha⟩ := h
  have p : u ^ 31 = 1 + 2 * (r + 2 * a) := by linear_combination ha
  refine ⟨u,r + 2 * a,?_,rfl,p,?_⟩
  · intro g
    have : u = 0 := Subtype.ext g
    exact zero_ne_one (α := LocalRes F) (by
      have q := congrArg (residue _) p
      rwa [this, zero_pow (by decide), map_zero, map_add, map_mul,
        map_ofNat,h2,zero_mul,add_zero,map_one] at q)
  · rw [map_add,map_mul,map_ofNat,h2,zero_mul,add_zero]

end

/-- The three rows of the dyadic table, computed at once in any mod-4 ring. -/
lemma table {R : Type} [CommRing R] (h4 : (4 : R) = 0)
    (x : R) (hx : (quintic R).eval x = 0) :
    (-x)^31 = 1+2*(x+x^2) ∧
    (1+x)^31 = 1+2*(1+x+x^2+x^3) ∧
    (-3-x)^31 = 1+2*(x^2+x^4) := by
  simp [quintic] at hx
  refine ⟨?_,?_,?_⟩ <;> grind

private lemma push {R S : Type} [CommRing R] [CommRing S] {x : R}
    (hx : (quintic R).eval x = 0) (f : R →+* S) :
    (quintic S).eval (f x) = 0 := by
  rw [← quintic_map f, eval_map_apply, hx,map_zero]


private lemma independent {L : Type} [Field L] [CharP L 2]
    {t : L} (ht : (quintic L).eval t = 0) (i j l : k)
    (h : i.val • (t+t^2) + j.val • (1+t+t^2+t^3) + l.val • (t^2+t^4) = 0) :
    i = 0 ∧ j = 0 ∧ l = 0 := by
  let : Algebra k L := (ZMod.castHom (dvd_refl 2) L).toAlgebra
  have ht' : quintic k = minpoly k t :=
    minpoly.eq_of_irreducible_of_monic quintic_mod_two
      (by rw [← eval_map_algebraMap, quintic_map,ht]) (quintic_monic _)
  let p := C i * (X+X^2) + C j * (1+X+X^2+X^3) + C l * (X^2+X^4)
  have g : p = 0 := by
    by_contra ne
    have d : quintic k ∣ p := by
      rw [ht']
      apply minpoly.dvd
      simp only [← Nat.cast_smul_eq_nsmul k, ZMod.natCast_zmod_val, Algebra.smul_def] at h
      simpa [p] using h
    have e := degree_le_of_dvd d ne
    rw [quintic_degree] at e
    have : p.degree ≤ 4 := by unfold p; compute_degree!
    exact (by decide : ¬ (5 : WithBot ℕ) ≤ 4) (e.trans this)
  have a := congrArg (·.coeff 0) g
  have b := congrArg (·.coeff 1) g
  have c := congrArg (·.coeff 4) g
  norm_num [p, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one] at a b c
  exact ⟨by rwa [a,add_zero] at b,a,c⟩

private lemma dyadic {F : Type} [NontriviallyNormedField F] [LocalFld F] [CharP (LocalRes F) 2]
    (hm : maximalIdeal (LocalInt F) = Ideal.span {2})
    (x : LocalInt F) (hx : (quintic _).eval x = 0) :
    Triple (sc (-(x:F))) (sc (1+(x:F))) (sc (-3-(x:F))) := by
  have h2 : (2 : LocalRes F) = 0 := by exact_mod_cast CharP.cast_eq_zero (LocalRes F) 2
  obtain ⟨a,b,c⟩ := table (by
    rw [← map_ofNat (four F) 4, four, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _) _ (push hx (four F))
  have A := of_four h2 (u := -x) (r := x+x^2) (by simpa [map_ofNat] using a)
  have B := of_four h2 (u := 1+x) (r := 1+x+x^2+x^3) (by simpa [map_ofNat] using b)
  have C := of_four h2 (u := -3-x) (r := x^2+x^4) (by simpa [map_ofNat] using c)
  intro i j l h
  have D := ((A.smul h2 i.val).add h2 (B.smul h2 j.val)).add h2 (C.smul h2 l.val)
  rw [← act_apply, ← act_apply, ← act_apply] at D
  erw [h] at D
  apply independent (push hx (residue _))
  simpa using D.eq_zero h2 hm

open NumberField
variable {K : Type} [Field K] [NumberField K] [Places K] {θ : 𝓞 K}

lemma spectrum (P : Palette K θ) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Algebra ℚ F) (_ : ℚ_[2] →ₐ[ℚ] F)
      (j : K →ₐ[ℚ] F), Triple (sc (-j θ)) (sc (1+j θ)) (sc (-3-j θ)) := by
  obtain ⟨v,hv⟩ := FPlace.equivPrime.surjective
    ⟨_, (Ideal.span_singleton_prime P.two.ne_zero).mpr P.two,
      Ideal.span_singleton_eq_bot.not.mpr P.two.ne_zero⟩
  have he : v.asIdeal = Ideal.span {2} := congrArg _ hv
  have hp : v.p = ⟨2,Nat.prime_two⟩ := by
    refine Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.prop Nat.prime_two).mp ?_)
    rw [← v.natCast_mem, he, Nat.cast_ofNat]
    exact Ideal.mem_span_singleton_self _
  have hh (p : Nat.Primes) (h : v.p = p) : Nonempty (ℚ_[p] →ₐ[ℚ] v.Completion) := by
    subst h; exact ⟨IsScalarTower.toAlgHom _ _ _⟩
  obtain ⟨i⟩ := hh _ hp
  refine ⟨v.Completion,inferInstance,inferInstance,inferInstance,i,IsScalarTower.toAlgHom _ _ _,?_⟩
  have hm : maximalIdeal (LocalInt v.Completion) = Ideal.span {2} := by
    rw [← v.map_asIdeal, he, Ideal.map_span, Set.image_singleton, map_ofNat]
  have : CharP (LocalRes v.Completion) 2 := by
    rw [CharP.charP_iff_prime_eq_zero Nat.prime_two, ← map_natCast (residue _),
      Nat.cast_ofNat, residue_eq_zero_iff, hm]
    exact Ideal.mem_span_singleton_self _
  have eq : (IsScalarTower.toAlgHom ℚ K v.Completion) θ = v.intMap θ := rfl
  rw [eq]
  exact dyadic hm _ (push P.root v.intMap)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Palette
