module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag.Graph

/-!
# Spectral control
-/

@[expose] public noncomputable section

/-!
## A spectral lemma using Laurent coefficients
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

namespace BSD.P4.Disk.Zigzag

variable {R : Type} [CommRing R]

open AddMonoidAlgebra

/-- A ring of completed Laurent series with constant-coefficient functional. -/
private lemma laurent (z : R) [IsAdicComplete (Ideal.span {z}) R] :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (Y : S) (s : S →+ R),
      f z ∈ (⊥ : Ideal S).jacobson ∧ IsUnit Y ∧
      (∀ a x, s (f a * x) = a * s x) ∧
      s 1 = 1 ∧ ∀ n : ℕ, s (Y^(n+1)) = 0 := by
  let C : R →+* AddMonoidAlgebra R ℤ := singleZeroRingHom
  let t : AddMonoidAlgebra R ℤ →+ R :=
    ⟨⟨fun x => x.coeff 0, rfl⟩, fun _ _ => rfl⟩
  have mul (a) (x) : t (C a * x) = a * t x := coeff_single_zero_mul ..
  obtain ⟨S, _, g, hg⟩ := finish (Ideal.span {C z}) (Submodule.fg_span_singleton _)
  rw [Ideal.map_span, Set.image_singleton] at hg
  have := hg.complete
  have ht : Respects (Ideal.span {C z}) (Ideal.span {z}) t := by
    intro n x y h
    rw [smod_one_pow, ← map_pow] at h
    obtain ⟨b, h⟩ := h
    rw [smod_one_pow, ← map_sub, h, mul]
    exact dvd_mul_right ..
  obtain ⟨s, hs, e⟩ := hg.add_extend ht
  refine ⟨S, _, g.comp C, g (single 1 1), s, IsAdicComplete.le_jacobson_bot
    (Ideal.span {g (C z)}) (Ideal.mem_span_singleton_self _), ?_, ?_, ?_, ?_⟩
  · exact IsUnit.map g (isUnit_iff_exists_inv.mpr ⟨single (-1) 1, by
      rw [single_mul_single, add_neg_cancel, mul_one]; rfl⟩)
  · intro a x
    refine hg.ext (K := Ideal.span {z}) (g := fun y => s (g (C a)*y)) (h := fun y => a*s y)
      (fun n _ _ h => hs _ ((SModEq.refl _).mul h))
      (fun _ _ _ h => (SModEq.refl _).mul (hs _ h)) ?_ x
    intro b
    rw [← map_mul, e, mul, e]
  · rw [← map_one g, e]
    exact Finsupp.single_eq_same
  · intro n
    rw [← map_pow, single_pow, e]
    exact Finsupp.single_eq_of_ne (by simp; omega)

theorem circles (z : R) [IsAdicComplete (Ideal.span {z}) R] (c d : R) (hz : z ∣ c)
    (apart : ∀ {T : Type} [CommRing T] [IsDomain T] (g : R →+* T),
      Centre (g z) → ¬ Associated (g c) (g d))
    {B : Type} [CommRing B] [IsDomain B] (q : R →+* B) (ne : q z ≠ 0) (eq : q d = 0) :
    ∃ s : R, q s ≠ 0 ∧ ∀ n : ℕ, z^n ∣ d^n * s := by
  obtain ⟨S, _, f, Y, t, j, u, mul, o, pos⟩ := laurent z
  have rad : f z ∈ (Ideal.span {f c * Y - f d}).radical := by
    by_contra h
    obtain ⟨T, _, _, g, hg, ctr⟩ := centre j _ h
    have e : g (f c * Y - f d) = 0 := hg (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_mul, sub_eq_zero] at e
    exact apart (g.comp f) ctr ⟨(u.map g).unit, e⟩
  obtain ⟨k, hk⟩ := rad
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hk
  rw [← map_pow] at hb
  let h (n : ℕ) := t (b * Y^n)
  have step (n) : z^k * t (Y^n) = c * h (n+1) - d * h n := by
    unfold h
    rw [← mul, hb, ← mul, ← mul, ← map_sub, pow_succ]
    congr 1; ring
  refine ⟨h 1, ?_, fun n => ?_⟩
  · intro e
    have a := congrArg q (step 0)
    rw [pow_zero, o, mul_one, map_pow, map_sub, map_mul, map_mul, eq, e, mul_zero, zero_mul,
      sub_zero] at a
    exact pow_ne_zero _ ne a
  · refine (pow_dvd_pow_of_dvd hz n).trans ⟨h (n+1), ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      have a := step (n+1)
      rw [pos, mul_zero, eq_comm, sub_eq_zero] at a
      rw [pow_succ', mul_assoc, ih, mul_left_comm, ← a, pow_succ, mul_assoc]

end BSD.P4.Disk.Zigzag

end

/-!
## Marking pairs have spectral control
-/

section

open BSD.Common BSD.Common.Hodge

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes}

private lemma z_pos (p : Nat.Primes) : 0 < ‖pFlat p‖ := by
  have : Tilt.v (pFlat p).val < ⊤ := by rw [v_pFlat]; exact WithTop.one_lt_top
  exact norm_pos_iff.mpr fun h => (valp_lt_top p).mp this (congrArg Subtype.val h)

private lemma z_lt (p : Nat.Primes) : ‖pFlat p‖ < 1 := by
  have : Tilt.v (1 : Tilt p) < Tilt.v (pFlat p).val := by simp [v_pFlat]
  have := (valp_lt_valp_iff p).mp this
  rwa [norm_one] at this

private lemma next (d : TiltInt p) (h : ‖d‖ < ‖pFlat p‖) :
    ∃ c : TiltInt p, ‖d‖ < ‖c‖ ∧ ‖c‖ < ‖pFlat p‖ := by
  obtain ⟨b, rfl⟩ := LocalInt.dvd_iff.mpr h.le
  rw [norm_mul] at h ⊢
  obtain ⟨t, ht⟩ := (iterateFrobeniusEquiv _ p 1).surjective b
  rw [iterateFrobeniusEquiv_def, pow_one] at ht
  subst b
  rw [norm_pow] at h ⊢
  by_cases hz : t = 0
  · refine ⟨pFlat p * pFlat p, ?_, ?_⟩
    · rw [hz, norm_zero, zero_pow p.2.ne_zero, mul_zero, norm_mul]
      exact mul_pos (z_pos p) (z_pos p)
    · rw [norm_mul]
      exact mul_lt_of_lt_one_right (z_pos p) (z_lt p)
  have lt : ‖t‖ < 1 := by
    refine lt_of_le_of_ne (LocalInt.norm_le_one t) ?_
    intro e
    rw [e, one_pow, mul_one] at h
    exact lt_irrefl _ h
  have pw : ‖t‖^p.val < ‖t‖ := by
    simpa using pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hz) lt p.2.one_lt
  refine ⟨pFlat p * t, ?_⟩
  rw [norm_mul]
  exact ⟨mul_lt_mul_of_pos_left pw (z_pos p), mul_lt_of_lt_one_right (z_pos p) lt⟩

private lemma gap (a : TiltInt p) (g : Gp p) :
    ∃ c : TiltInt p, ‖c‖ < ‖pFlat p‖ ∧ ∀ k : Gp p, ‖c‖ ≠ ‖k • a - g • a‖ := by
  let f (k : Gp p) := k • a - g • a
  have hc : Continuous f := (continuous_id.smul continuous_const).sub continuous_const
  have cp : IsCompact {k | ‖f k‖ < ‖pFlat p‖} := by
    simpa [Metric.ball] using
      ((IsUltrametricDist.isClosed_ball 0 ‖pFlat p‖).preimage hc).isCompact
  obtain ⟨k, hk, m⟩ := cp.exists_isMaxOn
    ⟨g, by simpa [f] using z_pos p⟩ hc.norm.continuousOn
  obtain ⟨c, lt, b⟩ := next _ hk
  refine ⟨c, b, fun l (e : ‖c‖ = ‖f l‖) => ?_⟩
  rw [e] at b lt
  exact lt.not_ge (m b)

variable {R : Type} [CommRing R]

private lemma map_div (hp : (p : R) = 0) (x : AInf p →+* R)
    {a b : AInf p} (le : ‖AInf.red a‖ ≤ ‖AInf.red b‖) : x b ∣ x a := by
  rw [modp_te hp x b, modp_te hp x a]
  exact map_dvd _ (map_dvd _ (LocalInt.dvd_iff.mpr le))

private lemma map_refl [IsDomain R] (hp : (p : R) = 0) {x : AInf p →+* R}
    (ctr : Centre (x (AInf.z p))) {a b : AInf p} (h : x a ∣ x b) :
    ‖AInf.red b‖ ≤ ‖AInf.red a‖ := by
  by_contra! lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_of_le_of_lt (norm_nonneg _) lt) (z_lt p)
  have ne : x b ≠ 0 := by
    have d : x b ∣ x (AInf.z p ^ n) := map_div hp x
      (by rw [map_pow, AInf.red_z, norm_pow]; exact hn.le)
    rw [map_pow] at d
    exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ ctr.ne) d
  obtain ⟨t, et⟩ := LocalInt.dvd_iff.mpr lt.le
  rw [et, norm_mul] at lt
  have ht : ‖t‖ < 1 := lt_of_le_of_ne (LocalInt.norm_le_one t) (fun e => by
    rw [e, mul_one] at lt; exact lt_irrefl _ lt)
  rw [modp_te hp x a, et, map_mul, map_mul, ← modp_te hp x b] at h
  obtain ⟨r, er⟩ := h
  have u : IsUnit (x (AInf.teich t)) := isUnit_iff_exists_inv.mpr
    ⟨r, mul_left_cancel₀ ne (by rw [← mul_assoc, ← er, mul_one])⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (z_pos p) ht
  apply jac_nonunit ctr.jac
  apply isUnit_of_dvd_one
  exact (map_div hp x (a := AInf.teich t ^ m) (by
    rw [map_pow, AInf.red_teich, AInf.red_z, norm_pow]; exact hm.le)).trans
      (by rw [map_pow]; exact (u.pow m).dvd)

variable {B : Type} [CommRing B] [IsDomain B]

theorem spectral (hp : (p : R) = 0) (x y : AInf p →+* R)
    (tie : Associated (WittVector.map x (eqn p)) (WittVector.map y (eqn p)))
    [IsAdicComplete (Ideal.span {x (AInf.z p)}) R]
    (q : R →+* B) (cq : Centre (q (x (AInf.z p)))) :
    ∃ g : Gp p, ∀ a, ∃ s, q s ≠ 0 ∧
      ∀ n : ℕ, x (AInf.z p)^n ∣ (y a - x (g • a))^n * s := by
  have pb : (p : B) = 0 := by simpa using congrArg q hp
  obtain ⟨g, hg⟩ := graph pb (q.comp x) (q.comp y) (tie.map (WittVector.map q)) cq
  refine ⟨g, fun a => ?_⟩
  obtain ⟨c, hc, apart⟩ := gap (AInf.red a) g
  refine circles _ (x (AInf.teich c)) _ (map_div hp x (by
    rw [AInf.red_teich, AInf.red_z]; exact hc.le)) ?_ q cq.ne (by
      rw [map_sub, sub_eq_zero]; exact hg a)
  intro T _ _ f cf asc
  have pt : (p : T) = 0 := by simpa using congrArg f hp
  obtain ⟨k, hk⟩ := graph pt (f.comp x) (f.comp y) (tie.map (WittVector.map f)) cf
  rw [map_sub] at asc
  have asc' : Associated ((f.comp x) (AInf.teich c)) ((f.comp x) (k • a - g • a)) := by
    rw [map_sub, ← hk]
    exact asc
  have e := le_antisymm (map_refl pt (x := f.comp x) cf asc'.symm.dvd)
    (map_refl pt (x := f.comp x) cf asc'.dvd)
  rw [AInf.red_teich, map_sub, AInf.red_smul, AInf.red_smul] at e
  exact apart k e

theorem covered {X : Tube p} (flat : X.Flat) (x y : Mark X)
    (I : Ideal X.R) (hi : I.IsPrime) (hp : (p : X.R) ∈ I) (hz : x.r (AInf.z p) ∉ I) :
    ∃ g : Gp p, ∀ a : AInf p, ∃ s ∉ I, ∀ n : ℕ,
      (y.r a - x.r (g • a))^n * s ∈ both (p : X.R) (x.r (AInf.z p)^n) := by
  have := mark_complete x
  obtain ⟨S, _, _, q, hq, cq⟩ := centre_of_prime
    (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)) hi hz
  let P := Ideal.span {(p : X.R)}
  let Q := X.R ⧸ P
  let f : X.R →+* Q := Ideal.Quotient.mk _
  let k : Q →+* S := Ideal.Quotient.lift _ q
    (show P ≤ RingHom.ker q from (Ideal.span_singleton_le_iff_mem _).mpr (hq hp))
  have : IsAdicComplete (Ideal.span {(f.comp x.r) (AInf.z p)}) Q :=
    (mark_pair x flat).swap.isAdicComplete f Ideal.Quotient.mk_surjective
      (fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
  have pq : (p : Q) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨g, hg⟩ := spectral pq (f.comp x.r) (f.comp y.r)
    ((x.assoc.trans y.assoc.symm).map (WittVector.map f)) k cq
  have sur : Function.Surjective f := Ideal.Quotient.mk_surjective
  refine ⟨g, fun a => ?_⟩
  obtain ⟨s, ne, hs⟩ := hg a
  obtain ⟨s, rfl⟩ := sur s
  refine ⟨s, fun m => ne (hq m), fun n => ?_⟩
  obtain ⟨t, et⟩ := hs n
  obtain ⟨t, rfl⟩ := sur t
  have e : f ((y.r a - x.r (g • a))^n * s) = f (x.r (AInf.z p)^n * t) := by
    rw [map_mul, map_pow, map_sub, map_mul, map_pow]; exact et
  obtain ⟨u, eu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  refine Ideal.mem_span_pair.mpr ⟨u, t, ?_⟩
  linear_combination -eu

end BSD.P4.Disk.Zigzag

end

end OAI.NumberTheory.BirchSwinnertonDyer
