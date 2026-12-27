module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag.Tubes

/-!
# A graph lemma
-/

@[expose] public noncomputable section

/-!
## Centre tests
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open BSD.Common BSD.Common.Hodge

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes} {R : Type} [CommRing R]

/-- On domains. -/
structure Centre (z : R) : Prop where
  jac : z ∈ (⊥ : Ideal R).jacobson
  ne : z ≠ 0
  power : ∀ x : R, x ≠ 0 → ∃ n : ℕ, x ∣ z^n

lemma centre {z : R} (hj : z ∈ (⊥ : Ideal R).jacobson)
    (I : Ideal R) (hz : z ∉ I.radical) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (f : R →+* S),
      I ≤ RingHom.ker f ∧ Centre (f z) := by
  have chain (c : Set (Ideal R)) (hc : c ⊆ {J | z ∉ J.radical}) (ch : IsChain (· ≤ ·) c)
      (J) (h : J ∈ c) : ∃ K, z ∉ K.radical ∧ ∀ L ∈ c, L ≤ K := by
    have : c.Nonempty := ⟨J, h⟩
    refine ⟨sSup c, ?_, fun _ => le_sSup⟩
    rintro ⟨n, hn⟩
    obtain ⟨L, hL, m⟩ := (Submodule.mem_sSup_of_directed this ch.directedOn).mp hn
    exact hc hL ⟨n, m⟩
  obtain ⟨M, le, hM⟩ := zorn_le_nonempty₀ _ chain I hz
  have rad : z ∉ M.radical := hM.1
  have large {J} (h : M < J) : z ∈ J.radical :=
    not_not.mp fun hh => h.not_ge (hM.2 hh h.le)
  have : M.IsPrime := by
    refine M.isPrime_of_maximally_disjoint (Submonoid.powers z)
      (Set.disjoint_left.mpr ?_) ?_
    · rintro _ m ⟨n, rfl⟩; exact rad ⟨n, m⟩
    · intro J h e
      obtain ⟨n, m⟩ := large h
      exact Set.disjoint_left.mp e m ⟨n, rfl⟩
  refine ⟨_, _, ?_, Ideal.Quotient.mk M, by simpa, ?_, ?_, ?_⟩
  · infer_instance
  · refine Ideal.mem_jacobson_bot.mpr fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa using (Ideal.mem_jacobson_bot.mp hj x).map (Ideal.Quotient.mk M)
  · intro eq; exact rad (Ideal.le_radical (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  · intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have xm : x ∉ M := by rwa [← Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨n, hn⟩ := large (Submodule.lt_sup_iff_notMem.mpr xm)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp hn
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    refine ⟨n, Ideal.Quotient.mk M c, ?_⟩
    rw [← map_pow, ← e, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_mul]

lemma centre_of_prime {z : R} (hj : z ∈ (⊥ : Ideal R).jacobson)
    {I : Ideal R} (hi : I.IsPrime) (hz : z ∉ I) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (f : R →+* S),
      I ≤ RingHom.ker f ∧ Centre (f z) :=
  centre hj I (by rwa [hi.radical])

variable [IsDomain R]

lemma jac_nonunit {z : R} (hj : z ∈ (⊥ : Ideal R).jacobson) : ¬ IsUnit z := by
  rintro h
  obtain ⟨y, hy⟩ := h.dvd (a := (-1 : R))
  have := Ideal.mem_jacobson_bot.mp hj y
  rw [← hy, neg_add_cancel] at this
  exact this.ne_zero rfl

lemma Centre.haus {z : R} (h : Centre z) : IsHausdorff (Ideal.span {z}) R := by
  refine (isHausdorff_span_iff z).mpr ?_
  intro x hx
  by_contra nx
  obtain ⟨n, y, hy⟩ := h.power x nx
  obtain ⟨a, ha⟩ := hx (n+1)
  rw [pow_succ, hy, mul_assoc, mul_assoc] at ha
  have hub : IsUnit (z*a) := .of_mul_eq_one y
    (by rw [mul_comm]; exact mul_left_cancel₀ nx (ha.symm.trans (mul_one _).symm))
  exact jac_nonunit h.jac (isUnit_of_mul_isUnit_left hub)

private lemma cp_lift (hp : (p : R) ≠ 0) (x : CpInt p →+* R) :
    ∃ f : Cp p →+* FractionRing R, ∀ a : CpInt p,
      f a.val = algebraMap _ _ (x a) := by
  have inj : Function.Injective x := by
    refine (injective_iff_map_eq_zero _).mpr fun a eq => ?_
    by_contra ne
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ne)
      (LocalInt.norm_p_lt_one (Cp p) p)
    have d : a ∣ (p : CpInt p)^n := by
      rw [LocalInt.dvd_iff, norm_pow]
      exact hn.le
    have := map_dvd x d
    rw [eq, map_pow, map_natCast, zero_dvd_iff] at this
    exact pow_ne_zero _ hp this
  have h : Function.Injective ((algebraMap R (FractionRing R)).comp x) :=
    (IsFractionRing.injective ..).comp inj
  exact ⟨IsFractionRing.lift h, fun a => IsFractionRing.lift_algebraMap h a⟩

private lemma cp_alg {F : Type} [Field F] (f k : Cp p →+* F)
    (h : k.comp (algebraMap ℚ_[p] _) = f.comp (algebraMap ℚ_[p] _)) :
    ∃ g : Gp p, ∀ a : PadicAlgCl p,
      k (algebraMap _ _ a) = f (g • algebraMap _ _ a) := by
  let := (f.comp (algebraMap ℚ_[p] _)).toAlgebra
  let := (f.comp (algebraMap (PadicAlgCl p) _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) F :=
    .of_algebraMap_eq fun x => congrArg f (IsScalarTower.algebraMap_apply _ _ _ _)
  let r : Cp p →ₐ[ℚ_[p]] F := { k with commutes' := DFunLike.congr_fun h }
  exact ⟨r.restrictNormal' _, fun a => by
    rw [Cp.smul_algebraMap]
    exact (r.restrictNormal_commutes _ _).symm⟩

lemma cp_graph (h : Centre (p : R)) (x y : CpInt p →+* R) :
    ∃ g : Gp p, ∀ a, y a = x (g • a) := by
  obtain ⟨f, hf⟩ := cp_lift h.ne x
  obtain ⟨k, hk⟩ := cp_lift h.ne y
  have := h.haus
  have eq : k.comp (algebraMap ℚ_[p] _) = f.comp (algebraMap ℚ_[p] _) := by
    refine IsFractionRing.ringHom_ext fun a : ℤ_[p] => ?_
    let i := algebraMap ℤ_[p] (CpInt p)
    change k (i a).val = f (i a).val
    rw [hk, hf]
    exact congrArg _ (DFunLike.congr_fun (padicHom_ext (y.comp i) (x.comp i)) a)
  obtain ⟨g, hg⟩ := cp_alg f k eq
  let u := x.comp (MulSemiringAction.toRingHom _ _ g)
  refine ⟨g, fun a => show y a = u a from adic_eq (p : R) fun n => ?_⟩
  have open_ball : IsOpen {b | (p : CpInt p)^n ∣ a-b} := by
    simp only [← Ideal.mem_span_singleton]
    refine (LocalInt.isOpen_ideal ?_).preimage (continuous_const.sub continuous_id)
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)
  obtain ⟨b, c, hc, ec⟩ := (Cp.denseRange p).exists_mem_open
    ((LocalInt.isOpenEmbedding_coe _).isOpenMap _ open_ball)
    (Set.Nonempty.image _ ⟨a, by simp⟩)
  have cmp : y c = u c := by
    change y c = x (g • c)
    apply IsFractionRing.injective R (FractionRing R)
    dsimp only at ec
    rw [← hk, ← hf, CpInt.coe_smul, ec, hg]
  have ey := map_dvd y hc
  have eu := map_dvd u hc
  rw [map_pow, map_natCast, map_sub, cmp] at ey
  rw [map_pow, map_natCast, map_sub] at eu
  rw [← sub_sub_sub_cancel_right (y a) (u a) (u c)]
  exact dvd_sub ey eu

lemma leg_graph (h : Centre (p : R)) {x y : AInf p →+* R}
    (hx : x (gh 0 (eqn p)) = 0) (hy : y (gh 0 (eqn p)) = 0) :
    ∃ g : Gp p, ∀ a, y a = x (g • a) := by
  have lift {x : AInf p →+* R} (hx : x (gh 0 (eqn p)) = 0) :
      ∃ f : CpInt p →+* R, ∀ a, f (AInf.leg 1 a) = x a := by
    have le : RingHom.ker (AInf.leg 1) ≤ RingHom.ker x := by
      intro a ha
      have d := map_dvd x (assoc₀.dvd.trans ((AInf.leg_eq_zero _ _).mp ha))
      rwa [hx, zero_dvd_iff] at d
    exact ⟨RingHom.liftOfSurjective _ (AInf.leg_surjective p 1) ⟨x, le⟩,
      fun _ => RingHom.liftOfSurjective_comp_apply ..⟩
  obtain ⟨f, hf⟩ := lift hx
  obtain ⟨k, hk⟩ := lift hy
  obtain ⟨g, hg⟩ := cp_graph h f k
  exact ⟨g, fun a => by rw [← hf, ← hk, hg, AInf.leg_smul]⟩

end BSD.P4.Disk.Zigzag

end

/-!
## A graph lemma
-/

section

open BSD.Common BSD.Common.Hodge WittVector

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes} {R : Type} [CommRing R]

private lemma jac_p (hp : (p : R) = 0) :
    (p : W p R) ∈ (⊥ : Ideal (W p R)).jacobson := by
  refine Ideal.mem_jacobson_bot.mpr fun x => unit_of_coeff (by simp [hp]) ?_
  simp [hp]

private lemma no_div [IsDomain R] (hp : (p : R) = 0) {d : W p R}
    (ne : gh 0 d ≠ 0) (j : gh 0 d ∈ (⊥ : Ideal R).jacobson) (n : ℕ) :
    ¬ d ∣ (p : W p R)^n := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero p.2).mpr hp
  induction n generalizing d with
  | zero =>
    rw [pow_zero]
    exact fun h => jac_nonunit j ((isUnit_of_dvd_one h).map (gh 0))
  | succ n ih =>
    rintro ⟨x, hx⟩
    have h := congrArg (gh 0) hx.symm
    rw [map_mul, map_pow, map_natCast, hp, zero_pow (Nat.succ_ne_zero _),
      mul_eq_zero_iff_left ne, gh0] at h
    obtain ⟨y, rfl⟩ := v_of x h
    rw [pow_succ, ← verschiebung_frobenius, map_pow, map_natCast, mul_comm d,
      ← verschiebung_mul_frobenius] at hx
    have f : gh 0 (WittVector.frobenius d) = gh 0 d ^ p.val := by
      rw [gh0, coeff_frobenius_charP, gh0]
    refine ih (d := WittVector.frobenius d)
      (by rw [f]; exact pow_ne_zero _ ne)
      (by rw [f]; exact Ideal.pow_mem_of_mem _ j _ p.2.pos) ⟨y, ?_⟩
    rw [verschiebung_injective _ _ hx, mul_comm]

variable {B : Type} [CommRing B]

private lemma square (q : W p R →+* B) {w : W p R} (h : q w = 0) :
    (p : B) ∣ q (te p (gh 0 w)) ^ 2 := by
  obtain ⟨v, hv⟩ := v_of (te p (gh 0 w) - w) (by
    rw [← gh0, map_sub, gh_te, pow_zero, pow_one, sub_self])
  have e : q (te p (gh 0 w)) = q (verschiebung v) := by rw [← hv, map_sub, h, sub_zero]
  rw [e, sq, ← map_mul, ← verschiebung_mul_frobenius, frobenius_verschiebung, ← mul_assoc,
    ← nsmul_eq_mul', map_nsmul, map_nsmul, nsmul_eq_mul]
  exact dvd_mul_right ..

lemma modp_te (hp : (p : R) = 0) (f : AInf p →+* R) (a : AInf p) :
    f a = f (AInf.teich (AInf.red a)) := by
  have h := map_dvd f (AInf.teich_mod a)
  rwa [map_natCast, hp, zero_dvd_iff, map_sub, sub_eq_zero] at h

private lemma graph_zero [IsDomain R] [IsDomain B] (hp : (p : R) = 0)
    (q : W p R →+* B) (c : Centre (p : B)) {z : R} (cz : Centre z)
    (ne : q (te p z) ≠ 0)
    (f k : AInf p →+* W p R) (eq : ∀ a, q (k a) = q (f a)) (a : AInf p) :
    gh 0 (k a) = gh 0 (f a) := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero p.2).mpr hp
  have := c.haus
  let d (a) := gh 0 (k a) - gh 0 (f a)
  have zer : q (te p (d a)) ^ 2 = 0 := by
    refine adic_zero (p : B) ?_
    intro n
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt n p.2.one_lt
    obtain ⟨t, ht⟩ := (iterateFrobeniusEquiv _ p m).surjective (AInf.red a)
    rw [iterateFrobeniusEquiv_def] at ht
    let b := AInf.teich t
    have pw (F : AInf p →+* W p R) : gh 0 (F a) = gh 0 (F b) ^ (p.val^m) := by
      have h := modp_te hp ((gh 0).comp F) a
      rw [← ht, map_pow, map_pow] at h
      exact h
    have ed : d a = d b ^ (p.val^m) := by
      unfold d
      rw [pw, pw, sub_pow_char_pow]
    rw [ed, map_pow, map_pow, pow_right_comm]
    refine (pow_dvd_pow _ hm.le).trans (pow_dvd_pow_of_dvd ?_ _)
    unfold d; rw [← map_sub]
    exact square q (by rw [map_sub, eq, sub_self])
  by_contra h
  obtain ⟨n, dvd⟩ := cz.power (d a) (sub_ne_zero.mpr h)
  have := map_dvd q (map_dvd (te p) dvd)
  rw [map_pow, map_pow] at this
  have := pow_dvd_pow_of_dvd this 2
  rw [zer, zero_dvd_iff] at this
  exact pow_ne_zero _ (pow_ne_zero _ ne) this

/-- Two marked points agree up to Galois at a centre in characteristic p. -/
lemma graph [IsDomain R] (hp : (p : R) = 0) (x y : AInf p →+* R)
    (tie : Associated (map x (eqn p)) (map y (eqn p)))
    (cx : Centre (x (AInf.z p))) :
    ∃ g : Gp p, ∀ a, y a = x (g • a) := by
  let z := x (AInf.z p)
  let d := map x (eqn p)
  have ed : d = te p (z^p.val) - p := by
    unfold d; rw [eqn, map_sub, te, map_teichmuller, map_pow, map_natCast]
  have gd : gh 0 d = z^p.val := by
    rw [ed, map_sub, map_natCast, hp, sub_zero, gh_te, pow_zero, pow_one]
  obtain ⟨B, _, _, q, hq, c⟩ := centre (jac_p hp) (Ideal.span {d}) (by
    rintro ⟨n, m⟩
    exact no_div hp (by rw [gd]; exact pow_ne_zero _ cx.ne)
      (by rw [gd]; exact Ideal.pow_mem_of_mem _ cx.jac _ p.2.pos) n
      (Ideal.mem_span_singleton.mp m))
  rw [map_natCast] at c
  have qd : q d = 0 := hq (Ideal.mem_span_singleton_self _)
  have ne : q (te p z) ≠ 0 := by
    rw [ed, map_sub, map_pow, map_pow, map_natCast, sub_eq_zero] at qd
    intro e
    rw [e, zero_pow p.2.ne_zero] at qd
    exact c.ne qd.symm
  obtain ⟨u, hu, ue⟩ := a_lift (p := p)
  let F (x : AInf p →+* R) := (map x).comp u
  have val (x : AInf p →+* R) (a) : gh 0 (F x a) = x a := by
    have h := modp_te hp ((gh 0).comp (F x)) a
    refine h.trans ?_
    change gh 0 (map x (u _)) = x a
    rw [hu, gh_map, gh_te, pow_zero, pow_one, ← modp_te hp x]
  have ker (x : AInf p →+* R) (hx : q (map x (eqn p)) = 0) :
      (q.comp (F x)) (gh 0 (eqn p)) = 0 := by
    change q (map x (u _)) = 0
    rwa [ue]
  obtain ⟨g, hg⟩ := leg_graph c (ker x qd) (ker y ((tie.map q).eq_zero_iff.mp qd))
  refine ⟨g, fun a => ?_⟩
  rw [← val y, ← val x]
  exact graph_zero hp q c cx ne ((F x).comp (spin g).r) (F y) hg a

end BSD.P4.Disk.Zigzag

end

end OAI.NumberTheory.BirchSwinnertonDyer
