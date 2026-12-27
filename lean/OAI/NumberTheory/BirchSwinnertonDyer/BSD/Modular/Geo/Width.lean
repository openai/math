module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Tuple

/-!
# Tuple q-expansions and widths

We define a width at a tag by all evaluations having that period,
rather than the group-theoretic condition (which can have an ambiguity
involving the scalar −1).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open GF E
open scoped LaurentSeries

/-- A working width for expansions at the given tag. -/
structure Width (U : Level) (t : G) (d : ℕ) : Prop where
  pos : 0 < d
  periodic (f : E U) : (eval t f).mer.Period d

variable {U V : Level} {t : G} {d : ℕ}

namespace Width

variable (w : Width U t d)

include w in
lemma qexp (f : E U) : (eval t f).mer.HasQ d (F.qexp d (eval t f)) :=
  F.qexp_spec w.pos (w.periodic f)

/-- Expansion of the tuple as a Laurent series. -/
@[no_expose]
def series : E U →ₐ[ℂ] ℂ⸨X⸩ where
  toFun f := F.qexp d (eval t f)
  map_zero' := (w.qexp 0).unique (by rw [map_zero,map_zero]; exact Mer.q_zero w.pos)
  map_one' := (w.qexp 1).unique (by rw [map_one,map_one]; exact Mer.q_one w.pos)
  map_add' f g := (w.qexp _).unique (by rw [map_add,map_add]; exact (w.qexp f).add (w.qexp g))
  map_mul' f g := (w.qexp _).unique (by rw [map_mul,map_mul]; exact (w.qexp f).mul (w.qexp g))
  commutes' c := (w.qexp _).unique (by
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Mer.q_const w.pos c)

lemma hasQ (f : E U) : (eval t f).mer.HasQ d (w.series f) := w.qexp f

lemma series_eq (f : E U) : w.series f = F.qexp d (eval t f) := by rfl

lemma series_zero (f : E U) : w.series f = 0 ↔ eval t f = 0 := by
  rw [← (w.hasQ f).zero_iff, map_eq_zero]

lemma series_j {k : Khat} (w : Width U (includeG k) d) [NeZero d] :
    w.series (j U) = dilate d (F.qexp 1 F.j) :=
  (w.hasQ _).unique (by simpa using F.q_j.dilate d)

include w in
lemma mul (n : ℕ) [NeZero n] : Width U t (d*n) where
  pos := Nat.mul_pos w.pos (NeZero.pos _)
  periodic f := ((w.hasQ f).dilate n).period

lemma series_mul (n : ℕ) [NeZero n] (f : E U) :
    (w.mul n).series f = dilate n (w.series f) :=
  ((w.mul n).hasQ f).unique ((w.hasQ f).dilate n)

include w in
lemma of_dvd {n : ℕ} (hn : 0 < n) (h : d ∣ n) : Width U t n := by
  obtain ⟨m,rfl⟩ := h
  have : NeZero m := ⟨by rintro rfl; simp at hn⟩
  exact w.mul m

include w in
lemma mono (h : U ≤ V) : Width V t d :=
  ⟨w.pos, fun f => by simpa using w.periodic (pull h f)⟩

lemma series_pull (h : U ≤ V) (f : E V) :
    w.series (pull h f) = (w.mono h).series f := by
  rw [series_eq, series_eq, eval_pull]

lemma principal {N : ℕ} [NeZero N] (hle : Level.principal N ≤ U) (k : Khat) :
    Width U (includeG k) N :=
  ⟨NeZero.pos _, fun f => (eval_level hle f k).period⟩

lemma common (U : Level) : ∃ N, ∀ k, Width U (includeG k) N :=
  let ⟨N,hN,h⟩ := U.exists_principal_le
  haveI : NeZero N := ⟨hN⟩
  ⟨N, principal h⟩

lemma of_upper (hd : 0 < d)
    (h : t⁻¹ * ratG (GQ.upper d) * t ∈ U.sub) : Width U t d := by
  refine ⟨hd, fun f => ?_⟩
  rw [mul_assoc] at h
  have hf := eval_same f h
  rw [eval_rat] at hf
  unfold Mer.Period
  rw [← F.mer_slash]
  exact congrArg F.mer (by conv_lhs => rw [hf, ← F.slash_mul, inv_mul_cancel, F.slash_one])

include w in
lemma sub {n : ℕ} (wn : Width U t n) (h : d < n) : Width U t (n-d) := by
  refine ⟨by omega, fun f => ?_⟩
  have hd := w.periodic f
  have hn := wn.periodic f
  have he : (n : ℚ) = d + ((n-d : ℕ) : ℚ) := by rw [Nat.cast_sub h.le]; ring
  unfold Mer.Period at hd hn ⊢
  rw [he, GQ.upper_add, Mer.slash_mul, hd] at hn
  exact hn

lemma exists_minimal (U : Level) (k : Khat) :
    ∃ d, Width U (includeG k) d ∧ ∀ n, Width U (includeG k) n → d ∣ n := by
  classical
  have hex : ∃ d, Width U (includeG k) d := ⟨_, (common U).choose_spec k⟩
  let d := Nat.find hex
  have wd : Width U (includeG k) d := Nat.find_spec hex
  refine ⟨d, wd, fun n wn => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_eq_of_le (show d ≤ n from Nat.find_min' hex wn) with h|h
    · have hd := wd.pos
      have hw := ih (n-d) (by omega) (wd.sub wn h)
      simpa [Nat.sub_add_cancel h.le] using Nat.dvd_add hw (dvd_refl d)
    · rw [h]

lemma rigid (hmin : ∀ n, Width U t n → d ∣ n)
    {ζ : ℂˣ} (hζ : (ζ : ℂ)^d = 1)
    (h : ∀ f, scale ζ (w.series f) = w.series f) :
    ζ = 1 := by
  have : NeZero d := ⟨w.pos.ne'⟩
  obtain ⟨a,ha,he⟩ := (GF.qp_primitive d).eq_pow_of_pow_eq_one hζ
  rcases a.eq_zero_or_pos with rfl|ha'
  · exact Units.ext (by simpa using he.symm)
  suffices Width U t a from (Nat.not_le_of_gt ha (Nat.le_of_dvd ha' (hmin _ this))).elim
  refine ⟨ha', fun f => ?_⟩
  unfold Mer.Period
  symm
  apply (w.hasQ f).ext
  have hx : Units.mk0 (qp d ((a : ℚ) : ℂ)) (qp_ne _) = ζ := by
    apply Units.ext
    rw [Units.val_mk0, ← he, ← GF.root_nat]
    simpa using (GF.root_int d a).symm
  simpa only [hx,h] using (w.hasQ f).upper a

end Width

open HahnSeries

lemma order_dilate (n : ℕ) [NeZero n] (s : ℂ⸨X⸩) :
    (dilate n s).order = n * s.order := by
  by_cases h : s = 0
  · simp [h]
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero ((map_ne_zero (dilate n)).mpr h), dilate_order,
    ← order_eq_orderTop_of_ne_zero h]
  rfl

lemma lead_dilate (n : ℕ) [NeZero n] (s : ℂ⸨X⸩) :
    (dilate n s).leadingCoeff = s.leadingCoeff := by
  rw [leadingCoeff_eq, order_dilate, dilate_coeff_mul, leadingCoeff_eq]

lemma order_gal (σ : ℂ ≃+* ℂ) (s : ℂ⸨X⸩) :
    (coeffMap σ s).order = s.order := by
  by_cases h : s = 0
  · simp [h]
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero ((map_ne_zero (coeffMap σ)).mpr h), coeffMap_order,
    ← order_eq_orderTop_of_ne_zero h]

lemma lead_gal (σ : ℂ ≃+* ℂ) (s : ℂ⸨X⸩) :
    (coeffMap σ s).leadingCoeff = σ s.leadingCoeff := by
  rw [leadingCoeff_eq, order_gal, coeffMap_coeff, leadingCoeff_eq]

lemma order_c (c : ℂ) : (algebraMap ℂ ℂ⸨X⸩ c).order = 0 := by
  simp [LaurentSeries.algebraMap_apply]
  by_cases h : c = 0
  · simp [h]
  exact order_single h

lemma lead_c (c : ℂ) : (algebraMap ℂ ℂ⸨X⸩ c).leadingCoeff = c := by
  rw [leadingCoeff_eq, order_c]
  simp [LaurentSeries.algebraMap_apply]

lemma expansions {f : Mer} {d e : ℕ} [NeZero d] [NeZero e] {s u}
    (hs : f.HasQ d s) (hu : f.HasQ e u) : dilate e s = dilate d u :=
  (hs.dilate e).unique (by rw [Nat.mul_comm]; exact hu.dilate d)

lemma leading {f : Mer} {d e : ℕ} {s u} (hs : f.HasQ d s) (hu : f.HasQ e u) :
    s.leadingCoeff = u.leadingCoeff := by
  have : NeZero d := ⟨hs.pos.ne'⟩
  have : NeZero e := ⟨hu.pos.ne'⟩
  rw [← lead_dilate e s, expansions hs hu, lead_dilate]

lemma order_ratio {f : Mer} {d e : ℕ} {s u} (hs : f.HasQ d s) (hu : f.HasQ e u) :
    e * s.order = d * u.order := by
  have : NeZero d := ⟨hs.pos.ne'⟩
  have : NeZero e := ⟨hu.pos.ne'⟩
  rw [← order_dilate, expansions hs hu, order_dilate]

lemma order_cmp {f g : Mer} {d e : ℕ} {s t u v}
    (hs : f.HasQ d s) (ht : g.HasQ d t) (hu : f.HasQ e u) (hv : g.HasQ e v) :
    s.order ≤ t.order ↔ u.order ≤ v.order := by
  rw [← mul_le_mul_iff_right₀ (Int.natCast_pos.mpr hu.pos),
    order_ratio hs hu, order_ratio ht hv, mul_le_mul_iff_right₀ (Int.natCast_pos.mpr hs.pos)]

lemma order_pow_mul (s : ℂ⸨X⸩) (m : ℕ) : (s^m).order = m * s.order := by
  by_cases hs : s = 0
  · cases m <;> simp [hs]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,order_mul (pow_ne_zero _ hs) hs, ih]
    push_cast; ring

lemma roots_scalar {L : Type*} [Field L] [Algebra ℂ L] {x y : L} {m : ℕ}
    (hm : 0 < m) (h : x^m = y^m) :
    ∃ c : ℂ, c^m = 1 ∧ x = algebraMap ℂ L c * y := by
  have : NeZero m := ⟨hm.ne'⟩
  by_cases hy : y = 0
  · exact ⟨1,one_pow _,by simpa [hy,hm.ne'] using h⟩
  have hw : (x/y)^m = 1 := by rw [div_pow,h,div_self (pow_ne_zero _ hy)]
  obtain ⟨k,_,hk⟩ := ((qp_primitive m).map_of_injective
    (algebraMap ℂ L).injective).eq_pow_of_pow_eq_one hw
  exact ⟨qp m 1 ^ k, by rw [← pow_mul, mul_comm,pow_mul,(qp_primitive m).pow_eq_one,one_pow],
    (div_eq_iff hy).mp (by rw [map_pow, hk])⟩

lemma roots_unique {s t : ℂ⸨X⸩} {m : ℕ} (hm : 0 < m) (h : s^m = t^m)
    (hlead : s.leadingCoeff = t.leadingCoeff) : s = t := by
  obtain ⟨c,_,rfl⟩ := roots_scalar hm h
  rw [leadingCoeff_mul, lead_c] at hlead
  by_cases ht : t = 0
  · simp [ht]
  have hc : c = 1 := mul_right_cancel₀ (leadingCoeff_ne_zero.mpr ht) (by simpa)
  simp [hc]

lemma root_hasQ {f : Mer} {d m : ℕ} (hm : 0 < m) {s : ℂ⸨X⸩}
    (h : (f^m).HasQ d s) (hd : (m : ℤ) ∣ s.order) :
    ∃ t, f.HasQ d t := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero d := ⟨h.pos.ne'⟩
  have hg := Mer.Growth.of_pow hm h.growth
  obtain ⟨c,hc,e⟩ := roots_scalar hm (x := Mer.slash (GQ.upper d) f) (y := f)
    (by rw [← map_pow]; exact h.period)
  have hp (n : ℕ) :
      Mer.slash (GQ.upper (d*n : ℕ)) f = algebraMap ℂ Mer (c^n) * f := by
    induction n with
    | zero => simp [Mer.slash_one]
    | succ n ih =>
      rw [Nat.mul_succ,Nat.cast_add,GQ.upper_add,Mer.slash_mul,ih,map_mul,
        AlgEquiv.commutes,e,pow_succ,map_mul,mul_assoc]
  obtain ⟨t,ht⟩ := hg.exists_q (NeZero.pos (d*m)) (by simpa [Mer.Period,hc] using hp m)
  have htpow := (ht.pow m).unique (h.dilate m)
  have hto : t.order = s.order := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm.ne')
    rw [← order_pow_mul, htpow, order_dilate]
  let ζ := Units.mk0 (qp (d*m) ((d : ℚ) : ℂ)) (qp_ne _)
  have hx : (Mer.slash (GQ.upper d) f).HasQ _ (scale ζ t) := ht.upper d
  have hz : (ζ : ℂ)^m = 1 := by
    dsimp [ζ]
    unfold qp Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    push_cast
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    congr 1
    field_simp
  have ho : (scale ζ t).order = t.order := by
    by_cases ht : t = 0
    · simp [ht]
    apply WithTop.coe_injective
    rw [order_eq_orderTop_of_ne_zero ((map_ne_zero (scale ζ)).mpr ht),
        order_eq_orderTop_of_ne_zero ht, scale_order]
  have hs : scale ζ t = t := by
    apply roots_unique hm
    · apply (hx.pow m).unique
      rw [← map_pow]
      simpa only [show Mer.slash (GQ.upper d) (f^m) = f^m from h.period] using ht.pow m
    · rw [leadingCoeff_eq,leadingCoeff_eq,ho,scale_coeff,hto]
      obtain ⟨i,hi⟩ := hd
      rw [hi,zpow_mul,zpow_natCast,hz,one_zpow,mul_one]
  rw [hs] at hx
  exact hg.exists_q h.pos (hx.ext ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
