module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Bank

/-!
# Spectral approximation on every circle
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open BSD.P3 Common.Hodge AInf Function Filter

variable {p : Nat.Primes} {h : EdgeProfile p}
  {S : Type} [CommRing S]

namespace Bank
variable (l : Bank h)

variable (c : Cut p)

abbrev hoop := Hoop.of p (l.u.rad c)
abbrev rim := Rim.of p (l.u.rad c)

def hole : h.Punct →+* l.u.H c :=
  IsLocalization.Away.lift h.X (g := l.u.hole c)
    (by simpa [zPow_one] using! l.u.unit_hole c 1)

lemma hole_of (a) : l.hole c (h.toPunct a) = l.u.hole c a :=
  IsLocalization.Away.lift_eq ..

def circle := (l.u.rim c).comp (l.hole c)

lemma circle_of (a) : l.circle c (h.toPunct a) = l.rim c a := by
  rw [circle, RingHom.comp_apply, hole_of]
  exact Hole.rim_of ..

lemma unit_w (s : ℚ≥0) : IsUnit (l.rim c (l.w s)) := by
  rw [← circle_of]
  exact (l.unit_Z .toX s).map _

variable (f : l.u.Rm c →+* S)

abbrev loc := Rainbow.localize p f

lemma local_mem (a : h.R) : l.rim c a ∈ l.loc c f :=
  Rainbow.le_localize _ _ (Rainbow.inc_mem _ _)

def base : h.R →+* l.loc c f := (l.rim c).codRestrict _ (l.local_mem c f)

variable {g : WeilGroup p} (hg : h.Focused (f.comp (l.circle c)) g)

include hg in
lemma spectral (a : AInf p) :
    (p : l.loc c f) ∣ l.base c f (l.u.y a - l.u.x (WeilGroup.gal g • a)) := by
  let b := l.u.y a - l.u.x (WeilGroup.gal g • a)
  obtain ⟨x, ex⟩ := (Rim.p_unit ..).dvd (a:= l.rim c b)
  change _ ∣ l.base c f b
  refine ⟨⟨x, ?_⟩, Subtype.ext (by simpa using! ex)⟩
  obtain ⟨m, hm⟩ := exists_nat_gt c.a
  obtain ⟨U, hu, d, s, hs, H⟩ := l.power hg.1 a m
  let e := l.circle c (h.mask U)
  have ie : IsIdempotentElem e := (h.mask_idempotent U).map _
  have e' : l.rim c (l.w d) * e = l.rim c s := by
    rw [w_nat, ← circle_of, ← circle_of l c s, hs, map_mul]
  refine ⟨e, ie, hg.2 _ hu, Rainbow.pb_of_denom p (l.unit_w c d) ?_⟩
  intro n
  by_cases hn : n = 0
  · rw [hn, pow_zero, mul_one]; exact Rim.of_mem ..
  rw [mul_pow, ie.pow_eq hn, ← mul_assoc, e']
  have dvd : (p:l.u.C c)^n ∣ l.hoop c (b^n*s) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
    refine Ideal.pow_right_mono (I := Ideal.map (l.hoop c) (Ideal.span {(p:h.R), h.X^m})) ?_ n (by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem (l.hoop c) (H n))
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      map_natCast, Ideal.span_le]
    rintro _ (rfl|hm')
    · exact Ideal.mem_span_singleton_self _
    obtain rfl := Set.mem_singleton_iff.mp hm'
    refine Ideal.mem_span_singleton.mpr ((Hoop.assoc ..).dvd.trans (map_dvd _ ?_))
    rw [← w_nat l]
    exact map_dvd _ (zPow_dvd p hm.le)
  obtain ⟨z, hz⟩ := dvd
  refine ⟨z, ((Rim.p_unit ..).pow n).mul_left_cancel ?_⟩
  rw [mul_left_comm _ _ (x^n), ← mul_pow, ← ex, mul_comm _ (_ ^ n),
    ← map_pow, ← map_mul]
  rw [← map_natCast (Rainbow.inc p), ← map_pow, ← map_mul, ← hz]
  rfl

include hg

/-- Spectral estimate on a branch: arbitrary precision. -/
lemma arbitrary (a : AInf p) (k : l.u.Rm c) :
    ∃ x ∈ l.loc c f,
      k * (l.rim c (l.u.y a) - l.rim c (l.u.x (WeilGroup.gal g • a))) = p*x := by
  obtain ⟨n, t, e⟩ := InvertP.clear p k
  let x := (l.base c f).comp l.u.x
  let y := (l.base c f).comp l.u.y
  obtain ⟨b, hb⟩ := Band.ainf_dvd y
    (x.comp (MulSemiringAction.toRingHom _ _ (WeilGroup.gal g)))
    (fun a => by
      have := l.spectral c f hg a
      rw [map_sub] at this
      exact this) a (n+1)
  have e' : l.rim c (l.u.y a) - l.rim c (l.u.x (WeilGroup.gal g • a)) =
      p^(n+1) * (b:l.u.Rm c) := by
    simpa using! congrArg (l.loc c f).subtype hb
  exact ⟨_, mul_mem (Rainbow.le_localize p f (Rainbow.inc_mem p t)) b.property,
    by rw [e', Rainbow.inc, ← e, pow_succ]; ring⟩

lemma unit_arbitrary (a : AInf p) (k : l.u.Rm c) :
    IsUnit (f k * (f (l.rim c (l.u.y a)) - f (l.rim c (l.u.x (WeilGroup.gal g • a)))) + 1) := by
  obtain ⟨x, hx, e⟩ := l.arbitrary c f hg a k
  rw [← map_sub, ← map_mul, e, map_mul, map_natCast]
  exact Rainbow.geom_loc _ _ (Hoop.reg _ _ (l.u.pair_rad c)) hx

omit hg

/-! ## Jets on a circle -/

private lemma lift_rim {R : Type} [CommRing R] [IsAdicComplete (pIdeal p R) R]
    (z : R) (pair : Pair (p : R) z) (i : R →+* S)
    (hp : IsUnit (p:S)) (hn : IsNilpotent (i (z-p))) :
    ∃ j : Rim p z →+* S, j.comp (Rim.of p z) = i := by
  have v := Disc.visible_sub p z pair 1
  rw [mul_one] at v
  obtain ⟨k, ek⟩ := v.thick.exists_extend v.reg i hp hn
  let f := k.comp (Disc.inc p z)
  let w := Ball.T p z - Ball.of p z 1
  have div : i (z-p) ∣ f w := by
    have d := map_dvd k (Disc.associated_sub p z 1).dvd
    rw [mul_one, ← RingHom.comp_apply, ek] at d
    exact d
  obtain ⟨n, en⟩ : IsNilpotent (f w) := (nilradical S).mem_of_dvd div hn
  let q := Ideal.Quotient.mk (Ideal.span {w^n})
  have ker a : q a = 0 ↔ w^n ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have : IsAdicComplete (pIdeal p (_ ⧸ Ideal.span {w^n})) (_ ⧸ Ideal.span {w^n}) := by
    unfold pIdeal
    rw [← map_natCast q]
    exact ((Ball.pair_sub _ _ pair 1).pow_right n).isAdicComplete q
      Ideal.Quotient.mk_surjective ker
  obtain ⟨j, ej⟩ := Hoop.lift p z q (by
    have : IsNilpotent (q w) := ⟨n, by rw [← map_pow, ker]⟩
    simpa [w] using this.isUnit_one_add)
  have kill : ∀ a ∈ Ideal.span {w^n}, f a = 0 := by
    intro a ha
    have := map_dvd f (Ideal.mem_span_singleton.mp ha)
    rwa [map_pow, en, zero_dvd_iff] at this
  refine ⟨InvertP.lift p ((Ideal.Quotient.lift _ f kill).comp j) hp,
    RingHom.ext fun _ => ?_⟩
  rw [RingHom.comp_apply, Rim.of, RingHom.comp_apply, Rim.inc,
    InvertP.lift_algebraMap, RingHom.comp_apply, Hoop.of, RingHom.comp_apply]
  rw [← RingHom.comp_apply j, ej]
  exact RingHom.congr_fun ek _

/-- In simultaneous jets, the two maps are close enough to apply separability. -/
lemma unit_jet (i : ℤ) (F : h.Punct →+* S) (hg : h.Focused F g)
    (hp : IsUnit (p:S)) (hn : IsNilpotent (F (h.toPunct
      (l.w ((p:ℚ≥0)^i) - p))))
    (x y : BDRPlus p →+* S)
    (xx : ∀ a, F (h.toPunct (l.u.x (WeilGroup.gal g • a))) = x (legPlus p i a))
    (yy : ∀ a, F (h.toPunct (l.u.y a)) = y (legPlus p i a))
    (xn : IsNilpotent (x (legPlus p i (xi p i))))
    (yn : IsNilpotent (y (legPlus p i (xi p i))))
    (a b : BDRPlus p) : IsUnit (x b * (y a - x a) + 1) := by
  let c := Cut.least p (i+1)
  have := h.complete_p
  obtain ⟨j, ej⟩ := lift_rim (l.u.rad c) (l.u.pair_rad c)
    (F.comp h.toPunct.toRingHom) hp (by
      change IsNilpotent (F (h.toPunct (l.w ((p:ℚ≥0)^(i+1-1)) - p)))
      rwa [add_sub_cancel_right])
  have hg' : h.Focused (j.comp (l.circle c)) g := by
    have eq : j.comp (l.circle c) = F := by
      apply IsLocalization.ringHom_ext (Submonoid.powers h.X)
      refine RingHom.ext fun _ => ?_
      change j (l.circle c (h.toPunct _)) = _
      rw [circle_of]
      exact RingHom.congr_fun ej _
    rwa [eq]
  obtain ⟨m, xn⟩ := xn
  obtain ⟨n, yn⟩ := yn
  have lift (a : BDRPlus p) :
      ∃ (d : ℕ) (t : AInf p),
        j (l.rim c (l.u.x (WeilGroup.gal g • t))) = p^d * x a ∧
        j (l.rim c (l.u.y t)) = p^d * y a := by
    obtain ⟨d, t, h⟩ := ((thick_legPlus p i).pow (m+n) (legPlus_xi_regular ..)).clears a
    rw [map_pow] at h
    refine ⟨d, t, (RingHom.congr_fun ej _).trans ((xx t).trans ?_),
      (RingHom.congr_fun ej _).trans ((yy t).trans ?_)⟩
    · symm
      simpa [pow_add, xn, sub_eq_zero] using map_dvd x h
    · symm
      simpa [pow_add, yn, sub_eq_zero] using map_dvd y h
  obtain ⟨d, t, xt, yt⟩ := lift a
  obtain ⟨e, r, xr, _⟩ := lift b
  obtain ⟨k, ek⟩ := ((Rim.p_unit ..).pow (e+d)).dvd
    (a:= l.rim c (l.u.x (WeilGroup.gal g • r)))
  rw [ek, map_mul, map_pow, map_natCast, pow_add, mul_assoc] at xr
  have := l.unit_arbitrary c j hg' t k
  rwa [yt, xt, ← mul_sub, ← mul_assoc, mul_comm _ (_ ^ d),
    (hp.pow e).mul_left_cancel xr] at this

end Bank
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
