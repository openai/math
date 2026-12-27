module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Bank.Wake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Nebula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.LegTest

/-!
# Ratio logarithm: boundary and jets

Read off the remaining information about our logarithmic
shift. Identify the scaled boundary limit, and verify
the jet identity. This makes the abstract band theory available.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open BSD.P3 Common.Hodge AInf Function Filter

variable {p : Nat.Primes} {h : EdgeProfile p}
  {S : Type} [CommRing S]

namespace Bank
variable (l : Bank h)

lemma test_iff {i : ℤ} {f : h.R →+* S} {x y : BDRPlus p →+* S} :
    h.LegTest i i f x y ↔ l.u.Twin i f x y :=
  ⟨fun t => {
     leg o := by cases o; exact t.x_leg; exact t.y_leg
     nil o := by cases o; exact t.nil_x; exact t.nil_y
   },
   fun t => ⟨t.leg .toX, t.leg .toY, t.nil_t .toX, t.nil_t .toY⟩⟩

private lemma ideal_power (p x : S) (n : ℕ) :
    Ideal.span {p, x}^n ≤ Ideal.span {p, x^n} := by
  let I := Ideal.span {p, x^n}
  let q := Ideal.Quotient.mk I
  have qp : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have qx : q (x^n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  intro y hy
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have t := Ideal.mem_map_of_mem q hy
  rwa [Ideal.map_pow, Ideal.map_span, Set.image_insert_eq, qp, Set.image_singleton,
    Ideal.span_insert_zero, Ideal.span_singleton_pow, ← map_pow, qx, Ideal.mem_span_singleton,
    zero_dvd_iff] at t

lemma near {f : h.Punct →+* S} {g} (hg : h.Focused f g)
    (J : Ideal h.R) (e : ∀ s : h.R, IsUnit (f (h.toPunct s)) → s ∉ J) :
    l.u.Near J (WeilGroup.gal g) := by
  intro a
  obtain ⟨U, hu, d, s, hs, H⟩ := l.power hg.1 a 1
  refine ⟨s, e s ?_, .of_forall fun n => ideal_power _ h.X _ (by simpa using H (p^n))⟩
  rw [hs, map_mul, hg.2 U hu, mul_one, map_pow]
  exact ((IsLocalization.Away.algebraMap_isUnit (S:=h.Punct) h.X).pow _).map _

def labels : l.u.Labels where
  L := WeilGroup.gal '' h.support
  constants t a b e :=
    ((l.test_iff.mpr t).constants b a fun g m _ => e _ ⟨g, m, rfl⟩).symm
  covered := by
    intro J hJ _ hX
    let i := algebraMap h.R J.ResidueField
    have u : IsUnit (i h.X) := isUnit_iff_ne_zero.mpr
      (mt Ideal.algebraMap_residueField_eq_zero.mp hX)
    obtain ⟨g, hg⟩ := h.exists_focused (IsLocalization.Away.lift h.X u)
    refine ⟨_, ⟨g, hg.1, rfl⟩, l.near hg J ?_⟩
    intro s hs
    have e : IsLocalization.Away.lift h.X u (h.toPunct s) = i s := IsLocalization.Away.lift_eq h.X u s
    exact mt Ideal.algebraMap_residueField_eq_zero.mpr ((e ▸ hs : IsUnit (i s)).ne_zero)

private lemma fit :
    ∃ w, ∀ n, l.u.horizon.proj n w =
      l.circle (l.u.stage n) (l.speed (l.u.m n)) := by
  obtain ⟨d, hd⟩ := exists_nat_gt (h.height 0)
  refine l.u.horizon.surj ⟨d, .of_forall fun n => ?_⟩
  obtain ⟨a, e⟩ := l.clears .toX (r:=(d:ℚ≥0)) (by rwa [NNRat.cast_natCast])
    1 ((p:ℕ)^l.u.m n)
  have e : h.toPunct a = h.toPunct (l.w d) * l.speed (l.u.m n) := e
  refine ⟨l.hoop _ a, ?_⟩
  change l.rim (l.u.stage n) a =
    l.rim _ h.X ^ d * _
  rw [← circle_of, e, map_mul, circle_of, w_nat, map_pow]

@[no_expose] def spin := l.fit.choose

lemma proj_spin (n) : l.u.horizon.proj n l.spin =
    l.circle (l.u.stage n) (l.speed (l.u.m n)) := l.fit.choose_spec n

abbrev arc (o : Dir) := (l.u.arc o).comp (algebraMap (AInf p) _)

lemma arc_mul : l.arc .toX (z p) * l.spin = l.arc .toY (z p) := by
  apply l.u.horizon.inj
  intro n
  rw [map_mul, proj_spin, arc, arc, RingHom.comp_apply, RingHom.comp_apply,
    Band.proj_arc, Band.proj_arc, Band.segment_ainf, Band.segment_ainf]
  have e := congrArg (l.circle (l.u.stage n)) (l.mul_speed (l.u.m n))
  rw [map_mul, circle_of, circle_of] at e
  exact e

lemma arc_u (a) : (p:l.u.horizon.B) ∣ l.arc .toX (uPow p a) - 1 := by
  have d : xi p 0 ∣ uPow p a - 1 := by
    have := d_dvd_uPow_sub p a
    rw [← zero_add (1:ℤ), ← d_mul_xi] at this
    exact (dvd_mul_left ..).trans this
  rw [← map_one (l.arc _), ← map_sub]
  refine dvd_trans ?_ (map_dvd _ d)
  apply l.u.horizon.dvd_p_of_local
  refine .of_forall fun n => ?_
  obtain ⟨b, e⟩ := (l.u.assoc_xi n .toX).dvd
  rw [arc, RingHom.comp_apply, Band.proj_arc, Band.segment_ainf, phi_zpow_xi,
    zero_add, e, map_mul, map_natCast]
  exact ⟨_, ⟨b, rfl⟩, rfl⟩

lemma spin_near [IsLocalRing S] [IsAdicComplete (pIdeal p S) S]
    (hs : IsRegular (p:S)) (f : l.u.horizon.B →+* S)
    {g} (hg : l.u.Near (l.u.shadow f) g) :
    f l.spin = f (l.arc .toX (uPow p (kappa p g))) := by
  have hx : f (l.arc .toY (z p)) = f (l.arc .toX (g • z p)) := by
    rw [arc, arc, RingHom.comp_apply, RingHom.comp_apply, hg.arc_eq hs,
      ← algebraMap.smul']
  have unit : IsUnit (algebraMap S (InvertP p S) (f (l.arc .toX (z p)))) := by
    rw [← InvertP.map_algebraMap]
    exact l.u.unit_arc_z.map _
  rw [smul_z, map_mul, ← arc_mul, map_mul, map_mul] at hx
  exact InvertP.injective p hs (unit.mul_left_cancel (by rw [← map_mul, hx, map_mul]))

lemma spin_dvd : (p : l.u.horizon.B) ∣ l.spin - 1 := by
  rw [← pow_one (p : l.u.horizon.B)]
  apply dvd_by_local l.u.horizon.regular_p
  intro S _ _ _ hs f
  obtain ⟨g, _, hg⟩ := l.labels.covered.exists_label f
  rw [pow_one, map_sub, spin_near _ hs f hg, ← map_sub, ← map_natCast f]
  exact map_dvd _ (l.arc_u _)

/-- The "limsup norm" bound puts late terms near one. -/
lemma late : ∀ᶠ n in atTop, Nonempty (l.Mark (l.u.stage n) (l.u.m n)) := by
  obtain ⟨q, e⟩ := l.spin_dvd
  obtain ⟨d, hd⟩ := l.u.horizon.fits q
  filter_upwards [hd, l.u.cofinal_a.eventually (eventually_ge_atTop (d*2))] with n hn le
  obtain ⟨c, hc⟩ := hn
  let w := l.u.hoop n h.X ^ d
  obtain ⟨b, hb⟩ : w^2 ∣ (p:l.u.HoopN n) := by
    rw [← pow_mul]
    exact l.u.dvd_of_le n le
  refine ⟨w*b*c+1, NearOne.of_dvd_pow ?_, ?_⟩
  · rw [add_sub_cancel_right]
    refine dvd_trans ?_ (pow_dvd_pow _ p.2.two_le)
    exact ⟨b*c^2, by rw [hb]; ring⟩
  rw [← proj_spin, map_add, map_one, ← sub_eq_iff_eq_add,
    ← map_one (l.u.horizon.proj n), ← map_sub, e, map_mul, map_natCast]
  rw [map_mul, hc]
  rw [← map_natCast (l.u.inc n), hb, pow_two, mul_assoc, map_mul]
  unfold w
  rw [map_pow, mul_left_comm _ _ (l.u.horizon.proj n q)]
  exact mul_assoc ..

lemma fit_log :
    ∃ t, ∀ n, l.u.horizon.proj n t =
      (p:l.u.rimN n)^l.u.m n * l.u.rim _ (l.b (l.u.stage n)) := by
  refine l.u.horizon.surj (l.u.horizon.fits_of_mem ?_)
  filter_upwards [l.late] with n hn
  obtain ⟨a⟩ := hn
  refine ⟨a.log, ?_⟩
  rw [← a.rim_b, map_mul, map_pow, map_natCast]

def shift : l.u.Shift where
  b := l.b
  res := l.res_b
  phase := l.fit_log.choose
  proj := l.fit_log.choose_spec

lemma phase_error (n : ℕ) :
    (p:l.u.horizon.B)^(2*n-1) ∣
      l.spin^((p:ℕ)^n)-1 - (p:l.u.horizon.B)^n*l.shift.phase := by
  refine l.u.horizon.dvd_of_local (fun i => by
    rw [map_pow, map_natCast]; exact (Rim.p_unit ..).pow _) 0 ?_
  filter_upwards [l.late] with i hi
  obtain ⟨a⟩ := hi
  obtain ⟨b, e⟩ := a.near.dvd_error (l.reg _) n
  have v : l.u.horizon.proj i l.shift.phase = l.u.inc i a.log := by
    have := a.rim_b
    rw [map_mul, map_pow, map_natCast] at this
    rw [l.shift.proj]; exact this
  refine ⟨_, ⟨b, rfl⟩, ?_⟩
  simp only [pow_zero, one_mul, map_sub, map_one, map_pow, map_mul, map_natCast, v,
    proj_spin, a.eq]
  have := congrArg (l.u.inc i) e
  simp only [map_sub, map_one, map_pow, map_mul, map_natCast] at this
  exact this

lemma phase_near [IsLocalRing S] [IsAdicComplete (pIdeal p S) S]
    (hs : IsRegular (p:S)) (f : l.u.horizon.B →+* S)
    {g} (hg : l.u.Near (l.u.shadow f) g) :
    f l.shift.phase = f (l.u.arc .toX (kappa p g • ACris.t p)) := by
  rw [← ACris.log_uPow, ← RingHom.comp_apply]
  refine adic_eq (p:S) fun n => ?_
  have d₁ := map_dvd_p p f (l.phase_error (n+1))
  have d₂ := map_dvd_p p (f.comp (l.u.arc .toX))
    ((ACris.nearOne_uPow p (kappa p g)).dvd_error (ACris.regular_p p) (n+1))
  simp only [map_sub, map_pow, map_one, map_mul, map_natCast] at d₁ d₂
  rw [spin_near _ hs f hg] at d₁
  have d := dvd_sub d₂ d₁
  simp only [RingHom.comp_apply, arc] at d
  rw [sub_sub_sub_cancel_left, ← mul_sub, show 2*(n+1)-1 = n+1+n by omega,
    pow_add, (hs.pow _).left.dvd_cancel_left] at d
  exact d

/-! ## Jet logarithm -/

open BDRPlus (lambdaArg)

variable (c : Cut p)
  {i : ℤ} {x y : BDRPlus p →+* S}
  (f : l.u.H c →+* S)
  (t : l.u.Twin i (f.comp (l.u.hole c)) x y)

private lemma nil_tail {a : S} (h : IsNilpotent a) :
    ∀ᶠ n : ℕ in atTop, a^n = 0 := by
  obtain ⟨n, hn⟩ := h
  exact (eventually_ge_atTop n).mono fun _ le => pow_eq_zero_of_le le hn

private lemma lambda_nil (hx : IsNilpotent (x (BDRPlus.t p))) (m : ℕ) :
    IsNilpotent (x (lambdaArg p)^m - 1) := by
  refine (nilradical S).mem_of_dvd ?_ hx
  rw [← map_pow, ← map_one x, ← map_sub]
  apply map_dvd
  rw [← Ideal.mem_span_singleton, BDRPlus.span_t, BDRPlus.mem_maximalIdeal_iff, map_sub,
    map_pow, BDRPlus.θ_lambdaArg, one_pow, map_one, sub_self]

private lemma lambda_log (hx : IsNilpotent (x (BDRPlus.t p))) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, logJet n (x (lambdaArg p)^((p:ℕ)^r)) =
      x ((p : BDRPlus p)^r * BDRPlus.lambda p) := by
  filter_upwards [nil_tail hx, nil_tail (lambda_nil hx 1)] with n hn hex
  rw [pow_one] at hex
  have h := BDRPlus.log_spec (BDRPlus.θ_lambdaArg p) n
  rw [← BDRPlus.span_t, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  have hh := map_dvd x h
  have u : NatUnits (BDRPlus p) := natUnits ℚ_[p]
  rw [map_pow, hn, zero_dvd_iff, map_sub, map_logJet u, sub_eq_zero] at hh
  rw [logJet_pow (u.map x) hex, map_mul, map_pow, map_natCast, BDRPlus.lambda, hh, Nat.cast_pow]


private lemma leg_arg (i : ℤ) (m r : ℕ) (e : i + r = m) :
    legPlus p i ((phi ^ (m:ℤ)) (z p)) =
      algebraMap _ (BDRPlus p) (z p) ^ ((p:ℕ)^r) := by
  change algebraMap _ _ ((phi ^ (-i)) _) = _
  rw [← RingAut.mul_apply, ← zpow_add, show -i + (m:ℤ) = r by omega,
    ← zPow_one, phi_zpow_zPow, one_mul, zpow_natCast, ← Nat.cast_pow, zPow_nat,
    map_pow, zPow_one]

include t

private lemma log_ratio (m r : ℕ) (e : i + r = m) :
    x (lambdaArg p) ^ ((p:ℕ)^r) * f (l.hole c (l.speed m)) =
    y (lambdaArg p) ^ ((p:ℕ)^r) := by
  rw [BDRPlus.lambdaArg, mul_comm (algebraMap _ (BDRPlus p) (z p)),
    ← map_pow, ← map_pow, mul_pow, ← leg_arg i m r e,
    map_mul, map_mul, map_pow, map_pow, t.rat, mul_assoc]
  congr 1
  rw [← Dir.dest_toX x y]
  rw [t.leg, ← Dir.dest_toY x y, t.leg, RingHom.comp_apply,
    ← map_mul, ← hole_of, ← map_mul, Band.face, Dir.dest_toX, l.mul_speed, hole_of]
  rfl

lemma log_twin :
    f (l.b c) = y (logLeg p i) - x (logLeg p i) := by
  obtain ⟨m, ⟨a⟩, hm⟩ := ((l.marks c).and (eventually_ge_atTop i.toNat)).exists
  obtain ⟨r, e⟩ : ∃ r : ℕ, i + r = m := ⟨((m:ℤ)-i).toNat, by omega⟩
  have px : IsNilpotent (x (BDRPlus.t p)) := t.nil_t .toX
  have py : IsNilpotent (y (BDRPlus.t p)) := t.nil_t .toY
  have he := l.log_ratio c f t m r e
  have hx := lambda_nil px ((p:ℕ)^r)
  have hy := lambda_nil py ((p:ℕ)^r)
  have hv : IsNilpotent (f (l.hole c (l.speed m)) - 1) := by
    rw [← sub_sub_sub_cancel_left _ _ (y (lambdaArg p)^((p:ℕ)^r))]
    refine (nilradical S).sub_mem hy ?_
    rw [← he, ← sub_one_mul]
    exact Ideal.mul_mem_right _ _ hx
  obtain ⟨n, hn, hxn, hyn, hx', hy'⟩ := ((nil_tail hv).and ((nil_tail hx).and
    ((nil_tail hy).and ((lambda_log px r).and (lambda_log py r))))).exists
  have nu : NatUnits (l.u.H c) := (inv_natUnits p).map (l.u.punct c)
  have pu : IsUnit (p:S) := by rw [← map_natCast f]; exact (Hole.unit_p ..).map f
  have scale : p^r * BDRPlus.lambda p = p^m * logLeg p i := by
    rw [logLeg, ← mul_assoc]
    simp only [← map_natCast (algebraMap ℚ_[p] (BDRPlus p)), ← map_pow, ← map_mul]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀, show (m:ℤ) + -i = r by omega]
    exact_mod_cast p.2.ne_zero
  have d := map_dvd f (a.congr n)
  rw [map_pow, map_sub, map_one, hn, zero_dvd_iff, map_sub, map_logJet nu,
    map_mul, map_pow, map_natCast, sub_eq_zero] at d
  rw [← he, logJet_mul (nu.map f) hxn hn (by rwa [he]), ← d, hx',
    scale, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast] at hy'
  exact (pu.pow m).mul_left_cancel (by rw [mul_sub, ← hy', add_sub_cancel_left])

omit t

lemma true_log : l.shift.TrueLog where
  twin := by intro c i hi S _ f x y t; exact l.log_twin _ f t
  arc hs f _ hg := l.phase_near hs f hg

lemma pole_shift {r : ℚ≥0} (hr : h.height 0 < r) :
    l.shift.Pole (l.w r) c := l.pole c hr

end Bank
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
