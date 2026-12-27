module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Bank.Spectrum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kappa

/-!
# Crossing from the spectral estimate to the logarithm

For the ratio, we first show that high p-power powers are near
one spectrally, and hence still higher ones are near one in
the circle itself.

We form the log scaled correspondingly, descending from the
circle to the punctured disk with a uniform pole bound on
all powers. The approximants used to do this are compatible,
so the log is compatible too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open BSD.P3 Common.Hodge AInf Function Filter

variable {p : Nat.Primes} {h : EdgeProfile p}
  {S : Type} [CommRing S]

namespace Bank
variable (l : Bank h)

variable (c : Cut p)

/-- Base ratio to the p^m power. -/
def speed (m : ℕ) := l.v .toX 1 ^ ((p:ℕ)^m)

lemma power_speed (m n : ℕ) :
    l.speed m ^ ((p:ℕ)^n) = l.speed (m+n) := by
  rw [speed, ← pow_mul, ← pow_add]; rfl

lemma mul_speed (m : ℕ) :
    h.toPunct (l.u.x ((phi ^ (m:ℤ)) (z p))) * l.speed m =
    h.toPunct (l.u.y ((phi ^ (m:ℤ)) (z p))) := by
  rw [← zPow_one, phi_zpow_zPow, one_mul, zpow_natCast, ← Nat.cast_pow, zPow_nat,
    ← zPow_one, map_pow, map_pow, speed, ← mul_pow, map_pow, map_pow]
  exact congrArg (· ^ _) (l.mul_v .toX 1)
lemma reg : IsRegular (p : l.u.C c) := Hoop.reg p _ (l.u.pair_rad c)

lemma spectral_speed (m : ℕ) (hm : c.j ≤ m) :
    ∃ t ∈ Rainbow.pb p, l.circle c (l.speed m) = (p:l.u.Rm c)*t + 1 := by
  obtain ⟨t, et⟩ := (Rim.p_unit ..).dvd (a:=l.circle c (l.speed m)-1)
  refine ⟨t, Rainbow.mem_global p ?_, sub_eq_iff_eq_add.mp et⟩
  intro S _ _ f
  obtain ⟨g, hg⟩ := h.exists_focused (f.comp (l.circle c))
  let a := kappa p (WeilGroup.gal g)
  let x := (l.rim c).comp l.u.x
  let y := (l.rim c).comp l.u.y
  let φ := phi (p:=p) ^ (m:ℤ)
  have sm : x (φ (z p)) * l.circle c (l.speed m) = y (φ (z p)) := by
    simpa [x, y, φ, circle_of] using congrArg (l.circle c) (l.mul_speed m)
  have unit : IsUnit (x (φ (z p))) := by
    rw [← zPow_one, phi_zpow_zPow]
    exact l.unit_w c _
  obtain ⟨k, ek⟩ := isUnit_iff_exists_inv'.mp unit
  obtain ⟨b, hb, eb⟩ := l.arbitrary c f hg (φ (z p)) k
  change k * (y _ - x _) = _ at eb
  rw [← phi_zpow_smul, smul_z, map_mul, map_mul, ← sm, ← mul_sub,
    ← mul_assoc, ek, one_mul] at eb
  have d : xi p m ∣ φ (uPow p a) - 1 := by
    rw [← map_one φ, ← map_sub]
    have h := d_dvd_uPow_sub p a
    rw [← zero_add (1:ℤ), ← d_mul_xi] at h
    have := map_dvd φ ((dvd_mul_left _ _).trans h)
    rwa [phi_zpow_xi, zero_add] at this
  let X := (l.hoop c).comp l.u.x
  obtain ⟨q, eq⟩ := (associated_p X (Hoop.assoc ..).dvd (c.lt hm)).dvd.trans (map_dvd X d)
  have eq' : x (φ (uPow p a)) - 1 = p*Rainbow.inc p q := by
    rw [← map_one x, ← map_sub]
    change Rainbow.inc p (X _) = _
    rw [eq, map_mul, map_natCast]
  rw [show t = b + Rainbow.inc p q from (Rim.p_unit ..).mul_left_cancel (by
    rw [← et, mul_add, ← eb, ← eq', sub_add_sub_cancel])]
  exact add_mem hb (Rainbow.le_localize p f (Rainbow.inc_mem p q))

/-- An integer speed for which the integral logarithm applies. -/
structure Mark (m : ℕ) where
  x : l.u.C c
  near : NearOne p x
  eq : l.circle c (l.speed m) = Rim.inc p _ x

namespace Mark
variable {l c} {m : ℕ} (a : Mark l c m)

def higher (n : ℕ) : Mark l c (m+n) where
  x := a.x ^ ((p:ℕ)^n)
  near := a.near.pow _
  eq := by rw [← power_speed, map_pow, a.eq, map_pow]

end Mark

lemma marks : ∀ᶠ m in atTop, Nonempty (Mark l c m) := by
  obtain ⟨t, ht, e⟩ := l.spectral_speed c c.j.toNat (by omega)
  obtain ⟨n, y, d, ey⟩ := Rainbow.powers _ (l.reg c) ht
  let a : Mark l c (c.j.toNat+n) := ⟨y, NearOne.of_dvd d, by
    rw [← power_speed, map_pow, e]; exact ey.symm⟩
  filter_upwards [eventually_ge_atTop (c.j.toNat+n)] with m hm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨a.higher i⟩

lemma clears_speed {r : ℚ≥0} (hr : h.height 0 < r) (m n : ℕ) :
    l.u.hole c (l.w r) * l.hole c (l.speed m) ^ n ∈ (l.u.punct c).range := by
  obtain ⟨a, e⟩ := l.clears .toX hr 1 ((p:ℕ)^m * n)
  rw [pow_mul] at e
  exact ⟨l.u.of c a, by
    rw [← hole_of, ← map_pow, ← map_mul]
    exact (l.hole_of c a).symm.trans (congrArg _ e)⟩

namespace Mark
variable {l c} {m : ℕ} (a : Mark l c m)

def log := iLog p a.x

lemma log_higher (n : ℕ) :
    (a.higher n).log = p^n * a.log := by
  change iLog _ _ = _ * iLog _ _
  rw [higher, iLog_pow (l.reg c) a.near, Nat.cast_pow]

lemma log_eq (b : Mark l c m) : a.log = b.log :=
  congrArg (iLog p) (Rim.inj _ _ (l.u.pair_rad c) (a.eq.symm.trans b.eq))

def Has (q : l.u.H c) : Prop :=
  l.u.rim c (p^m * q) = Rim.inc p _ a.log

lemma has_iff (q) (n : ℕ) :
    (a.higher n).Has q ↔ a.Has q := by
  rw [Has, log_higher, pow_add, mul_comm (_ ^ m), mul_assoc, map_mul,
    map_pow, map_natCast, map_mul (Rim.inc ..), map_pow, map_natCast]
  exact ⟨((Rim.p_unit ..).pow n).mul_left_cancel, fun h => congrArg _ h⟩

lemma has_transfer {m' : ℕ} (b : Mark l c m') {q} (h : a.Has q) :
    b.Has q := by
  have h := (a.has_iff q m').mpr h
  refine (b.has_iff q m).mp ?_
  generalize a.higher m' = a' at h
  generalize b.higher m = b'
  revert b'
  rw [add_comm m']
  intro b'
  rwa [Has, b'.log_eq a']

end Mark

private lemma exists_log :
    ∃ q, ∀ (m : ℕ) (a : Mark l c m), a.Has q := by
  obtain ⟨m, ⟨a⟩⟩ := (l.marks c).exists
  obtain ⟨r, hr⟩ := width h
  obtain ⟨x, hx, _⟩ := Hole.log _ _ (l.u.pair_rad c) _ (l.u.unit_hole c r)
    _ (l.clears_speed c hr m) a.near a.eq
  obtain ⟨q, rfl⟩ := ((Hole.unit_p ..).pow m).dvd (a:= x)
  exact ⟨q, fun _ b => a.has_transfer b hx⟩

/-- Logarithm of y(z)/x(z). -/
@[no_expose] def b := (l.exists_log c).choose

lemma Mark.rim_b {l : Bank h} {c : Cut p} {m : ℕ} (a : Mark l c m) :
    l.u.rim c (p^m * l.b c) = Rim.inc p _ a.log :=
  (l.exists_log c).choose_spec m a

lemma Mark.congr {l : Bank h} {c : Cut p} {m : ℕ} (a : Mark l c m) (n : ℕ) :
    let v := l.hole c (l.speed m)
    (v-1)^n ∣ p^m * l.b c - logJet n v := by
  obtain ⟨r, hr⟩ := width h
  obtain ⟨q, hq, _, e⟩ := Hole.log _ _ (l.u.pair_rad c) _ (l.u.unit_hole c r)
    _ (l.clears_speed c hr m) a.near a.eq
  rw [Hole.rim_inj _ _ (l.u.pair_rad c) (a.rim_b.trans hq.symm)]
  exact e n

lemma pole {r : ℚ≥0} (hr : h.height 0 < r) (n : ℕ) :
    l.u.hole c (l.w r) * l.b c ^ n ∈ (l.u.punct c).range := by
  obtain ⟨m, ⟨a⟩⟩ := (l.marks c).exists
  obtain ⟨q, hq, cl, _⟩ := Hole.log _ _ (l.u.pair_rad c) _ (l.u.unit_hole c r)
    _ (l.clears_speed c hr m) a.near a.eq
  obtain ⟨x, hx⟩ := cl n
  rw [← Hole.rim_inj _ _ (l.u.pair_rad c) (a.rim_b.trans hq.symm),
    mul_pow, mul_left_comm] at hx
  obtain ⟨y, rfl⟩ := (((Disc.unit ..).pow m).pow n).dvd (a:=x)
  rw [map_mul, map_pow, map_pow, map_natCast] at hx
  exact ⟨y, (((Hole.unit_p ..).pow m).pow n).mul_left_cancel hx⟩

/-! ## Restriction -/

abbrev ball := Ball p (l.u.rad c)
abbrev inBall := Ball.of p (l.u.rad c)
abbrev enter := (l.u.punct c).comp (Disc.inc p (l.u.rad c))
abbrev hoopBall := Hoop.ball p (l.u.rad c)

lemma cleared {m : ℕ} (a : Mark l c m) {r : ℚ≥0} (hr : h.height 0 < r) :
    ∃ z, l.enter c z = l.u.hole c (l.w r) * (p^m * l.b c) ∧ l.hoopBall c z = l.hoop c (l.w r) * a.log := by
  obtain ⟨x, hx⟩ := l.pole c hr 1
  rw [pow_one] at hx
  let y := p^m*x
  have ey : l.u.punct c y = l.u.hole c (l.w r) * (p^m * l.b c) := by
    unfold y
    rw [map_mul, map_pow, map_natCast, hx, mul_left_comm]
  have e : Rim.inc p _ (l.hoop c (l.w r)*a.log) = Rim.disc p _ y := by
    rw [← Hole.rim_disc, ey, map_mul, map_mul, Hole.rim_of, a.rim_b]
    rfl
  obtain ⟨z, hz⟩ := Rim.disc_mem _ _ (l.u.pair_rad c) ⟨_, e⟩
  rw [← hz] at ey e
  exact ⟨z, ey, Rim.inj _ _ (l.u.pair_rad c) ((Rim.disc_inc ..).symm.trans e.symm)⟩

private lemma approx {m : ℕ} (a : Mark l c m) (n : ℕ)
    {r : ℚ≥0} {z : l.ball c} (ez : l.hoopBall c z = l.hoop c (l.w r)*a.log)
    (x : h.R) (ex : h.toPunct x = h.toPunct (l.w r) * l.speed (m+n)) :
    (p : l.ball c)^(2*n-1) ∣ l.inBall c (x-l.w r) - p^n*z := by
  apply Hoop.exactP p _ (l.u.pair_rad c)
  have hx : l.hoop c x = l.hoop c (l.w r) * a.x ^ ((p:ℕ)^n) := by
    apply Rim.inj _ _ (l.u.pair_rad c)
    rw [map_mul, map_pow, ← a.eq]
    change l.rim c x = l.rim c _ * _
    rw [← circle_of, ← circle_of l c (l.w r), ex,
      map_mul, ← power_speed, map_pow]
  rw [map_sub, map_mul, map_pow, map_natCast, ez]
  change _ ∣ l.hoop c (x-l.w r) - _
  rw [map_sub, hx, ← mul_sub_one, mul_left_comm (_ ^ n), ← mul_sub]
  exact dvd_mul_of_dvd_right (a.near.dvd_error (l.reg c) n) _

lemma res_b {c d : Cut p} (le : d.a ≤ c.a) : l.u.resH le (l.b c) = l.b d := by
  obtain ⟨m, ⟨a⟩, ⟨a'⟩⟩ := ((l.marks c).and (l.marks d)).exists
  obtain ⟨r, hr⟩ := width h
  obtain ⟨z, hz, ez⟩ := l.cleared c a hr
  obtain ⟨z', hz', ez'⟩ := l.cleared d a' hr
  let j := Disc.mapInt p (l.u.rad c) _ (RingHom.id _) (l.u.dvd_rad le)
  have e : j z = z' := by
    refine adic_eq (p : l.ball d) fun n => ?_
    obtain ⟨x, hx⟩ := l.clears .toX hr 1 ((p:ℕ)^(m+(n+1)))
    have d₁ := map_dvd_p p j (l.approx c a (n+1) ez x hx)
    unfold j at d₁
    rw [map_sub, Disc.mapInt_of, RingHom.id_apply, map_mul, map_pow, map_natCast] at d₁
    have t := dvd_sub (l.approx d a' (n+1) ez' x hx) d₁
    rwa [sub_sub_sub_cancel_left, ← mul_sub,
      show 2*(n+1)-1 = n+1+n by omega, pow_add,
      ((Ball.regular p _ (l.u.pair_rad d)).pow (n+1)).left.dvd_cancel_left] at t
  have t := congrArg (l.u.resH le) hz
  rw [map_mul, map_mul, map_pow, map_natCast, Band.resH_hole,
    enter, RingHom.comp_apply, Band.resH_punct, Band.res,
    Disc.res, Disc.map_inc, e] at t
  exact ((Hole.unit_p ..).pow m).mul_left_cancel
    ((l.u.unit_hole d r).mul_left_cancel (t.symm.trans hz'))

end Bank
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
