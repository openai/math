module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant.Anchor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Tube motions and infinitesimal action on radiation

Finite motions on the spinor amplitude, their action on ADS qpackwall
tubes and radiation, holomorphic families. Then:

* Fourier intertwining of density and time generators.
* Angular rate in longitude gauge; exact induced phase.
* The resulting action at spin weight, also everywhere off the
  coordinate chart (by equatorial support).
* Assembly of TubeTheory and ExpandedTheory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

section
open ZoomCalc KSpin

variable [Zoom] {p q : ℝ} {x y : Rad}

/-! ## Interactions -/

theorem rspin_one (x : Rad) : rspin 1 x = x := by
  funext z i
  simp [rspin, spin_one]

theorem rspin_mul (r b : KS3) (x : Rad) :
    rspin (r * b) x = rspin r (rspin b x) := by
  funext z i
  simp [rspin, spin_mul]

theorem rflip_rspin (r : KS3) (x : Rad) :
    rflip (rspin r x) = rspin r (rflip x) := by
  funext z i
  simp only [rflip, rspin, spin_antip]

theorem rflip_rshift (t : K) (x : Rad) :
    rflip (rshift t x) = rshift t (rflip x) := by
  funext z i
  simp only [rflip, rshift, Pi.smul_apply, erg_antip]

theorem rflip_rdil (a : K) (x : Rad) :
    rflip (rdil a x) = rdil a (rflip x) := by
  funext z i
  simp only [rflip, rdil, Pi.smul_apply, kOrth_antip.linear.map_smul]

theorem rspin_rshift (r : KS3) (t : K) (x : Rad) :
    rspin r (rshift t x) = rshift t (rspin r x) := by
  funext z i
  simp only [rspin, rshift, erg_spin]

theorem rspin_rdil (r : KS3) (a : K) (x : Rad) :
    rspin r (rdil a x) = rdil a (rspin r x) := by
  funext z i
  simp only [rspin, rdil, (kOrth_spin _).linear.map_smul]

/-! ## General packets -/

theorem band_flip (hx : Band p x) : Band p (rflip x) :=
  .pi fun i => (kOrth_antip.band_comp hx).apply i.rev

theorem soft_flip (hx : SoftZ x) : SoftZ (rflip x) :=
  .pi fun i => (kOrth_antip.soft_comp hx).apply i.rev

theorem rflip_laws [IntegrationTheory] [LinChangeTheory] : TightMotion rflip where
  soft := soft_flip
  helic h := h.rflip
  kip {x y} hx hy := by
    rw [← kOrth_antip.kip2_comp hx hy]
    unfold kip2
    congr 1
    funext z
    simp only [kip_pi, Fin.sum_univ_two]
    exact add_comm ..
  band _ := band_flip
  rad _ hx :=
    ⟨band_flip hx.band, hx.helic.rflip, fun _ h => kOrth_antip.low_iff.mp
      (hx.annular _ fun e => h (by funext i; simp [rflip, e]))⟩
  price px z i := px (antip z) i.rev

theorem helic_spin (hx : helic x) (r : KS3) : helic (rspin r x) :=
  fun θ z i => by rw [rspin, spin_phase, hx, rspin]

theorem rad_spin (hx : RadBand p x) (r : KS3) : RadBand p (rspin r x) :=
  ⟨(kOrth_spin _).band_comp hx.band, helic_spin hx.helic r, fun _ h =>
    (kOrth_spin _).low_iff.mp (hx.annular _ h)⟩

theorem rspin_laws [IntegrationTheory] [LinChangeTheory] (r : KS3) :
    TightMotion (rspin r) where
  soft := (kOrth_spin r⁻¹).soft_comp
  helic h := helic_spin h r
  kip := (kOrth_spin r⁻¹).kip2_comp
  band _ := (kOrth_spin r⁻¹).band_comp
  rad _ h := rad_spin h r
  price px _ := px _

theorem kip_dil (a : K) (u v : Hel) :
    kip (a • u) (a • v) = a^2 • kip u v := by
  change kipLinear _ _ = a^2 • kipLinear u v
  rw [map_smul, map_smul, LinearMap.smul_apply, ← mul_smul, sq]

theorem helic_dil (hx : helic x) (a : K) : helic (rdil a x) := by
  intro θ z i
  simp only [rdil, Pi.smul_apply]
  rw [← phase_smul, hx, mul_smul_comm]

theorem soft_dil (hx : SoftZ x) {a : K} (ha : 0 < a) :
    SoftZ (rdil a x) :=
  (hx.dilate (K.sqrt_pos.mpr ha).ne').const_smul a

theorem rdil_laws [IntegrationTheory] {a : K} (ha : 0 < a) :
    MotionLaws (rdil a) where
  soft hx := soft_dil hx ha
  helic h := helic_dil h a
  kip {x y} hx hy := by
    have g := K.sqrt_pos.mpr ha
    have h := volumeZ_scale (hx.bilinear hy kipLinear).integrableZ g.ne'
    rw [abs_of_pos g, card_index_pi_k, Nat.card_fin, show K.sqrt a ^ 4 = ((K.sqrt a)^2)^2 from pow_mul _ 2 2,
      K.sq_sqrt ha.le] at h
    simp only [kip2, rdil, kip_dil, integralZ_smul]
    exact h

theorem tight_rdil [IntegrationTheory] {a : K} (ha : 0 < a) (pa : ExactPrice 0 a) :
    TightMotion (rdil a) := by
  have e : ExactPrice 0 (K.sqrt a) := by simpa using pa.sqrt ha.le
  have b {p x} (hx : Band p x) : Band p (rdil a x) := by
    have g := (hx.dilate e).const_smul a
    rw [add_zero, sub_zero] at g
    exact g
  refine ⟨rdil_laws ha, fun _ => b, fun _ h => ⟨b h.band, helic_dil h.helic _, ?_⟩,
    fun px z => (pa.price.smul (px _)).mono (zero_add _).ge⟩
  intro z hz g
  apply h.annular (K.sqrt a • z)
  · exact fun q => hz (by rw [rdil, q, smul_zero])
  · exact (e.price.smul_high g).mono (zero_add _).ge

theorem helic_shift (hx : helic x) (t : K) : helic (rshift t x) := by
  intro θ z i
  simp only [rshift, Pi.smul_apply, smul_eq_mul]
  rw [erg_phase, hx, mul_left_comm]

theorem shift_ne {t : K} {z : Sp} (h : rshift t x z ≠ 0) : x z ≠ 0 := by
  intro e
  exact h (by rw [rshift, e, smul_zero])

theorem shift_band [ElemTheory] (hx : PhaseBand p q x) {t : K}
    (hp : -p ≤ q) (ht : Price (p-q) t) :
    PhaseBand p q (rshift t x) where
  lifts := ((LiftsOn.const t).mul lifts_erg).phase.csmul hx.lifts
  support _ h := hx.support _ (shift_ne h)
  hol z := by
    by_cases hz : Price (-p) z
    · intro u a m
      have e (w) (g : w ∈ disc q z) : Price (-p) w := by
        rw [← sub_add_cancel w z]
        exact ((High.price g).mono hp).add hz
      refine (((Arc.const _).mul (arc_erg a)).phase ?_).smul' ((hx.hol z) a m)
      intro i hi
      rw [← mul_sub]
      exact (ht.mul (price_sub_erg (e _ (m hi)) (e _ (m zero_mem_delta))
        (High.sub_trans (m hi) (High.sub_symm (m zero_mem_delta))).price)).mono (by linarith)
    · refine (Hol.const 0).congr (fun w g => ?_)
      symm
      by_contra h
      apply hz
      rw [← sub_add_cancel z w]
      exact ((High.sub_symm g).price.mono hp).add (hx.support _ (shift_ne h))

theorem rshift_laws [ElemTheory] (t : K) : MotionLaws (rshift t) where
  soft hx := by
    obtain ⟨p, h⟩ := hx
    obtain ⟨b, g⟩ := exists_price t
    obtain ⟨q, j, k, l⟩ : ∃ q, p ≤ q ∧ -p ≤ q ∧ p-q ≤ b :=
      ⟨_, le_max_left _ (max (-p) (p-b)), (le_max_left ..).trans (le_max_right ..),
        sub_le_comm.mp ((le_max_right ..).trans (le_max_right ..))⟩
    exact (shift_band (h.mono le_rfl j) k (g.mono l)).softZ
  helic h := helic_shift h t
  kip _ _ := by simp only [kip2, rshift, kip_common]

theorem tight_rshift [ElemTheory] {t : K} (ht : Price 0 t) : TightMotion (rshift t) where
  toMotionLaws := rshift_laws t
  band hp hx := shift_band hx (by linarith) (by rwa [sub_self])
  rad hp hx :=
    ⟨shift_band hx.band (by linarith) (by rwa [sub_self]), helic_shift hx.helic _,
      fun _ h => hx.annular _ (shift_ne h)⟩
  price px z := ((Price.phase _).smul (px z)).mono (zero_add _).ge

/-! ## Arc and difference estimates -/

theorem arc_rshift [ElemTheory] {q : K → K} {x : K → Rad}
    (hx : ∀ t ∈ delta, Band p (x t))
    (dq : ∀ t ∈ delta, High (2*p) (q t - q 0))
    (aq : Arc q) (ax : Arc x) :
    Arc (fun t => rshift (q t) (x t)) := by
  intro z
  by_cases hz : Price (-p) z
  · refine ((aq.mul (Arc.const (erg z))).phase ?_).smul' (ax z)
    intro t ht
    rw [← sub_mul]
    exact ((dq t ht).price.mul (price_erg.mpr hz)).mono (by linarith)
  · exact (Arc.const 0).congr fun t ht => by
      dsimp only
      rw [rshift, (hx t ht).eq_zero hz, smul_zero]

theorem orth_conj : KOrth kconjQ := by
  intro u v
  rw [pairZ_spIP, spIP_re, pairZ_spIP, spIP_re, dot_kconjQ]

theorem arc_inv {r : K → KS3} (a : Arc r) : Arc (fun t => (r t)⁻¹) :=
  KSph.arc_iff.mpr (orth_conj.free.arc (KSph.arc_iff.mp a))

theorem price_inv_sub {r s : KS3} (g : Price p (r.1-s.1)) :
    Price p (r⁻¹.1 - s⁻¹.1) := by
  rw [KS3.val_inv, KS3.val_inv, ← orth_conj.free.sub]
  exact orth_conj.free.price g

theorem high_inv_sub {r s : KS3} (g : High p (r.1-s.1)) :
    High p (r⁻¹.1 - s⁻¹.1) :=
  let ⟨_, a, e⟩ := g
  ⟨_, a, price_inv_sub e⟩

section
variable [ArcTheory]

theorem price_sub_rspin {a b : ℝ} (hx : Band p x) (px : Price a x)
    {r r' : KS3} (pr : Price b (r.1-r'.1)) :
    Price (a+b-2*p) (rspin r x - rspin r' x) := by
  intro z
  simp only [Pi.sub_apply, rspin]
  by_cases hz : Price (-p) z
  · exact (hx.price_sub px (price_sub_spin (price_inv_sub pr) hz (by simp))).mono (by linarith)
  · have e (s : KS3) := hx.eq_zero ((kOrth_spin s).price_iff.not.mpr hz)
    rw [e, e, sub_self]
    exact .zero

theorem arc_read {x : K → Rad} (hx : ∀ t ∈ delta, Band p (x t)) (ax : Arc x)
    {z : K → Sp} (az : Arc z) (g : ∀ t ∈ delta, z t ∈ disc p (z 0)) :
    Arc (fun t => x t (z t)) := by
  have h : Hol (Function.uncurry x) (delta ×ˢ disc p (z 0)) :=
    hol_prod (fun t ht => (hx t ht).hol _) (fun w _ => (ax w).hol)
  exact h (Arc.id.pair az) (fun t ht => ⟨ht, g t ht⟩)

theorem arc_rspin {r : K → KS3} {x : K → Rad}
    (hx : ∀ t ∈ delta, Band p (x t))
    (dr : ∀ t ∈ delta, High (2*p) ((r t).1 - (r 0).1))
    (ar : Arc r) (ax : Arc x) :
    Arc (fun t => rspin (r t) (x t)) := by
  intro z
  by_cases hz : Price (-p) z
  · refine arc_read hx ax (arc_spin (arc_inv ar) (.const z)) ?_
    intro t ht
    obtain ⟨_, h, g⟩ := high_inv_sub (dr t ht)
    exact ⟨_, by linarith, price_sub_spin g hz (by simp)⟩
  · exact (Arc.const 0).congr fun t ht =>
      ((hx t ht).eq_zero ((kOrth_spin _).price_iff.not.mpr hz)).symm

theorem arc_zoom {b : K → K} {x : K → Rad}
    (hx : ∀ t ∈ delta, Band p (x t)) (ax : Arc x)
    (ab : Arc b) (h : ∀ t ∈ delta, ExactPrice 0 (b t))
    (g : ∀ t ∈ delta, High (2*p) (b t - b 0)) (z : Sp) :
    Arc (fun t => x t (b t • z)) := by
  by_cases hz : Price (-p) z
  · refine arc_read hx ax (ab.smul (.const z)) ?_
    intro t ht
    change High p (_ - _)
    rw [← sub_smul]
    exact ((g t ht).smul_price hz).mono (by linarith)
  · refine (Arc.const 0).congr fun t ht => ((hx t ht).eq_zero (fun e => hz ?_)).symm
    rw [← inv_smul_smul₀ (h t ht).low.ne_zero z]
    exact (((h t ht).inv.price).smul e).mono (by linarith)

theorem arc_rdil [ElemTheory] (hp : 0 ≤ p) {a : K → K} {x : K → Rad}
    (hx : ∀ t ∈ delta, Band p (x t)) (ha : 0 < a 0)
    (da : ∀ t ∈ delta, High (2*p) (a t / a 0 - 1))
    (aa : Arc a) (ax : Arc x) :
    Arc (fun t => rdil (a t) (x t)) := by
  let b := fun t => a t / a 0
  have g0 : b 0 = 1 := div_self ha.ne'
  have g (t) (ht : t ∈ delta) : High 0 (b t - 1) :=
    (da t ht).mono (by linarith)
  have e (t) (ht : t ∈ delta) : ExactPrice 0 (b t) := by
    simpa using ExactPrice.one.add (g t ht)
  have h (t) (ht : t ∈ delta) : 0 ≤ b t :=
    (move_pos zero_lt_one ExactPrice.one.low (g t ht)).le
  have u (t) (ht : t ∈ delta) : ExactPrice 0 (K.sqrt (b t)) := by
    simpa using (e t ht).sqrt (h t ht)
  have v (t) (ht : t ∈ delta) : High (2*p) (K.sqrt (b t) - K.sqrt (b 0)) := by
    rw [g0]
    exact (high_sub_sqrt zero_le_one (h t ht) ExactPrice.one.low (da t ht)).mono (by linarith)
  have ab : Arc b := by
    unfold b
    simp only [div_eq_mul_inv]
    exact aa.mul (.const _)
  intro z
  refine (aa.smul (arc_zoom hx ax (arc_sqrt ab e) u v (K.sqrt (a 0) • z))).congr ?_
  intro t ht
  dsimp only
  rw [smul_smul, ← K.sqrt_mul (h t ht), show b t * a 0 = a t from div_mul_cancel₀ _ ha.ne']
  rfl

end

/-! ## Covariance formulas -/

theorem antip_pt (r : KS3) (E φ v : K) :
    antip (polarPt r (E, φ, v)) = polarPt r (E, φ-K.pi, -v) := by
  rw [polarPt_eq, polarPt_eq, kOrth_antip.linear.map_smul]
  simp only [polarUnit, ← spin_antip, antip_lonSp]

theorem polar_flip (h : helic x) (r : KS3) (E φ v : K) (i : Fin 2) :
    polar r (rflip x) (E, φ, v) i =
      polar r x (E, φ+K.pi, -v) i.rev := by
  rw [show φ+K.pi = (φ-K.pi)+2*K.pi*1 by karith,
    polar_periodic h _ _ _ _ IntK.one, polar_eq, polar_eq]
  simp only [Pi.smul_apply, rflip, antip_pt]

theorem radiation_rflip (r : KS3) (hx : helic x) (t φ z : K) (j : Fin 2) :
    radiation r (rflip x) (t, φ, z) j =
      radiation r x (t, φ + K.pi, -z) j.rev := by
  simp only [radiation, Pi.smul_apply, integralZ_apply, polar_flip hx]

theorem polar_spin (r b : KS3) (x : Rad) :
    polar r (rspin b x) = polar (b⁻¹*r) x := by
  funext y
  simp only [polar_eq, rspin, polarPt_eq, polarUnit, spin_mul,
    (kOrth_spin _).linear.map_smul]

theorem radiation_rspin (r b : KS3) (x : Rad) :
    radiation r (rspin b x) = radiation (b⁻¹*r) x := by
  rw [radiation_eq, radiation_eq, polar_spin]

theorem polar_az (r : KS3) (x : Rad) (θ E φ v : K) :
    polar (r * KS3.az θ) x (E, φ, v) = polar r x (E, φ+θ, v) := by
  simp only [polar_eq, polarPt_eq, polarUnit, spin_mul, spin_az_lonSp]

theorem radiation_az (r : KS3) (x : Rad) (θ t φ z : K) :
    radiation (r * KS3.az θ) x (t, φ, z) =
      radiation r x (t, φ+θ, z) := by
  simp only [radiation, polar_az]

theorem polar_shift (r : KS3) (x : Rad) (t : K) (u : Polar) :
    polar r (rshift t x) u = KC.phase (t*u.1) • polar r x u := by
  rw [polar_eq, polar_eq, rshift, smul_comm (gauge _)]
  change _ • polar r x u = _ • polar r x u
  by_cases e : polar r x u = 0
  · simp [e]
  · rw [erg_polarPt, max_eq_left (polar_ne.mp e).1.le]

theorem radiation_rshift (r : KS3) (x : Rad) (t₀ t φ z : K) :
    radiation r (rshift t₀ x) (t, φ, z) =
      radiation r x (t-t₀, φ, z) := by
  simp only [radiation, polar_shift, smul_smul, ← KC.phase_add,
    show ∀ E, -(t*E) + t₀*E = -((t-t₀)*E) from fun _ => by karith]

theorem pt_scale (r : KS3) {a : K} (ha : 0 < a) (E φ v : K) :
    K.sqrt a • polarPt r (E, φ, v) = polarPt r (a*E, φ, v) := by
  simp only [polarPt_eq, smul_smul, K.sqrt_mul ha.le]
  rw [mul_left_comm]

theorem polar_dil (r : KS3) (x : Rad) {a : K} (ha : 0 < a) (E φ v : K) :
    polar r (rdil a x) (E, φ, v) = K.sqrt a • polar r x (a*E, φ, v) := by
  simp only [polar_eq, rdil, pt_scale r ha, smul_smul, gauge_eq, K.sqrt_mul ha.le]
  congr 1
  karith [K.sq_sqrt ha.le * (K.sqrt (4*K.pi)*K.sqrt E)]

theorem radiation_rdil [ElemTheory] [FourierTheory] (r : KS3) (hx : RadNice x)
    {a : K} (ha : 0 < a) (t φ z : K) :
    radiation r (rdil a x) (t, φ, z) =
      (K.sqrt a)⁻¹ • radiation r x (t/a, φ, z) := by
  simp only [radiation_eq, project]
  have h := (match_nice r hx).left (φ, z)
  have e : reel (polar r (rdil a x)) (φ, z) =
      fun E => K.sqrt a • reel (polar r x) (φ, z) (a • E) :=
    funext fun E => polar_dil r x ha E φ z
  rw [e, fourierZ_smul_k, fourierZ_dilate h.lifts h.boundSupportZ ha.ne',
    card_k, pow_one, abs_of_pos ha, smul_smul, smul_eq_mul, ← div_eq_inv_mul]
  congr 1
  exact (eq_inv_of_mul_eq_one_left (by
    rw [mul_right_comm, ← sq, K.sq_sqrt ha.le, mul_inv_cancel₀ ha.ne']))

theorem arc_radiation_iff [ArcTheory] [ElemTheory] [FourierTheory]
    {s : K → RayRow}
    (hs : ∀ t ∈ delta, RowGood p (s t))
    (hr : Arc (fun t => (s t).r))
    (dr : ∀ t ∈ delta, High (2*p) ((s t).r.1 - (s 0).r.1))
    {x : K → Rad} (hx : ∀ t ∈ delta, Tube p (s t) (x t)) :
    Arc (fun t => radiation (s t).r (x t)) ↔ Arc x := by
  let y := fun t => rspin (s t).r⁻¹ (x t)
  have a (t) (ht : t ∈ delta) := rad (hx t ht) (hs t ht)
  have b (t) (ht : t ∈ delta) : RadBand p (y t) := rad_spin (a t ht) _
  have e (t) : radiation (s t).r (x t) = radiation 1 (y t) := by
    rw [show y t = rspin _ _ from rfl, radiation_rspin, inv_inv, mul_one]
  simp only [e]
  rw [arc_fixed_iff _ (fun t h => (b t h).nice)]
  constructor
  · intro h
    have l := arc_rspin (fun t g => (b t g).band) dr hr h
    simpa only [y, ← rspin_mul, mul_inv_cancel, rspin_one] using l
  · exact fun h => arc_rspin (fun t g => (a t g).band)
      (fun t g => high_inv_sub (dr t g)) (arc_inv hr) h

/-! ## Transport of tubes -/

variable {s s' : RayRow}

def paid (s : RayRow) (x : Rad) (u : Polar) : Film :=
  fun w => KC.phase (-s.τ * w.1 - s.G u.2.1 * w.2.1) • polar s.r x w

theorem paid_zero (s : RayRow) (x : Rad) (u w : Polar) :
    paid s x u w = 0 ↔ polar s.r x w = 0 := by
  simp [paid]

/-- A criterion to transport Tube holomorphy and support by an
explicit change of polar coordinates. -/
theorem transport_tube (hx : Tube p s x) (hy : ess y)
    (k : Polar → Polar)
    (c : ∀ u, Hol k (cell p s' u))
    (m : ∀ u, Set.MapsTo k (cell p s' u) (cell p s (k u)))
    (r : ∀ u, track p s (k u) → track p s' u)
    (e : ∀ u i, ∃ j σ, ∀ w, paid s' y u w i = σ * paid s x (k u) (k w) j) :
    Tube p s' y := by
  refine ⟨hy, ?_, ?_⟩
  · suffices ∀ u, polar s'.r y u ≠ 0 → track p s' u from fun _ _ _ => this _
    intro u h
    refine r u (hx.support _ _ _ ?_)
    intro g
    apply h
    apply (paid_zero _ _ u u).mp
    funext i
    obtain ⟨j, σ, b⟩ := e u i
    rw [b, (paid_zero ..).mpr g, Pi.zero_apply, mul_zero, Pi.zero_apply]
  · intro u
    change Hol (paid s' y u) (cell p s' u)
    have t : Hol (paid s x (k u)) (cell p s (k u)) := hx.hol (k u)
    intro w a g i
    obtain ⟨j, σ, b⟩ := e u i
    exact ((Arc.const σ).mul (((t.comp (c u) (m u)).apply j) a g)).congr
      (fun _ _ => (b _).symm)

theorem paid_apply (s : RayRow) (x : Rad) (u w : Polar) (i : Fin 2) :
    paid s x u w i = KC.phase (-s.τ * w.1 - s.G u.2.1 * w.2.1) * polar s.r x w i :=
  rfl

theorem rshift_tube [ElemTheory] (hx : Tube p s x) (t : K) :
    Tube p (s.shift t) (rshift t x) := by
  refine transport_tube hx ((rshift_laws t).ess hx.ess) id (fun _ => .id)
    (fun _ _ h => h) (fun _ h => h) (fun u i => ⟨i, 1, fun w => ?_⟩)
  simp only [paid_apply, RayRow.shift, polar_shift, Pi.smul_apply, smul_eq_mul, one_mul, id_eq]
  rw [← mul_assoc, ← KC.phase_add]
  congr 2
  karith

theorem rspin_tube (hx : Tube p s x) (b : KS3) :
    Tube p (s.rotate b) (rspin b x) := by
  refine ⟨⟨(kOrth_spin _).soft_comp hx.ess.1, helic_spin hx.ess.2 b⟩, ?_, ?_⟩
  · rw [polar_spin, show b⁻¹ * (s.rotate b).r = s.r from inv_mul_cancel_left ..]
    exact hx.support
  · rw [polar_spin, show b⁻¹ * (s.rotate b).r = s.r from inv_mul_cancel_left ..]
    exact hx.hol

theorem rdil_tube (hx : Tube p s x) {a : K} (ha : 0 < a) (pa : ExactPrice 0 a) :
    Tube p (s.dilate a) (rdil a x) := by
  refine transport_tube hx ⟨soft_dil hx.ess.1 ha, helic_dil hx.ess.2 a⟩
    (fun u => (a * u.1, u.2))
    (fun _ => ((Hol.const _).mul Hol.id.fst).pair Hol.id.snd)
    ?_ ?_ (fun u i => ⟨i, K.sqrt a, ?_⟩)
  · intro u w h
    refine ⟨?_, h.2⟩
    have g : High p ((w.1 - u.1) / (s.F 0 / a)) := h.1
    change High p ((a*w.1 - a*u.1) / _)
    rwa [← mul_sub, mul_comm a, ← div_div_eq_mul_div]
  · rintro u ⟨h, g⟩
    change Price (-p) (u.1 - s.F u.2.1 / a) ∧ Price (-p) (s.F 0 / a * u.2.2)
    constructor
    · rw [← mul_div_cancel_left₀ u.1 ha.ne', ← sub_div]
      exact (h.div pa.low).mono (by linarith)
    · rw [div_mul_eq_mul_div]
      exact (g.div pa.low).mono (by linarith)
  · rintro ⟨E, φ, v⟩
    simp only [paid_apply, RayRow.dilate, polar_dil _ _ ha, Pi.smul_apply, KC.smul_def]
    rw [show -(a*s.τ)*E = -s.τ*(a*E) by karith, mul_left_comm]

theorem rflip_tube (hs : RowGood p s) (hx : Tube p s x) :
    Tube p s (rflip x) := by
  have f (φ : K) : s.F (φ+K.pi) = s.F φ := by simpa using hs.periodF φ IntK.one
  have g (φ : K) : s.G (φ+K.pi) = s.G φ := by simpa using hs.periodG φ IntK.one
  refine transport_tube hx ⟨soft_flip hx.ess.1, hx.ess.2.rflip⟩
    (fun u => (u.1, u.2.1+K.pi, -u.2.2))
    (fun _ => Hol.id.fst.pair ((Hol.id.snd.fst.add (.const _)).pair Hol.id.snd.snd.neg))
    ?_ ?_ (fun u i => ⟨i.rev, KC.phase (s.G u.2.1 * K.pi), ?_⟩)
  · intro u w h
    refine ⟨h.1, ?_⟩
    change High p (w.2.1+K.pi-(u.2.1+K.pi), -w.2.2- -u.2.2)
    rw [add_sub_add_right_eq_sub, neg_sub_neg]
    exact h.2.fst.pair h.2.snd.sub_symm
  · intro u h
    simp only [track, f, mul_neg] at h
    exact ⟨h.1, by simpa using h.2.neg⟩
  · rintro ⟨E, φ, v⟩
    simp only [paid_apply, polar_flip hx.ess.2, g]
    rw [← mul_assoc, ← KC.phase_add]
    congr 2
    karith

theorem rebase_tube {b : ℝ} (d : Dial p b s) (d' : Dial p b s')
    (hx : Tube p s x) (θ : K) (t : s'.τ = s.τ)
    (f : ∀ φ, s'.F φ = s.F (φ+θ))
    (g : ∀ φ, s'.G φ = s.G (φ+θ))
    (e : ∀ E φ v, polar s'.r x (E, φ, v) = polar s.r x (E, φ+θ, v)) :
    Tube p s' x := by
  refine transport_tube hx hx.ess (fun u => (u.1, u.2.1+θ, u.2.2))
    (fun _ => Hol.id.fst.pair ((Hol.id.snd.fst.add (.const _)).pair Hol.id.snd.snd))
    ?_ ?_ (fun u i => ⟨i, KC.phase (s.G (u.2.1+θ) * θ), ?_⟩)
  · intro u w h
    refine ⟨d.radial.mpr (d'.radial.mp h.1), ?_⟩
    change High p (w.2.1+θ-(u.2.1+θ), w.2.2-u.2.2)
    rw [add_sub_add_right_eq_sub]
    exact h.2
  · exact fun u h => ⟨by rw [f]; exact h.1, d'.offset.mpr (d.offset.mp h.2)⟩
  · rintro ⟨E, φ, v⟩
    simp only [paid_apply, e, g, t]
    rw [← mul_assoc, ← KC.phase_add]
    congr 2
    karith

theorem tube_reframe (hs : RowGood p s) (θ : K) :
    Tube p (s.reframe θ) = Tube p s := by
  obtain ⟨b, d⟩ := exists_dial hs
  have d' : Dial p b (s.reframe θ) := ⟨hs.reframe θ, d.fuel _⟩
  funext x
  apply propext
  constructor
  · intro hx
    apply rebase_tube d' d hx (-θ)
    · rfl
    · simp [RayRow.reframe]
    · simp [RayRow.reframe]
    · simp [RayRow.reframe, polar_az]
  · exact fun hx => rebase_tube d d' hx θ rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ => polar_az ..)

/-! ## Assembly -/

theorem tubeRules [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]
    (hs : RowGood p s) :
    TubeRules p s where
  polar_tube := polar_tube
  unpolar_polar hx := unpolar_polar hx.ess.2 _
  unpolar_tube := unpolar_tube hs
  polar_unpolar := polar_unpolar hs
  radiation_tube := radiation_tube hs
  unradiation_radiation := unradiation_radiation hs
  unradiation_tube := unradiation_tube hs
  radiation_unradiation := radiation_unradiation hs
  closed := closed hs
  rflip_tube := rflip_tube hs
  rshift_tube := rshift_tube
  rspin_tube := rspin_tube
  rdil_tube := rdil_tube
  rad hx := rad hx hs
  hol_polar := plain_polar hs
  hol_screen := plain_screen hs
  price_radiation := price_radiation hs
  price_unradiation := price_unradiation hs
  local_momentum hf := Dial.local_momentum ⟨hs, hf⟩
  lap := lap hs
  inv_energy := inv_energy hs

omit [Zoom] in
theorem tubeTheory [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [FourierTheory] [PolarTheory] [LinChangeTheory] : TubeTheory where
  tubeRules := tubeRules
  tube_eq_of_near := tube_eq_of_near
  tube_reframe := tube_reframe
  closed_blendTube := closed_blendTube
  kip2_zero_of_nofreq h h' f g _ _ hx hy := kip2_zero_of_nofreq h h' f g hx hy
  kip2_zero_of_rowPair h e _ _ hx hy := kip2_zero_of_rowPair h e hx hy
  filmIP_polar r _ _ hx hy := filmIP_polar r hx hy
  filmIP_radiation r _ _ hx hy := filmIP_radiation r hx hy
  rflip_laws := rflip_laws
  rspin_laws := rspin_laws
  rshift_laws := rshift_laws
  rdil_laws := rdil_laws
  tight_rshift := tight_rshift
  tight_rdil := tight_rdil
  rspin_one := rspin_one
  rspin_mul := rspin_mul
  rflip_rspin := rflip_rspin
  rflip_rshift := rflip_rshift
  rflip_rdil := rflip_rdil
  rspin_rshift := rspin_rshift
  rspin_rdil := rspin_rdil
  price_sub_rspin h a _ _ g := price_sub_rspin h a g
  radiation_rflip r _ hx := radiation_rflip r hx
  radiation_rshift := radiation_rshift
  radiation_rspin := radiation_rspin
  radiation_az := radiation_az
  radiation_rdil r _ hx _ ha := radiation_rdil r hx ha
  lifts_radiation_iff := lifts_radiation_iff
  arc_radiation_iff := arc_radiation_iff
  arc_rspin := arc_rspin
  arc_rshift := arc_rshift
  arc_rdil := arc_rdil

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Radiant.tubeTheory

section
open ZoomCalc KSpin Matrix
variable [Zoom]

/-! ## Radial differential action

Compute in the polar radial variable and intertwine by Fourier.
-/

variable {p : ℝ} {s : RayRow} {x : Rad}

def weigh (f : K → Hel) (E : K) := E • f E

def drift (f : K → Hel) (E : K) :=
  difZ (weigh f) E 1 - (1/2:K) • f E

theorem soft_weigh {f : K → Hel} (h : SoftZ f) : SoftZ (weigh f) :=
  let ⟨_, a⟩ := h
  (a.smul_of_right LiftsOn.id (fun _ => Hol.id)).softZ

theorem ofK_smul (a : K) (u : Hel) : (a:KC) • u = a • u := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, KC.smul_def]

section
variable {f : K → Hel} [FourierTheory]

theorem fourier_weigh (h : SoftZ f) (t : K) :
    fourierZ (weigh f) t = KC.I • difZ (fourierZ f) t 1 := by
  rw [(hasDifZ_fourierZ h.lifts h.boundSupportZ t 1).difZ, ← fourierZ_smul]
  congr 1
  funext E
  simp only [weigh, smul_smul, mul_neg, ← mul_assoc, KC.I_mul_I, neg_one_mul,
    neg_neg, ofK_smul]
  simp

theorem fourier_drift [GenericTheory] [IntegrationTheory] [ArcTheory]
    (h : SoftZ f) (t : K) :
    fourierZ (drift f) t = -(t • difZ (fourierZ f) t 1 + (1/2:K) • fourierZ f t) := by
  have g := soft_weigh h
  unfold drift
  rw [fourierZ_sub, fourierZ_smul_k,
    fourierZ_of_hasDifZ g.lifts g.boundSupportZ (g.difZ 1).lifts (fun _ => g.hasDifZ _ 1),
    fourier_weigh h, smul_smul, mul_right_comm, KC.I_mul_I, neg_one_mul, neg_smul,
    ofK_smul, show pairZ t 1 = t by simp]
  abel
end

theorem reel_dens (r : KS3) (x : Rad) (w : KS2 → KC) (j : Ang) (E : K) :
    reel (polar r (mADens w x)) j E =
      w (lon r j.1 j.2) • weigh (reel (polar r x) j) E := by
  by_cases h : 0 < E
  · simp only [reel, weigh, polar_eq, mADens, erg_polarPt_of_pos _ h,
      dir_polarPt _ h]
    rw [smul_comm (gauge _) E, smul_comm (gauge _), smul_comm E]
  · have g (y : Rad) : reel (polar r y) j E = 0 :=
      not_not.mp (fun e => h (polar_ne.mp e).1)
    rw [g, weigh, g, smul_zero, smul_zero]

theorem gauge_scale {a : K} (ha : 0 < a) (E : K) :
    gauge (a*E) = K.sqrt a * gauge E := by
  rw [gauge_eq, gauge_eq, K.sqrt_mul ha.le, mul_left_comm]

section
variable [ElemTheory] [ArcTheory]

theorem reel_radial (r : KS3) (hx : RadNice x) (j : Ang) (E : K) :
    difZ (reel (polar r x) j) E E =
      gauge E • difZ x (polarPt r (E,j)) (tdir (polarPt r (E,j))) +
        (1/2:K) • reel (polar r x) j E := by
  let f := reel (polar r x) j
  have h : SoftZ f := (match_nice r hx).left j
  have a : HasDifZ (fun t => t*E) 1 1 E := by
    exact (HasDifZ.id.mul (HasDifZ.const E)).congr_value (by simp)
  have df := (a.comp (h.holAt _)).difZ
  rw [one_mul] at df
  let z := polarPt r (E,j)
  have d : HasDifZ K.sqrt 1 1 (1/2) :=
    (HasDifZ.id.sqrt (by exact zero_lt_one)).congr_value (by simp [K.sqrt_one])
  have dz : HasDifZ (fun t => K.sqrt t • z) 1 1 (tdir z) :=
    (d.smul (.const z)).congr_value (by simp [tdir])
  rw [show reel (polar r x) j = f from rfl, ← df]
  refine HasDifZ.difZ ?_
  refine (((d.mul (.const (gauge E))).smul
    (dz.comp (hx.ess.softZ.holAt _))).congr ?_).congr_value ?_
  · refine ⟨0, fun t g => ?_⟩
    have ht : 0 < t := move_pos zero_lt_one ExactPrice.one.low g
    dsimp only [f, reel, z, Set.mem_ofPred_eq]
    rw [pt_scale _ ht E j.1 j.2, ← gauge_scale ht, polar_eq]
  · rw [K.sqrt_one, one_smul, mul_zero, add_zero, one_mul, mul_smul, add_comm]
    rfl

theorem reel_drift (r : KS3) (hx : RadNice x) (j : Ang) (E : K) :
    drift (reel (polar r x) j) E =
      gauge E • (difZ x (polarPt r (E,j)) (tdir (polarPt r (E,j))) + x (polarPt r (E,j))) := by
  unfold drift weigh
  have h := (match_nice r hx).left j
  rw [(HasDifZ.id.smul (h.hasDifZ E 1)).difZ, one_smul,
    ← (h.holAt E).difZ_eq_smul, reel_radial r hx, smul_add]
  rw [← add_assoc, add_sub_cancel_right, add_comm]
  rfl

theorem reel_time (r : KS3) (hx : RadNice x) (w : KS2 → KC)
    (ht : ∀ z, mATime w x z = w (dir z) • (-KC.I) • (difZ x z (tdir z) + x z))
    (j : Ang) (E : K) :
    reel (polar r (mATime w x)) j E =
      w (lon r j.1 j.2) • (-KC.I) • drift (reel (polar r x) j) E := by
  rw [reel_drift r hx]
  simp only [reel, polar_eq, ht]
  by_cases h : 0 < E
  · rw [dir_polarPt _ h, smul_comm (gauge _), smul_comm (gauge _)]
  · have g : gauge E = 0 := by
      rw [gauge_eq, K.sqrt_nonpos (not_lt.mp h), mul_zero]
    simp [g]

end
theorem reel_radial_dif (f : Film) (j : Ang) (t : K) :
    difZ (reel f j) t 1 = difZ f (t, j) (1, (0:Ang)) := by
  rw [← difZ_line (f := reel f j), ← difZ_line (f := f)]
  simp only [reel, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

theorem radiation_reel (r : KS3) (x : Rad) (j : Ang) :
    reel (radiation r x) j = fourierZ (reel (polar r x) j) := by
  rw [radiation_eq]
  rfl

section
variable [ElemTheory] [FourierTheory]

theorem dens_action (r : KS3) (hx : RadNice x) (w : KS2 → KC)
    (t φ v : K) :
    radiation r (mADens w x) (t, φ, v) =
      w (lon r φ v) • KC.I • difZ (radiation r x) (t, φ, v) (1, 0, 0) := by
  change reel (radiation r _) (φ, v) t =
    w (lon r φ v) • KC.I • difZ (radiation r x) _ (1, (0:Ang))
  rw [← reel_radial_dif, radiation_reel, radiation_reel, funext (reel_dens r x w (φ, v)),
    fourierZ_smul, fourier_weigh ((match_nice r hx).left _)]

theorem time_action [GenericTheory] [IntegrationTheory] [ArcTheory]
    (r : KS3) (hx : RadNice x) (w : KS2 → KC)
    (ht : ∀ z, mATime w x z = w (dir z) • (-KC.I) • (difZ x z (tdir z) + x z))
    (t φ v : K) :
    radiation r (mATime w x) (t, φ, v) =
      w (lon r φ v) • KC.I •
        (t • difZ (radiation r x) (t, φ, v) (1, 0, 0) + (1/2:K) • radiation r x (t, φ, v)) := by
  change reel (radiation r _) (φ, v) t =
    w (lon r φ v) • KC.I • (t • difZ (radiation r x) _ (1, (0:Ang)) +
      (1/2:K) • reel (radiation r x) (φ, v) t)
  rw [← reel_radial_dif, radiation_reel, radiation_reel, funext (reel_time r hx w ht (φ, v)),
    fourierZ_smul, fourierZ_smul, fourier_drift ((match_nice r hx).left _),
    neg_smul, smul_neg KC.I, neg_neg]

end

/-! ## Rotation rates in the longitude frame

In `Polar` coordinates here, we use an auxiliary phase angle as
first slot, holding energy separate.
-/

namespace Orbit

def height (v : K) := K.sqrt (1-v^2)

theorem warm {v : K} (hv : High 0 v) : 0 < 1-v^2 :=
  have a := abs_lt.mp (KS2.equator_abs_lt_one hv)
  by karith [a.1 * a.2]

theorem open_height {v : K} (hv : High 0 v) : height v ≠ 0 :=
  (K.sqrt_pos.mpr (warm hv)).ne'

theorem round (v : K) : 2 * cosLat v ^ 2 = 1 + height v := by
  rw [cosLat_sq, height]
  karith

theorem flat (v : K) : 2 * sinLat v ^ 2 = 1 - height v := by
  rw [sinLat_sq, height]
  karith

theorem double {v : K} (hv : High 0 v) :
    2 * cosLat v * sinLat v = v := by
  rw [mul_sinLat, clip_id (KS2.equator_abs_lt_one hv).le]

theorem roll {v : K} (hv : High 0 v) :
    v * cosLat v = (1 + height v)*sinLat v := by
  karith [double hv * cosLat v, round v * sinLat v]

theorem bend {v : K} (hv : High 0 v) :
    v * sinLat v = (1 - height v)*cosLat v := by
  karith [double hv * sinLat v, flat v * cosLat v]

section
variable [ElemTheory] {u w : Polar}

theorem d_height (hv : High 0 u.2.2) (d : K) (e : w.2.2 = -(height u.2.2*d)) :
    HasDifZ (fun y => height y.2.2) u w (u.2.2*d) := by
  have hid : HasDifZ (fun y => y) u w w := .id
  refine (((HasDifZ.const (1:K)).sub (hid.snd.snd.pow 2)).sqrt (warm hv)).congr_value ?_
  norm_num
  rw [← height, e]
  apply (div_eq_iff (mul_ne_zero (by karith) (open_height hv))).mpr
  karith

theorem d_cos (hv : High 0 u.2.2) (d : K) (e : w.2.2 = -(height u.2.2*d)) :
    HasDifZ (fun y => cosLat y.2.2) u w (sinLat u.2.2*d/2) := by
  refine ((((HasDifZ.const 1).add (d_height hv d e)).div (.const 2)
    (by norm_num)).sqrt (half_plus_pos _)).congr_value ?_
  apply (div_eq_iff (mul_ne_zero (by karith) (cosLat_pos _).ne')).mpr
  karith [double hv * d]

theorem d_sin (hv : High 0 u.2.2) (d : K) (e : w.2.2 = -(height u.2.2*d)) :
    HasDifZ (fun y => sinLat y.2.2) u w (-(cosLat u.2.2*d/2)) := by
  have ne : 2 * cosLat u.2.2 ≠ 0 := mul_ne_zero (by karith) (cosLat_pos _).ne'
  refine (((HasDifZ.id.snd.snd.div ((HasDifZ.const _).mul (d_cos hv d e)) ne).congr
    ?_)).congr_value ?_
  · refine ⟨0, fun z g => ?_⟩
    have v : High 0 z.2.2 := by
      rw [← sub_add_cancel z.2.2 u.2.2]
      exact (High.snd (High.snd g)).add hv
    simp only [Set.mem_ofPred_eq, sinLat, clip_id (KS2.equator_abs_lt_one v).le]
  · apply (div_eq_iff (pow_ne_zero 2 ne)).mpr
    rw [e]
    karith [bend hv * d, round u.2.2 * (cosLat u.2.2 * d)]

end

/-! Infinitesimal spin at longitude zero. -/

def lonDot (v a d : K) : Sp :=
  arr4 (sinLat v*d/2) (a*cosLat v/2) (-(a*sinLat v/2)) (-(cosLat v*d/2))

theorem gen (v : K) (u : Fin 3 → K) :
    spinGen u (lonSp 0 v) =
      arr4 (u 1*sinLat v/2) ((u 2*cosLat v - u 0*sinLat v)/2)
        (-((u 0*cosLat v+u 2*sinLat v)/2)) (-(u 1*cosLat v/2)) := by
  simp [spinGen, spSigma, psigma, pauli, mat2, lonSp_zero, asSpin, asReal,
    mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  rw [show -KC.I/2 = -KC.I * ((1/2:K):KC) by simp [div_eq_mul_inv]]
  simp only [KC.mul_im, KC.mul_re, KC.ofK_re, KC.ofK_im, KC.neg_re, KC.neg_im,
    KC.I_re, KC.I_im]
  congr 1 <;> karith

theorem twist (v : K) :
    spC KC.I (lonSp 0 v) = arr4 0 (-sinLat v) (cosLat v) 0 := by
  simp [spC, lonSp_zero, asReal, asSpin]

def slip (v b : K) := -b/(2 * height v)
def orbit (v : K) (u : Fin 3 → K) :=
  (u 2 - v * u 0 / height v, -(height v * u 1))

theorem correction {v : K} (hv : High 0 v) (u : Fin 3 → K) :
    slip v (u 0) • spC KC.I (lonSp 0 v) + lonDot v (orbit v u).1 (u 1) =
      spinGen u (lonSp 0 v) := by
  let k := slip v (u 0)
  have b : u 0 = -(2*k*height v) := by
    have h : k * (2*height v) = -(u 0) :=
      div_mul_cancel₀ _ (mul_ne_zero (by karith) (open_height hv))
    karith [h]
  have a : (orbit v u).1 = u 2 + v * (2*k) := by
    have c : v * u 0 / height v = -(v * (2*k)) := by
      apply (div_eq_iff (open_height hv)).mpr
      rw [b]
      karith
    unfold orbit
    rw [c]
    simp
  rw [twist, gen, a]
  change k • _ + lonDot _ _ _ = _
  rw [b, lonDot]
  funext i
  fin_cases i <;>
    simp <;>
    karith [roll hv * k, bend hv * k]

theorem d_local [ElemTheory] {φ v : K} {w : Polar} (hv : High 0 v) (d : K)
    (e : w.2.2 = -(height v*d)) :
    HasDifZ (fun y => lonSp (y.2.1-φ) y.2.2) (0, φ, v) w (lonDot v w.2.1 d) := by
  have hid : HasDifZ (fun y => y) (0, φ, v) w w := .id
  have ha : HasDifZ (fun y => (y.2.1-φ)/2) (0, φ, v) w (w.2.1/2) :=
    (((hid.snd.fst.sub (.const _)).div (.const _) (by norm_num))).congr_value (by karith)
  have dc := ha.cos
  have ds := ha.sin
  have hc := d_cos (u := (0, φ, v)) hv d e
  have hs := d_sin (u := (0, φ, v)) hv d e
  apply hasDifZ_pi_iff.mpr
  intro i
  simp only [lonSp_eq, lonDot]
  fin_cases i
  · exact (dc.mul hc).congr_value (by simp)
  · exact (ds.mul hc).congr_value (by simp; karith)
  · exact (ds.neg.mul hs).congr_value (by simp; karith)
  · exact (dc.mul hs).congr_value (by simp)

def localRay (φ : K) (y : Polar) := phase y.1 (lonSp (y.2.1-φ) y.2.2)
def step (v : K) (u : Fin 3 → K) : Polar := (slip v (u 0), orbit v u)

theorem d_ray [ElemTheory] (φ : K) {v : K} (hv : High 0 v) (u : Fin 3 → K) :
    HasDifZ (localRay φ) (0, φ, v) (step v u) (spinGen u (lonSp 0 v)) := by
  have hid : HasDifZ (fun y => y) (0, φ, v) (step v u) (step v u) := .id
  have h := d_local (w := step v u) (φ := φ) hv (u 1) rfl
  unfold localRay
  simp only [phase_eq_spC]
  refine (hid.fst.phase.bilinear h free_spC.toBilin).congr_value ?_
  change spC (KC.phase 0 * KC.I * (slip v (u 0))) (lonSp (φ-φ) v) +
    spC (KC.phase 0) (lonDot v (orbit v u).1 (u 1)) = _
  rw [sub_self, KC.phase_zero, one_mul, mul_spC, ofK_spC, spC_smul,
    ← KC.ofK_one, ofK_spC, one_smul, correction hv]

def turned (φ : K) (u : Fin 3 → K) :=
  arr3 (u 0*K.cos φ + u 1*K.sin φ) (u 1*K.cos φ - u 0*K.sin φ) (u 2)

theorem rotate_turned (φ : K) (u : Fin 3 → K) :
    (KS3.az φ).rotate *ᵥ turned φ u = u := by
  rw [KS3.az_mulVec, turned, arr3_0, arr3_1, arr3_2]
  funext i
  fin_cases i
  · simp
    karith [K.sin_sq_add_cos_sq φ * u 0]
  · simp
    karith [K.sin_sq_add_cos_sq φ * u 1]
  · exact arr3_2 ..

def atGauge (r : KS3) (E : K) (y : Polar) :=
  phase y.1 (polarPt r (E, y.2))

theorem gauge_local (r : KS3) (E φ : K) :
    atGauge r E = fun y =>
      (2*K.sqrt E) • spin r (spin (KS3.az φ) (localRay φ y)) := by
  funext y
  rw [atGauge, polarPt_eq, localRay, spin_phase, spin_phase, phase_smul,
    spin_az_lonSp, sub_add_cancel]
  rfl

theorem d_gauge [ElemTheory] (r : KS3) (E φ : K) {v : K} (hv : High 0 v) (u : Fin 3 → K) :
    HasDifZ (atGauge r E) (0, φ, v) (step v (turned φ u))
      (spinGen (r.rotate *ᵥ u) (polarPt r (E, φ, v))) := by
  rw [gauge_local r E φ]
  have h := d_ray φ hv (turned φ u)
  refine ((((h.linear (kOrth_spin (KS3.az φ)).equiv.toLinearMap).linear
    (kOrth_spin r).equiv.toLinearMap).const_smul _)).congr_value ?_
  change _ • spin r (spin (KS3.az φ) (spinGen _ (lonSp 0 v))) = _
  rw [spin_spinGen, rotate_turned, spin_spinGen, spin_az_lonSp,
    zero_add, polarPt_eq, free_spinGen.smul_right]
  rfl

theorem gauge_base (r : KS3) (E φ v : K) :
    atGauge r E (0, φ, v) = polarPt r (E, φ, v) :=
  phase_zero _

theorem gauge_helic (r : KS3) (h : helic x) (E : K) (y : Polar) (i : Fin 2) :
    gauge E • x (atGauge r E y) i =
      KC.phase (winding i * y.1) * polar r x (E, y.2) i := by
  rw [atGauge, h, polar_eq, Pi.smul_apply, mul_smul_comm]

/-! Differentiate the gauge law along the infinitesimal spin. -/

variable [ElemTheory] [ArcTheory]

theorem polar_core (hs : RowGood p s) (hx : Tube p s x) (E φ : K)
    {v : K} (hv : High 0 v) (u : Fin 3 → K) (i : Fin 2) :
    let d := step v (turned φ u)
    polar s.r (rang (s.r.rotate *ᵥ u) x) (E, φ, v) i =
      -KC.I * difZ (polar s.r x) (E, φ, v) (0, d.2) i +
        (winding i * d.1) • polar s.r x (E, φ, v) i := by
  intro d
  have a := d_gauge s.r E φ hv u
  have lx := ((a.comp (hx.ess.softZ.holAt _)).apply i).const_smul (gauge E)
  rw [funext (fun y => gauge_helic s.r hx.ess.2 E y i), gauge_base] at lx
  have t : HasDifZ (fun y => y) (0, φ, v) d d := .id
  have b : HolAt (polar s.r x) (E, φ, v) := ⟨_, plain_polar hs (polar_tube hx) _⟩
  have g := (((HasDifZ.const (winding i)).mul t.fst).phase.mul
    ((((HasDifZ.const E).pair t.snd).comp b).apply i))
  have e := lx.difZ.symm.trans g.difZ
  simp only [mul_zero, KC.phase_zero, zero_add, one_mul] at e
  rw [polar_eq s.r (rang _ _), Pi.smul_apply, rang, Pi.smul_apply, smul_eq_mul,
    ← mul_smul_comm, e, mul_add, ← mul_assoc, ← mul_assoc,
    neg_mul KC.I KC.I, KC.I_mul_I, neg_neg, one_mul, KC.smul_def]
  exact add_comm ..

/-! Off the equatorial chart both sides vanish. -/

omit [ArcTheory] [ElemTheory] in
theorem polar_off (hs : RowGood p s) (hx : Tube p s x) {y : Polar} (hy : ¬High 0 y.2.2) :
    polar s.r x y = 0 :=
  let ⟨_, d⟩ := exists_dial hs
  not_not.mp fun h => hy (d.offset_high (hx.support _ _ _ h).2)

theorem rang_off (hs : RowGood p s) (hx : Tube p s x) {y : Polar} (hy : ¬High 0 y.2.2)
    (u : Fin 3 → K) :
    polar s.r (rang u x) y = 0 := by
  obtain ⟨_, d⟩ := exists_dial hs
  by_contra h
  obtain ⟨c, g⟩ := polar_ne.mp h
  apply g
  funext i
  rw [rang, Pi.smul_apply, ← (hx.ess.softZ.holAt _).difZ_apply]
  suffices difZ (fun z => x z i) (polarPt s.r y) (spinGen u (polarPt s.r y)) = 0 by
    rw [this, smul_zero, Pi.zero_apply]
  by_contra e
  obtain ⟨_, k⟩ := dif_support (expanded hx hs i) hs _ _ e
  exact hy (d.offset_high (d.to_support k (.pt _ c)).2)

theorem polar_rotation (hs : RowGood p s) (hx : Tube p s x) (E φ v : K)
    (u : Fin 3 → K) (i : Fin 2) :
    let d := step v (turned φ u)
    polar s.r (rang (s.r.rotate *ᵥ u) x) (E, φ, v) i =
      -KC.I * difZ (polar s.r x) (E, φ, v) (0, d.2) i +
        (winding i * d.1) • polar s.r x (E, φ, v) i := by
  by_cases h : High 0 v
  · exact polar_core hs hx E φ h u i
  have n : polar s.r x =ᶠ[nhdsZ (E, φ, v)] (fun _ => 0) := by
    refine ⟨0, fun y g => polar_off hs hx (fun k => h ?_)⟩
    rw [← sub_add_cancel v y.2.2]
    exact (High.sub_symm g).snd.snd.add k
  intro d
  rw [rang_off hs hx h, polar_off hs hx h, difZ_congr n, difZ_const]
  simp

end Orbit

/-! ## Pass through the radial Fourier transform -/

theorem fft_part (f : K → Hel) (t : K) (i : Fin 2) :
    fourierZ f t i = fourierZ (fun E => f E i) t := by
  simp only [fourierZ_apply, Pi.smul_apply, integralZ_apply]

/-- Differentiating the Fourier integral for an arc of soft functions. -/
theorem hasDifZ_fft_arc [ArcTheory] [ElemTheory] [IntegrationTheory]
    {f : K → K → Hel} (a : Arc f) (h : ∀ s ∈ delta, SoftZ (f s))
    (v : K) {g : K → Hel} (d : ∀ E, HasDifZ (fun s => f s E) 0 v (g E)) (t : K) :
    HasDifZ (fun s => fourierZ (f s) t) 0 v (fourierZ g t) := by
  let k (s E : K) := KC.phase (-pairZ t E) • f s E
  have b (E) : Arc (fun s => k s E) := (Arc.const _).smul' (a E)
  have i (s) (hs : s ∈ delta) : IntegrableZ (k s) volumeZ := by
    unfold k
    simpa using ((h s hs).modulate (-t)).integrableZ
  have e (E) : difZ (fun s => k s E) 0 v = KC.phase (-pairZ t E) • g E := by
    unfold k
    rw [((HasDifZ.const _).smul' (d E)).difZ, zero_smul, zero_add]
  have q := hasDifZ_integralZ_arc v (fun E _ => b E) i zero_mem_delta
  simp_rw [e] at q
  simp only [fourierZ_apply]
  exact q.const_smul _

section
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [TubeTheory]

theorem dif_radiation (hs : RowGood p s) (hx : Tube p s x)
    (j v : Ang) (t : K) :
    difZ (radiation s.r x) (t, j) (0, v) =
      fourierZ (fun E => difZ (polar s.r x) (E, j) (0, v)) t := by
  obtain ⟨q, g⟩ := exists_price v
  let c := mon (2*p-q)
  have cv : Price (2*p) (c • v) := ((Price.mon _).smul g).mono (by linarith)
  have ne : c ≠ 0 := (ExactPrice.mon _).low.ne_zero
  let y (m : K) := j + m • c • v
  have e : y 0 = j := by simp [y]
  have b : HasDifZ y 0 c⁻¹ v :=
    ((HasDifZ.const _).add (HasDifZ.id.smul (.const _))).congr_value (by
      simp [inv_smul_smul₀ ne])
  have d (f : Film) (t : K) (h : ∀ z, HolAt f z) :
      HasDifZ (fun m => f (t, y m)) 0 c⁻¹ (difZ f (t, j) (0, v)) :=
    (((HasDifZ.const t).pair b).comp (h _)).congr_value (by rw [e])
  have P := hs.tubeRules.hol_polar (polar_tube hx)
  have R := hs.tubeRules.hol_screen (hs.tubeRules.radiation_tube hx)
  have a : Arc (fun m => reel (polar s.r x) (y m)) := by
    intro E
    refine P (E, j) ((Arc.const E).pair (.line _ _)) ?_
    intro m hm
    change High (2*p) (E-E, j + m • c • v - j)
    rw [sub_self, add_sub_cancel_left]
    exact High.zero.pair ((High.smul_price hm cv).mono (by linarith))
  have l := (hasDifZ_fft_arc a (fun _ _ => soft_polar hs (polar_tube hx) _) c⁻¹
    (fun E => d _ E fun z => ⟨_, P z⟩) t).difZ
  rw [← (d _ t fun z => ⟨_, R z⟩).difZ]
  simp only [← radiation_reel] at l
  exact l

open Orbit in
theorem ang_action (hs : RowGood p s) (hx : Tube p s x)
    (u : Fin 3 → K) (t φ v : K) (i : Fin 2) :
    let d := step v (turned φ u)
    radiation s.r (rang (s.r.rotate *ᵥ u) x) (t, φ, v) i =
      -KC.I * difZ (radiation s.r x) (t, φ, v) (0, d.2) i +
        (winding i * d.1) • radiation s.r x (t, φ, v) i := by
  intro d
  rw [dif_radiation hs hx]
  simp only [radiation_eq, project, fft_part, reel, polar_rotation hs hx]
  rw [fourierZ_add, fourierZ_smul_k]
  rw [show ∀ f : K → KC, fourierZ (fun E => -KC.I * f E) t = -KC.I * fourierZ f t
    from fun f => fourierZ_smul _ f t]

end

omit [Zoom] in
theorem expandedTheory [TubeTheory] [ArcTheory] [ElemTheory] [GenericTheory]
    [IntegrationTheory] [FourierTheory] [SpinTheory] :
    ExpandedTheory where
  radiationAct hx hs ht :=
    { dens := dens_action _ (rad hx hs).nice
      time := fun hw => time_action _ (rad hx hs).nice _ (ht hw)
      ang := ang_action hs hx }
  expanded := expanded
  of_expanded := of_expanded
  band := band
  annular := annular
  difZ := dif_expanded
  smul_sqrt_erg := smul_sqrt_erg
  smul_inv_erg := smul_inv_erg
  smul_dir hf hs _ hw := smul_dir hf hs hw
  smulK_dir hf hs _ hw := smulK_dir hf hs hw
  regular := regular_wall
  polar_eq_fourier r _ hx := polar_eq_fourier r hx
  regular_angVal_kip h _ _ hx hy := regular_angVal_kip h hx hy

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Radiant.expandedTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant
