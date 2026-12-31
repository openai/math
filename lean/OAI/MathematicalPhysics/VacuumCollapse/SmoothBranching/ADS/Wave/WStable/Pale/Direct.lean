module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Kernel

/-!
# Direct model and strict curvature

After ideal profile replacement in the leading kernel (for later
use on the exchange as well), we analyze the direct entries and
record our key positivity property.

For context and comparison with ADS (stability of the primary).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow ZoomCalc.KRing

/-!
## Replacing by ideal profiles; the two latitude parities

A sheet estimate allows us to replace profiles and amplitude factors
in the leading kernels (still on the two-frequency disc). We also
simplify their binding-pair terms at ideal grounds by taking latitude
parity components in oscillator variables.
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

section
variable [Zoom] {u v a c : Profile}

/-- Profile replacement `u → a` (in a leading kernel only). -/
structure Copy (u a : Profile) : Prop where
  fit : Sideband.Fit u
  next : Sideband.Fit a
  err : Price 0.9 (u - a)

lemma Copy.same (h : Sideband.Fit u) : Copy u u := ⟨h, h, by simp⟩

variable [IntegrationTheory] [KIPTheory]

lemma fitted_ip (hu : Sideband.Fit u) (hv : Sideband.Fit v) : Price 0 (kip2 u v) := by
  simpa using hu.band.softZ.integrableZ.price_kip2 hv.band.softZ.integrableZ
    (hu.band.price_knorm2 hu.price) (hv.band.price_knorm2 hv.price)

lemma Copy.ip (h : Copy u a) (j : Copy v c) : kip2 u v =[∼0.9] kip2 a c := by
  apply Blur.trans (y := kip2 a v)
  · rw [Blur, ← kip2_sub_left]
    have m := h.fit.band.sub h.next.band
    simpa using! m.softZ.integrableZ.price_kip2 j.fit.band.softZ.integrableZ
      (m.price_knorm2 h.err) (j.fit.band.price_knorm2 j.fit.price)
  rw [Blur, ← kip2_sub_right]
  have m := j.fit.band.sub j.next.band
  simpa using! h.next.band.softZ.integrableZ.price_kip2 m.softZ.integrableZ
    (h.next.band.price_knorm2 h.next.price) (m.price_knorm2 j.err)

end

variable [Request] [Design] [Block] {u v a c : Profile}

lemma Copy.pol (h : Copy u a) (b j) : Copy (Pale.pol b j u) (Pale.pol b j a) :=
  ⟨pol_fit h.fit b j, pol_fit h.next b j, by rw [← map_sub]; exact pol_cost h.err b j⟩

/-! ### The two reflection parities -/

/-- Projection onto even or odd oscillator profiles. -/
def parting (z : Bool) (u : Profile) := (2 : K)⁻¹ • (u + shade z • reflect u)

lemma reflect_parting (z : Bool) (u : Profile) :
    reflect (parting z u) = shade z • parting z u := by
  change (2 : K)⁻¹ • (reflect u + shade z • reflect (reflect u)) = _
  rw [reflect_reflect, parting, smul_comm (shade z), smul_add (shade z)]
  cases z <;> simp [shade, add_comm]

lemma parting_band (h : Band 0 u) (z) : Band 0 (parting z u) :=
  (h.add ((reflect_band h).const_smul (shade z))).const_smul (2 : K)⁻¹

lemma parting_fit (h : Sideband.Fit u) (z) : Sideband.Fit (parting z u) := by
  refine ⟨parting_band h.band z, ?_⟩
  have pc : Price 0 (shade z) := by cases z <;> simp [shade] <;> exact .one
  have rc : Price 0 (shade z • reflect u) := by simpa using pc.smul (reflect_cost h.price)
  simpa only [zero_add] using! (show Price 0 (2 : K)⁻¹ by kgrow []).smul (h.price.add rc)

lemma parting_add (u : Profile) (z : Bool) : parting z u + parting (!z) u = u := by
  funext x
  cases z <;> simp [parting, shade] <;> kring

lemma parting_pure {z} (h : reflect u = shade z • u) :
    parting z u = u ∧ parting (!z) u = 0 := by
  rw [parting, parting, h]
  cases z <;> constructor <;> funext x <;> simp [shade] <;> kring

section
variable [IntegrationTheory] [LinChangeTheory]

lemma parting_ip (hu : Band 0 u) (hv : Band 0 v) (z) :
    kip2 (parting z u) v = kip2 u (parting z v) := by
  have e := reflect_ip hu.softZ (reflect_band hv).softZ
  rw [reflect_reflect] at e
  simp only [parting, kip2_real_left, kip2_real_right, kip2_add_left, kip2_add_right, e]

lemma parting_squares [KIPTheory] (hu : Band 0 u) (z : Bool) :
    knorm2 (parting z u) ^ 2 + knorm2 (parting (!z) u) ^ 2 = knorm2 u ^ 2 := by
  have r t : kip2 (parting t u) (parting t u) = kip2 u (parting t u) := by
    rw [parting_ip hu (parting_band hu _),
      (parting_pure (reflect_parting _ _)).1]
  apply KC.ofK_injective
  rw [KC.ofK_add, ← (parting_band hu _).softZ.integrableZ.kip2_self,
    ← (parting_band hu _).softZ.integrableZ.kip2_self,
    ← hu.softZ.integrableZ.kip2_self, r, r, ← kip2_add_right, parting_add]

end

variable [Book]

section
variable [UniformPair]

lemma parting_ideal (i z) : parting z (ideal i) = if z then ideal i else 0 := by
  have p := parting_pure (u := ideal i) (z := true) (by simp [reflect_ideal, shade])
  cases z
  · exact p.2
  · exact p.1

lemma link (i) :
    LinkedPair.Half (nominal i) (nominal (other i)) (ideal i) (ideal (other i)) := by
  rcases i with ⟨n, _|_⟩
  · exact (UniformPair.linked n).narrow
  · exact (UniformPair.linked n).broad

end

/-! ### Simplifying the chamber piece -/

variable {i j : Side}

/-- Unpolarized version of `trapBeam`, between two dyads. -/
def trapPart (k : K) (p : Dyad i) (q : Dyad j) :=
  surge [] i j (whirl i k) p.u q.u p.v q.v

def Dyad.mirror (p : Dyad i) : Dyad i := ⟨reflect p.u, reflect p.v⟩

lemma trapBeam_trapPart (k : K) (z : Bool) (p : Dyad i) (q : Dyad j) (x y : K) :
    trapBeam k z p q x y =
    (4 : K)⁻¹ • (trapPart k p q x y + shade z • trapPart k p q.mirror x y +
      shade z • (trapPart k p.mirror q x y + shade z • trapPart k p.mirror q.mirror x y)) := by
  simp only [trapBeam, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    pol_zero, pol_one, show shade true = 1 from rfl, one_smul,
    surge, tide_smul_a, tide_smul_b, tide_smul_c, tide_smul_e, trapPart, Dyad.mirror]
  simp only [sign, ite_eq_left, ite_eq_right one_ne_zero]
  kring [root_sq]

open Mem.Sideband (Mark)

section
variable [UniformPair]

def idealDyad (i : Side) : Dyad i := ⟨ideal i, ideal i⟩

lemma trapBeam_direct (k : K) (p : Dyad i) (j : Side) :
    trapBeam k true p (idealDyad j) =
      (2 : K)⁻¹ • (trapPart k p (idealDyad j) + trapPart k p.mirror (idealDyad j)) := by
  funext x y
  rw [trapBeam_trapPart, show (idealDyad j).mirror = idealDyad j by
    simp [Dyad.mirror, idealDyad, reflect_ideal]]
  simp only [Pi.smul_apply, Pi.add_apply, show shade true = 1 from rfl]
  kring

/-- How the profile and ideal ground are placed on the two slots,
for one marked kick/input. -/
def modelDyad (i : Side) (m : Mark) (a : Profile) : Dyad i :=
  if m = .back then ⟨ideal i, a⟩ else ⟨a, ideal i⟩

lemma modelDyad_base (i m) : modelDyad i m (ideal i) = idealDyad i := by
  unfold modelDyad; split <;> rfl

lemma trapPart_part_left (i m k z a) (q : Dyad j) (x y) :
    trapPart k (modelDyad i m (parting z a)) q x y = (2 : K)⁻¹ •
      (trapPart k (modelDyad i m a) q x y +
        shade z • trapPart k (modelDyad i m a).mirror q x y) := by
  unfold modelDyad
  split <;> simp only [trapPart, surge, parting, Dyad.mirror, reflect_ideal, tide_add_a, tide_add_c,
    tide_smul_a, tide_smul_c] <;> kring

lemma trapPart_part_right (p : Dyad i) (j m k z a x y) :
    trapPart k p (modelDyad j m (parting z a)).turn x y = (2 : K)⁻¹ •
      (trapPart k p (modelDyad j m a).turn x y +
        shade z • trapPart k p (modelDyad j m a).turn.mirror x y) := by
  unfold modelDyad
  split <;> simp only [trapPart, surge, parting, Dyad.mirror, Dyad.turn, reflect_ideal,
    tide_add_b, tide_add_e,
    tide_smul_b, tide_smul_e] <;> kring

lemma trapBeam_exchange (i j m n k z a c) :
    trapBeam k z (modelDyad i m a) (modelDyad j n c).turn =
      trapPart k (modelDyad i m (parting z a)) (modelDyad j n (parting z c)).turn := by
  funext x y
  rw [trapBeam_trapPart, trapPart_part_left, trapPart_part_right, trapPart_part_right]
  kring

lemma trapPart_none_left (i m k) (q : Dyad j) :
    trapPart k (modelDyad i m 0) q = 0 := by
  funext x y
  unfold modelDyad; split <;> simp [trapPart, surge]

lemma trapPart_none_right (p : Dyad i) (j m k) :
    trapPart k p (modelDyad j m 0).turn = 0 := by
  funext x y
  unfold modelDyad; split <;> simp [trapPart, surge, Dyad.turn]

end

/-! ### Comparing profiles -/

variable {p p' : Dyad i} {q q' : Dyad j}

structure CopyDyad (p p' : Dyad i) : Prop where
  u : Copy p.u p'.u
  v : Copy p.v p'.v

lemma CopyDyad.turn (h : CopyDyad p p') : CopyDyad p.turn p'.turn := ⟨h.v, h.u⟩
lemma CopyDyad.fit (h : CopyDyad p p') : p.OK := ⟨h.u.fit, h.v.fit⟩
lemma CopyDyad.next (h : CopyDyad p p') : p'.OK := ⟨h.u.next, h.v.next⟩

lemma Dyad.OK.pol_fitQuartet (h : p.OK) (g : q.OK) (r s) :
    FitQuartet (pol true r p.u) (pol true s q.u) (pol true r p.v) (pol true s q.v) :=
  ⟨pol_fit h.1 _ _, pol_fit g.1 _ _, pol_fit h.2 _ _, pol_fit g.2 _ _⟩

section
variable [Loom] [Prime] [UniformPair] [Image] [Rotor] [Through] [Blue]
variable [IntegrationTheory] [QuadTheory] [FanTheory] [KIPTheory]

lemma copy_seed (i) : Copy (seed i) (ideal i) :=
  ⟨seed_fit i, ideal_fit i, (near_seed i).mono (by kgrow [])⟩

lemma copy_seedDyad (i) : CopyDyad (seedDyad i) (idealDyad i) := ⟨copy_seed i, copy_seed i⟩

lemma copy_modelDyad (i m) (h : Copy u a) : CopyDyad (slotDyad i m u) (modelDyad i m a) := by
  unfold slotDyad modelDyad
  split
  · exact ⟨copy_seed i, h⟩
  · exact ⟨h, copy_seed i⟩

end

def classEnv (i j : Side) (w : KC) :=
  fun x y => (ratio i x * ratio j y) • w

section
variable [Loom] [Prime] [Blue] [ArcTheory]

/-- Two pieces of the spectrum, after factoring out the central frequencies. -/
def beamCore (k : K) (z : Bool) (p : Dyad i) (q : Dyad j) :=
  classEnv i j (classicalPart k z p q) - if j = other i then trapBeam k z p q else 0

lemma classEnv_sheet (i j) {p : ℝ} {w} (hw : Price p w) : Sheet p (classEnv i j w) := by
  constructor
  · intro y hy
    have r := (ratio_wideArc i).mul ((ratio_wideArc j).wide y hy).wideArc
    simpa using! r.arcBound.smul (.const hw)
  intro x hx
  have r := ((ratio_wideArc i).wide x hx).wideArc.mul (ratio_wideArc j)
  simpa using! r.arcBound.smul (.const hw)

variable [IntegrationTheory] [GenericTheory] [QuadTheory] [KIPTheory] [ElemTheory]

lemma trapBeam_sheet (hp : p.OK) (hq : q.OK) (k z) : Sheet 0 (trapBeam k z p q) := by
  apply Sheet.sum
  intro r _
  apply Sheet.sum
  intro s _
  have ps : Price 0 (sign z r * sign z s) := by kgrow [sign_size z r, sign_size z s]
  simpa only [zero_add] using! ((hp.pol_fitQuartet hq r s).sheet [] i j (whirl i k)).smul ps

lemma trapBeam_shift (hp : CopyDyad p p') (hq : CopyDyad q q') (k z) :
    Sheet 0.9 (trapBeam k z p q - trapBeam k z p' q') := by
  simp only [trapBeam, ← Finset.sum_sub_distrib, ← smul_sub]
  apply Sheet.sum
  intro r _
  apply Sheet.sum
  intro s _
  have ps : Price 0 (sign z r * sign z s) := by kgrow [sign_size z r, sign_size z s]
  simpa only [zero_add] using! ((hp.fit.pol_fitQuartet hq.fit r s).shift
    (hp.next.pol_fitQuartet hq.next r s) (hp.u.pol true r).err (hq.u.pol true s).err
    (hp.v.pol true r).err (hq.v.pol true s).err [] i j (whirl i k)).smul ps

variable [CLogTheory] {k : K}

section
omit [GenericTheory] [QuadTheory]

lemma classicalPart_price (hp : p.OK) (hq : q.OK) (hk : IntK k) (z) :
    Price 0 (classicalPart k z p q) := by
  unfold classicalPart
  split
  · kgrow [tone_price i j hk, fitted_ip hp.2 hp.1, fitted_ip hq.2 hq.1]
  · exact .zero

lemma classicalPart_shift (hp : CopyDyad p p') (hq : CopyDyad q q') (hk : IntK k) (z) :
    classicalPart k z p q =[∼0.9] classicalPart k z p' q' := by
  unfold classicalPart Blur
  split
  · rw [show ∀ m a b c d : KC, m*a*b - m*c*d = m*(a*(b-d)+(a-c)*d) from by intros; kring]
    kgrow [tone_price i j hk, fitted_ip hp.fit.2 hp.fit.1, fitted_ip hq.next.2 hq.next.1,
      (hp.v.ip hp.u).price, (hq.v.ip hq.u).price]
  · simp

end

lemma beamCore_sheet (hp : p.OK) (hq : q.OK) (hk : IntK k) (z) :
    Sheet 0 (beamCore k z p q) := by
  have pt := classicalPart_price hp hq hk z
  unfold beamCore
  split
  · exact (classEnv_sheet _ _ pt).sub (trapBeam_sheet hp hq k z)
  · rw [sub_zero]; exact classEnv_sheet _ _ pt

lemma beamCore_shift (hp : CopyDyad p p') (hq : CopyDyad q q') (hk : IntK k) (z) :
    Sheet 0.9 (beamCore k z p q - beamCore k z p' q') := by
  have pt := (classicalPart_shift hp hq hk z).price
  unfold beamCore
  rw [sub_sub_sub_comm,
      show classEnv i j (classicalPart k z p q) - classEnv i j (classicalPart k z p' q') =
      classEnv i j (classicalPart k z p q - classicalPart k z p' q') by
        funext x y; exact (smul_sub ..).symm]
  split
  · exact (classEnv_sheet _ _ pt).sub (trapBeam_shift hp hq k z)
  · rw [sub_self, sub_zero]
    exact classEnv_sheet _ _ pt

/-- Replacing both the profiles and scalar amplitudes. -/
lemma beam_shift [LinChangeTheory] (hp : CopyDyad p p') (hq : CopyDyad q q')
    (hk : IntK k) (z) (a b : K) (ha : Price 0 a)
    (he : Price 0.9 (a * (f i * f j) - b)) :
    Sheet 0.9 (a • beam k z p q - b • beamCore k z p' q') := by
  have cost : Price 0 (a * (f i * f j)) := by kgrow [ha, Blue.f_size i, Blue.f_size j]
  have u := (beamCore_shift hp hq hk z).smul cost
  have v := (beamCore_sheet hp.next hq.next hk z).smul he
  rw [zero_add, smul_sub] at u
  rw [add_zero, sub_smul] at v
  have r := u.add v
  rw [sub_add_sub_cancel] at r
  refine r.congr fun x hx y hy => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, beam_spectrum hp.fit hq.fit hk z hx hy, mul_smul,
    beamCore, classEnv]
  split <;> rfl

end

/-! ### Classical part on mixed stencils -/

def accent (k : K) (i : Side) (m : Mark) :=
  if m = .rise then (if k = 0 then 0 else (g i 0)⁻¹) else 1

lemma accent_plain (k i t) : accent k i (plain t) = 1 := ite_eq_right (plain_ne _)

lemma accent_haze [Loom] [Prime] [Blue] (k i m) : accent k i m ≲ₖ[haze] 1 := by
  unfold accent; split_ifs <;> kgrow [center_size i]

lemma tap_ratio (i k m) :
    ∃ r : K, (∀ w : KC, tap k m (fun x => ratio i x • w) = r • w) ∧
      r - accent k i m = if m = .back then -step k * (g i 0)⁻¹ else 0 := by
  cases m
  · exact ⟨ratio i (spot k true), fun _ => tap_plain k true _, by simp [spot, accent]⟩
  · exact ⟨ratio i (spot k false), fun _ => tap_plain k false _, by simp [ratio, spot, accent]⟩
  · refine ⟨accent k i .rise, fun w => ?_, by simp⟩
    rw [tap_rise, ← sub_smul, smul_smul, ratio_zero, ratio, accent, ite_eq_left rfl]
    split
    · rename_i h; simp [h]
    · rename_i h; kring [show step k ≠ 0 from mul_ne_zero plank_pos.ne' h]

omit [Book] in
lemma low_step {k : K} (h : Price 0 k) : Price (2 * (1 - a₀)) (step k) := by
  unfold step; kgrow [h, plank_price]

lemma beat_classEnv [Loom] [Prime] [Blue] (i j) {k} (hk : Price 0 k) (m n)
    {w} (hw : Price 0 w) :
    beat k m n (classEnv i j w) =[∼0.9] (accent k i m * accent k j n) • w := by
  obtain ⟨r, hr, er⟩ := tap_ratio i k m
  obtain ⟨s, hs, es⟩ := tap_ratio j k n
  have t x : tap k n (classEnv i j w x) = ratio i x • s • w := by
    rw [← hs w, ← map_smul]
    congr 1; funext; simp [classEnv, mul_smul]
  have pr : Price 0.9 (r - accent k i m) := by
    rw [er]; split <;> kgrow [low_step hk, center_size i]
  have ps : Price 0.9 (s - accent k j n) := by
    rw [es]; split <;> kgrow [low_step hk, center_size j]
  rw [beat_tap, funext t, hr, Blur, smul_smul, ← sub_smul,
    show ∀ x y : K, r * s - x * y = (r - x) * s + x * (s - y) from by intros; kring]
  kgrow [pr, ps, accent_haze k i m, accent_haze k j n, hw]

end

/-!
## Direct-block model

We assemble the estimates for `direct`. We can model it even through
two finite differences. Calibration at the actual stationary solution
gives us the constant term (to sufficient accuracy). Beside the drift
and frequency-independent corrections, only the binding kernel remains.
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

/-! ### The scalar -/

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime]

/-- Zero harmonic adjusted delay. -/
def toneDC (i j : Side) :=
  delay i j - if j = other i then K.log (datum i.1) else 0

/-- Effective amplitude in the direct binding cost. -/
abbrev toll (i : Side) := f i * mass (other i)

variable [Through]

/-- Drift after adjusting classical delays, divided by impact parameter. -/
def stream (i : Side) :=
  (pot 0 (KS2.longitude 0 0) + ∑ j, mass j * toneDC i j) / beta i

lemma stream_drift (i) :
    stream i - drift i / beta i = -(mass (other i) * K.log (datum i.1)) / beta i := by
  simp only [stream, toneDC, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, drift, pot]

  rw [zero_mul, sub_zero, ← sub_div, ← add_sub_assoc, sub_right_comm]
  unfold mass
  rw [sub_self, zero_sub]

omit [Through] in
lemma toneDC_tone [CLogTheory] [IntegrationTheory] (i j) :
    tone i j 0 = toneDC i j := by
  rw [tone_zero, toneDC, retouch, hitTone_zero]
  split <;> kring

variable [IntegrationTheory] [ArcTheory] [ElemTheory] [Blue]

lemma stream_haze (i) :
    stream i - drift i / beta i ≲ₖ[haze] mass (other i) := by
  rw [stream_drift]
  have h := retouch_haze i IntK.zero
  rw [retouch, hitTone_zero] at h
  kgrow [h, Blue.beta_size i]

lemma stream_price [CLogTheory] [PrimeLaws] [KGeom] [KSphCalc] (i) : Price 0 (stream i) := by
  have s : Price 0 (∑ j, mass j * toneDC i j) := by
    apply Price.sum
    intro j _
    have h := tone_price i j IntK.zero
    rw [toneDC_tone] at h
    kgrow [h, Blue.mass_price j]
  unfold stream

  kgrow [gentle_pot.cost (KS2.longitude 0 0), s, Blue.beta_size i]

end

/-! ### Through differences -/

variable [Request] [Design] [Block]

section

/-- Matching a model as a function of the step size. -/
def Rule (k : K) (F G : K → KC) :=
  Mild 0.9 k fun l => F l - G (step l)

variable {k : K} {F G : K → KC}

lemma Rule.eqn (h : Rule k F G) {G' : K → KC} (e : ∀ x, G x = G' x) : Rule k F G' :=
  (funext e) ▸ h

lemma Rule.add {F' G' : K → KC} (h : Rule k F G) (h' : Rule k F' G') :
    Rule k (fun l => F l + F' l) (fun x => G x + G' x) := by
  unfold Rule at *
  simp only [add_sub_add_comm (F _) (F' _)]
  exact h.add h'

lemma Rule.sub {F' G' : K → KC} (h : Rule k F G) (h' : Rule k F' G') :
    Rule k (fun l => F l - F' l) (fun x => G x - G' x) := by
  unfold Rule at *
  simp only [sub_sub_sub_comm (F _) (F' _)]
  exact h.sub h'

lemma Rule.sum {ι : Type} {s : Finset ι} {f g : ι → K → KC}
    (h : ∀ i ∈ s, Rule k (f i) (g i)) :
    Rule k (fun l => ∑ i ∈ s, f i l) (fun x => ∑ i ∈ s, g i x) := by
  unfold Rule at *
  simp only [← Finset.sum_sub_distrib]
  exact Mild.sum h

lemma Rule.const {a b : KC} (e : a =[∼0.9] b) :
    Rule k (fun _ => a) (fun _ => b) :=
  ⟨e.price, by simp [rises], by simp [bends]⟩

lemma Rule.center (h : Rule k F G) : F 0 =[∼0.9] G 0 :=
  by simpa [Blur] using (show Mild _ _ _ from h).center

variable [ArcTheory]

lemma ArcBound.mild_all {p} (r : ArcBound p G) (hk : GoodK k) : Mild p k (fun t => G (step t)) := by
  by_cases z : step k = 0
  · exact ⟨by simpa using r.center, by simp [rises, z], by simp [bends, z]⟩
  · exact r.mild z (step_tiny hk)

lemma Rule.adjust (h : Rule k F G) (hk : GoodK k)
    {G' : K → KC} (e : ArcBound 0.9 (fun x => G x - G' x)) :
    Rule k F G' := by
  unfold Rule at *
  simpa using h.add (e.mild_all hk)

end

/-! ### AF model -/

variable [Book] [UniformPair]

/-- The binding-pair term of the direct block, after helicity averaging. -/
def mirrorCost (i : Side) (u v : Profile) (x : K) :=
  trapBeam 0 true (i := i) ⟨u, v⟩ (idealDyad (other i)) x 0

/-- One of the terms in `mirrorCost`, before polarization. -/
def slotCost (i : Side) (u v : Profile) (x : K) :=
  surge [] i (other i) 0 u (ideal (other i)) v (ideal (other i)) x 0

/-- The scalar binding cost between ideal profiles. -/
def groundCost (i : Side) : KC := slotCost i (ideal i) (ideal i) 0

lemma mirror_avg (i u v x) : mirrorCost i u v x =
    (2 : K)⁻¹ • (slotCost i u v x + slotCost i (reflect u) (reflect v) x) := by
  rw [mirrorCost, trapBeam_direct]
  simp only [trapPart, whirl_zero]
  rfl

lemma mirror_left (i v x) :
    mirrorCost i (ideal i) v x = slotCost i (ideal i) (parting true v) x := by
  simp only [mirror_avg, reflect_ideal, slotCost, parting, show shade true = 1 from rfl, one_smul,
    surge, tide_smul_c, tide_add_c]
  kring

lemma mirror_pure (i x) :
    mirrorCost i (ideal i) (ideal i) x = slotCost i (ideal i) (ideal i) x := by
  simp [mirror_left, parting_ideal]

lemma mirror_parts (i u x z) : mirrorCost i u u x =
    slotCost i (parting z u) (parting z u) x +
      slotCost i (parting (!z) u) (parting (!z) u) x := by
  simp only [mirror_avg, slotCost, parting, surge, tide_smul_c, tide_add_c, tide_add_a, tide_smul_a]
  cases z <;> simp only [shade, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;>
    kring

variable [Loom] [Prime]

section
variable [IntegrationTheory] [GenericTheory] [Blue] [ArcTheory] [ElemTheory] [QuadTheory]
variable [KIPTheory]

lemma mirror_arcBound (i) {a c} (ha : Sideband.Fit a) (hc : Sideband.Fit c) :
    ArcBound 0 (mirrorCost i a c) :=
  (trapBeam_sheet (i := i) (p:=⟨a, c⟩) ⟨ha, hc⟩ (q := idealDyad (other i))
    ⟨ideal_fit _, ideal_fit _⟩ 0 true).left 0 zero_mem_delta

omit [Loom] [Prime] [GenericTheory] [Blue] [ArcTheory] [ElemTheory] [QuadTheory] in
lemma slotCost_fitQuartet (i : Side) {a c} (ha : Sideband.Fit a) (hc : Sideband.Fit c) :
    FitQuartet a (ideal (other i)) c (ideal (other i)) :=
  ⟨ha, ideal_fit _, hc, ideal_fit _⟩

lemma slotCost_arcBound (i) {a c} (ha : Sideband.Fit a) (hc : Sideband.Fit c) :
    ArcBound 0 (slotCost i a c) :=
  ((slotCost_fitQuartet i ha hc).sheet [] i (other i) 0).left 0 zero_mem_delta

lemma groundCost_price (i) : Price 0 (groundCost i) :=
  (slotCost_arcBound i (ideal_fit _) (ideal_fit _)).center

end

def pairModel (i j : Side) (u v : Profile) (x : K) :=
  (mass j * toneDC i j * freq i x) • kip2 v u -
    if j = other i then toll i • mirrorCost i u v x else 0

variable [Blue] [CLogTheory] [IntegrationTheory]

lemma beamCore_pair (i j : Side) (u v : Profile) (x : K) :
    (mass j * f i) • beamCore 0 true (i := i) ⟨u, v⟩ (idealDyad j) x 0 =
    pairModel i j u v x := by
  simp only [beamCore, Pi.sub_apply, classEnv, ratio_zero, mul_one, classicalPart, ite_eq_left,
    pairModel, freq_ratio, toneDC_tone]
  rw [show kip2 (idealDyad j).v (idealDyad j).u = 1 from UniformPair.unit j,
    mul_one, ← KC.smul_def, smul_sub, smul_smul, smul_smul]
  rw [show mass j * f i * ratio i x * toneDC i j = mass j * toneDC i j * (f i * ratio i x) by kring]
  split
  · subst j; rw [mul_comm (mass _) (f i)]; rfl
  · simp

variable [Rotor] [Through] [FanTheory] [Image]

omit [CLogTheory] [IntegrationTheory] in
lemma volume_error (i j) : Price 0.9 (vol i * vol j - idealVol i * idealVol j) := by
  have h (i) : Price (1 - a₀) (vol i - idealVol i) := Image.length i
  rw [show ∀ a b c d : K, a * b - c * d = (a - c) * b + c * (b - d) from by intros; kring]
  kgrow [h i, h j, vol_price j, idealVol_price i]

omit [CLogTheory] [IntegrationTheory] in
lemma volume_direct (i j) : Price 0.9 (vol j ^ 2 * (f i * f j) - mass j * f i) := by
  rw [show mass j * f i = idealVol j * idealVol j * (f i * f j) by
    rw [idealVol_sq]; kring [(Blue.f_pos j).ne'], ← sub_mul, sq]
  kgrow [volume_error j j, Blue.f_size i, Blue.f_size j]

variable [ArcTheory] [ElemTheory] [GenericTheory] [LinChangeTheory] [KIPTheory] [QuadTheory]
variable [PoseTheory] [SidebandTheory]

variable {u v a c : Profile} {k : K}

lemma block_model (hk : GoodK k) (i j : Side) (hu : Copy u a) (hv : Copy v c) :
    Rule k (block i j u v) (pairModel i j a c) := by
  have r : Rule k (block i j u v)
      (fun x => vol j ^ 2 • beam 0 true (i := i) ⟨u, v⟩ (seedDyad j) x 0) :=
    (block_rule hk i j hu.fit hv.fit).mono expense_high
  have z := beam_shift (show CopyDyad (i := i) ⟨u, v⟩ ⟨a, c⟩ from ⟨hu, hv⟩)
    (copy_seedDyad j) IntK.zero true _ _ (by kgrow [vol_price j]) (volume_direct i j)
  apply r.adjust hk
  simpa only [Pi.sub_apply, Pi.smul_apply, beamCore_pair] using z.left 0 zero_mem_delta

lemma sample_pair {i j : Side} (h : i.1 ≠ j.1)
    (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    SmallDiff (pairError i j u v) := by
  have n : j ≠ other i := by rintro rfl; exact h rfl
  have d := block_model .one i j (.same hv) (.same hu)
  unfold Rule at d
  apply Mild.small (p := 0.9) _ le_rfl
  have w := ((sample_booked .one (show i ≠ j by rintro rfl; exact h rfl)
    hv hu).mono expense_high).add d
  simp only [sub_add_sub_cancel, pairModel, ite_eq_right n, sub_zero, toneDC, freq_step] at w
  exact w

/-! ### Direct model and calibration -/

variable [Kinematics] [MomentTheory] [PrimeLaws] [KGeom] [KSphCalc]

lemma direct_before (hk : GoodK k) (i) (hu : Copy u a) (hv : Copy v c) :
    Rule k (fun l => direct i l u v + (plank * speed i) • kip2 v u)
      (fun x => ((g i 0 + x) * stream i) • kip2 c a -
        toll i • mirrorCost i a c x) := by
  let p := pot 0 (KS2.longitude 0 0)
  have kinBeam : Rule k (fun l => kinSlot i l true u v + (plank * speed i) • kip2 v u)
      (fun x => (p * freq i x) • kip2 v u) := by
    unfold Rule
    simp only [freq_step]
    refine ((kinetic_error gentle_pot pot_axial hk i true hv.fit hu.fit).mono expense_high).congr
      ?_ ?_ ?_
    · rw [kinSlot_id .zero i true hu.fit.band hv.fit.band, sub_add_cancel]
    · rw [kinSlot_id hk i true hu.fit.band hv.fit.band, sub_add_cancel]
    · rw [kinSlot_id hk.neg i true hu.fit.band hv.fit.band, sub_add_cancel]
  have money : Price 0 p := gentle_pot.cost _
  replace kinBeam := kinBeam.adjust hk (G' := fun x => (p * freq i x) • kip2 c a) (by
    simp only [← smul_sub, mul_smul]
    simpa only [zero_add] using
      (ArcBound.const money).smul
        ((freq_wideArc _).arcBound.smul (ArcBound.const (hv.ip hu).price)))
  simp only [direct_blocks]
  have b := Rule.sum (s := Finset.univ) (fun j _ => block_model hk i j hu hv)
  have h := kinBeam.add b

  simp_rw [add_right_comm (kinSlot ..) ((plank * speed i) • _)] at h
  refine h.eqn fun x => ?_
  simp only [pairModel, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← add_sub_assoc, ← add_smul, ← add_mul, stream, freq]
  dsimp only [p]
  rw [mul_div_assoc', mul_div_assoc', mul_comm (g i 0 + x) (_ + _)]

variable [TubeTheory]

def baseline (i : Side) : KC := (g i 0 * stream i : K) - toll i • groundCost i

lemma baseline_rule (i) :
    ((plank * speed i : K) : KC) =[∼0.9] baseline i := by
  have h := (direct_before .zero i (copy_seed i) (copy_seed i)).center
  rw [seed_square, UniformPair.unit, mirror_pure, add_zero, KC.smul_def, KC.smul_def,
    mul_one, mul_one] at h
  apply Blur.trans _ h
  rw [Blur, ← sub_sub, sub_right_comm, sub_self, zero_sub]
  kgrow [direct_center i (seed_fit i)]

lemma remove_speed (i) (hu : Copy u a) (hv : Copy v c) :
    (plank * speed i) • kip2 v u =[∼0.9] baseline i * kip2 c a := by
  have p : Price 0 (baseline i) := by
    unfold baseline toll
    kgrow [stream_price i, center_size i, groundCost_price i,
      Blue.mass_price (other i), Blue.f_size i]
  rw [Blur, KC.smul_def,
    show ∀ x y z w : KC, x * y - z * w = (x - z) * y + z * (y - w) from by intros; kring]
  kgrow [p, (baseline_rule i).price, fitted_ip hv.fit hu.fit, (hv.ip hu).price]

/-- Model for the direct block after calibration. -/
def dirModel (i : Side) (a c : Profile) (x : K) : KC :=
  (x * stream i) • kip2 c a -
    toll i • (mirrorCost i a c x - groundCost i * kip2 c a)

lemma dirModel_rule (hk : GoodK k) (i) (hu : Copy u a) (hv : Copy v c) :
    Rule k (fun l => direct i l u v) (dirModel i a c) := by
  have h := (direct_before hk i hu hv).sub (.const (remove_speed i hu hv))
  simp only [add_sub_cancel_right] at h
  refine h.eqn fun x => ?_
  rw [baseline, dirModel]
  exact (show ∀ g x s t : K, ∀ p m d : KC,
    ((g + x) * s) • p - t • m - (↑(g * s) - t • d) * p =
      (x * s) • p - t • (m - d * p) from by intros; kring) _ _ _ _ _ _ _

end

/-!
## The diagonal in a moving band

Extract sharp estimates from the direct model. In particular we now use
strict positivity of the frozen-state curvature of the binding pair.
It gives positivity of the centered second difference for every carrier.
-/

open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

variable [Request] [Design] [Block]

/-! ### Stencil consequences -/

section
variable {k : K} {F G : K → KC}

lemma step_cost_all (hk : GoodK k) : Price 0.01 (step k) := by
  unfold step; kgrow [plank_price, (good_range hk).2]

lemma step_ne (hn : k ≠ 0) : step k ≠ 0 := mul_ne_zero plank_pos.ne' hn

lemma stride_neg (hn : k ≠ 0) : stride (-k) = -stride k := by simp [stride, hn]

lemma Rule.slope (h : Rule k F G) :
    rises k F =[∼0.9] rises k (fun l => G (step l)) := by
  simpa only [Blur, rises_sub] using (show Mild _ _ _ from h).first

lemma Rule.bends (h : Rule k F G) :
    Pale.bends k F =[∼0.9] Pale.bends k (fun l => G (step l)) := by
  simpa only [Blur, bends_sub] using (show Mild _ _ _ from h).second

lemma value_rise (k : K) (F : K → KC) : F k = F 0 + step k • rises k F := by
  by_cases z : k = 0
  · simp [z]
  · rw [rises, smul_inv_smul₀ (step_ne z), add_sub_cancel]

lemma Rule.value [ArcTheory] (h : Rule k F G) (hk : GoodK k) (r : ArcBound 0 G) :
    F k =[∼0.01] G 0 := by
  rw [value_rise k F]
  have pr : Price 0 (rises k F) := by kgrow [h.slope.price, (r.mild_all hk).first]
  rw [Blur, add_sub_right_comm]
  kgrow [h.center.price, pr, step_cost_all hk]

lemma Rule.normed (h : Rule k F G) (hk : GoodK k) (hz : Price (6 * (1 - a₀)) (F 0)) :
    (stride k)⁻¹ • F k =[∼0.9] rises k (fun l => G (step l)) := by
  apply Blur.trans _ h.slope
  rw [value_rise k F, smul_add]
  have e : (stride k)⁻¹ • step k • rises k F = rises k F := by
    by_cases z : k = 0
    · simp [z, rises]
    · rw [stride, ite_eq_right z, inv_smul_smul₀ (step_ne z)]
  rw [e, Blur, add_sub_cancel_right]
  kgrow [hz, stride_cost hk]

end

section
variable [Book] [UniformPair] [Loom] [Prime] [Through] {k : K} {u v a c : Profile}

lemma rise_dirModel (i a c) :
    rises k (fun l => dirModel i a c (step l)) =
      (if k = 0 then 0 else stream i) • kip2 c a -
      toll i • rises k (fun l => mirrorCost i a c (step l)) := by
  simp only [dirModel, rises, step_zero]; split
  · rename_i h; simp [h]
  · rename_i h
    generalize kip2 c a = w
    kring [step_ne h]

lemma bend_dirModel (i a c) :
    bends k (fun l => dirModel i a c (step l)) =
      -(toll i • bends k (fun l => mirrorCost i a c (step l))) := by
  simp only [dirModel, bends, step_neg, step_zero]
  kring

variable [Blue] [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
variable [LinChangeTheory] [KIPTheory] [QuadTheory]

omit [Through] in
lemma mirror_slope [SobTheory] (hk : GoodK k) (i) (hc : Sideband.Fit c)
    {W : K} (pw : ExactPrice 0 W) (hw : knorm2 c ≲ₖ[haze] W) :
    (rises k (fun l => mirrorCost i (ideal i) c (step l))).abs ≲ₖ[haze] W := by
  have keys := slotCost_fitQuartet i (ideal_fit i) (parting_fit hc true)
  have b := keys.beat_bound i (other i) 0 pw (fun d => by
    have h := bound_tide (ideal_tame i) (ideal_tame (other i)) keys.c.band (ideal_tame (other i))
      (nominal_size i) (nominal_size (other i)) d IntK.zero
    kgrow [h, hw, parting_squares hc.band true]) hk.neg [] .rise (plain true)
  simp only [beat_tap, tap_plain, tap_rise, step_neg, neg_neg, inv_neg, spot,
    neg_smul, ← smul_neg, neg_sub] at b
  simpa only [rises, step_zero, mirror_left] using! b

variable [CLogTheory] [PrimeLaws] [KGeom] [KSphCalc]

omit [LinChangeTheory] in
lemma dirModel_arcBound (i) (ha : Sideband.Fit a) (hc : Sideband.Fit c) :
    ArcBound 0 (dirModel i a c) := by
  have s : ArcBound 0 (fun x => x * stream i) := by
    exact ⟨.mul .id (.const _), fun x hx => by kgrow [(show High 0 x from hx), stream_price i]⟩
  apply ArcBound.sub
  · simpa only [zero_add] using! s.smul (.const (fitted_ip hc ha))
  · have p : Price 0 (groundCost i * kip2 c a) := by kgrow [groundCost_price i, fitted_ip hc ha]
    have t : Price 0 (toll i) := by unfold toll; kgrow [Blue.f_size i, Blue.mass_price (other i)]
    simpa only [zero_add] using!
      (ArcBound.const t).smul ((mirror_arcBound i ha hc).sub (.const p))

variable [Rotor] [FanTheory] [Image] [Kinematics] [MomentTheory] [PoseTheory]
variable [SidebandTheory] [TubeTheory]

/-- For use in the excitation form itself. -/
lemma direct_dirModel (hk : GoodK k) (i) (hu : Copy u a) (hv : Copy v c) :
    direct i k u v =[∼0.01] dirModel i a c 0 :=
  (dirModel_rule hk i hu hv).value hk (dirModel_arcBound i hu.next hv.next)

/-- Direct entry starting in the ground direction, divided by the step. -/
def start (i : Side) (k : K) (v : Profile) : KC :=
  (stride k)⁻¹ • direct i k (seed i) v

lemma start_rule (hk : GoodK k) (i) (hv : Copy v c) :
    start i k v =[∼0.9] rises k (fun l => dirModel i (ideal i) c (step l)) :=
  (dirModel_rule hk i (copy_seed i) hv).normed hk (direct_center i hv.fit)

lemma start_price (hk : GoodK k) (i) (hv : Sideband.Fit v) :
    Price 0 (start i k v) := by
  kgrow [(start_rule hk i (.same hv)).price,
    ((dirModel_arcBound i (ideal_fit i) hv).mild_all hk).first]

/-- Extra cancellation with an odd leading profile. -/
lemma start_odd (hk : GoodK k) (i) (hv : Copy v c) (he : parting true c = 0) :
    Price 0.9 (kip2 (seed i) v) ∧ Price 0.9 (start i k v) := by
  have ip : kip2 (ideal i) c = 0 := by
    have p := parting_ip (ideal_band i) hv.next.band true
    simpa only [parting_ideal, ite_eq_left, he, kip2_zero_right] using p
  constructor
  · simpa [Blur, ip] using (copy_seed i).ip hv
  have e : kip2 c (ideal i) = 0 := by rw [← kip2_conj_symm, ip, map_zero]
  simpa [Blur, rise_dirModel, e, rises, dirModel, mirror_left, he, slotCost, surge,
    tide_zero_c] using
    start_rule hk i hv

lemma start_haze [SobTheory] (hk : GoodK k) (i) (hv : Sideband.Fit v)
    {W : K} (pw : ExactPrice 0 W) (hw : knorm2 v ≲ₖ[haze] W) :
    (start i k v - (if k = 0 then 0 else stream i) • kip2 v (seed i)).abs
      ≲ₖ[haze] mass (other i) * W := by
  let s := if k = 0 then 0 else stream i
  have ps : Price 0 s := by unfold s; split; exact .zero; exact stream_price i
  let cost := rises k (fun l => mirrorCost i (ideal i) v (step l))
  have a : start i k v =[∼0.9] s • kip2 v (seed i) - toll i • cost := by
    apply (start_rule hk i (.same hv)).trans
    rw [rise_dirModel]
    exact ((((Copy.same hv).ip (copy_seed i)).symm).scale0 ps).sub .rfl
  have e := a.price
  rw [← sub_add] at e
  have H : cost.abs ≲ₖ[haze] W := mirror_slope hk i hv pw hw
  have t : toll i ≐ₖ[haze] mass (other i) := by unfold toll; kgrow [Blue.f_size i]
  change (start i k v - s • kip2 v (seed i)).abs ≲ₖ[haze] _
  kgrow [pw, e, H, t, Blue.mass_price (other i)]

end

/-! ### Speed and camber -/

variable [Book] [Loom] [Prime] [Through]

def diagonal (i : Side) (k : K) : K :=
  (direct i k (seed i) (seed i)).re

/-- Half the difference of diagonals, divided by stride. (At zero we default to `stream`.)
Used as speed. -/
def rate (k : K) (i : Side) : K :=
  if k = 0 then stream i else (diagonal i k - diagonal i (-k)) / (2 * stride k)

/-- Mean diagonal divided by stride squared; captures curvature. -/
def camber (k : K) (i : Side) : K :=
  (diagonal i k + diagonal i (-k)) / (2 * stride k ^ 2)

/-- Exact two-sided diagonal transport. -/
lemma diagonal_pair (i k) :
    diagonal i k = stride k ^ 2 * camber k i + step k * rate k i ∧
    diagonal i (-k) = stride k ^ 2 * camber k i - step k * rate k i := by
  unfold rate camber
  split
  · subst k
    rw [neg_zero, step_zero]
    generalize diagonal i 0 = w
    constructor <;> kring [stride_ne 0]
  · rename_i h
    rw [show step k = stride k from (ite_eq_right h).symm]
    constructor <;> kring [stride_ne k]

variable [Rotor] [FanTheory] [Blue] [QuadTheory] [KIPTheory]
variable [IntegrationTheory] [TubeTheory] [Kinematics] [MomentTheory] [PrimeLaws]

lemma diagonal_direct [AFTheory] {k} (hk : GoodK k) (i) :
    direct i k (seed i) (seed i) = diagonal i k :=
  (show ∀ x : KC, conj x = x → x = x.re from by intro x f; kring [f]) _
    (direct_flip hk i (seed_fit _) (seed_fit _))

variable [UniformPair] [Image] [ArcTheory] [ElemTheory] [GenericTheory] [LinChangeTheory]
variable [CLogTheory] [KGeom] [KSphCalc] [PoseTheory] [SidebandTheory]

lemma rate_rule [SobTheory] {k} (hk : GoodK k) (i) :
    rate k i - drift i / beta i ≲ₖ[haze] mass (other i) := by
  rw [rate]
  split
  · exact stream_haze i
  rename_i hn
  have a {l} (hl : GoodK l) (n : l ≠ 0) :
      (stride l)⁻¹ * diagonal i l - stream i ≲ₖ[haze] mass (other i) := by
    have h := start_haze hl i (seed_fit i) (W := 1) (by kgrow [])
      (by rw [seed_norm])
    have r : (start i l (seed i) - stream i • (1 : KC)).re ≲ₖ[haze] mass (other i) := by
      rw [ite_eq_right n, seed_square] at h
      kgrow [h]
    simpa [start, diagonal] using r
  have b := a hk.neg (neg_ne_zero.mpr hn)
  rw [stride_neg hn] at b
  rw [show _ - drift i / beta i =
      ((stride k)⁻¹ * diagonal i k - stream i +
        ((-stride k)⁻¹ * diagonal i (-k) - stream i)) / 2 +
        (stream i - drift i / beta i) from ?_]
  · kgrow [a hk hn, b, stream_haze i]
  · kring

lemma camber_rule {k} (hk : GoodK k) (i) :
    Price 0 (camber k i) ∧
      (k ≠ 0 → 0 < camber k i ∧ camber k i ≐ₖ[haze] mass (other i)) := by
  have cen : Price (6 * (1 - a₀)) (diagonal i 0) := by
    unfold diagonal
    kgrow [direct_center i (seed_fit i)]
  by_cases hn : k = 0
  · subst k
    refine ⟨?_, fun n => (n rfl).elim⟩
    rw [camber, neg_zero]
    kgrow [cen, stride_cost hk]
  let F := fun k => direct i k (seed i) (seed i)
  let G := slotCost i (ideal i) (ideal i)
  have p := (dirModel_rule hk i (copy_seed i) (copy_seed i)).bends
  rw [bend_dirModel] at p
  simp_rw [mirror_pure] at p
  have pb : bends k (fun l => G (step l)) =[∼0.01] (2 : K) • coeffZ G 2 := by
    simpa only [zero_add] using! (slotCost_arcBound i (ideal_fit i) (ideal_fit i)).bend
      (step_ne hn) (step_tiny hk) (step_cost_all hk)
  have t : 0 < toll i := mul_pos (Blue.f_pos i) (Blue.mass_pos _)
  have tm : toll i ≐ₖ[haze] mass (other i) := by unfold toll; kgrow [Blue.f_size i]
  have tp : Price 0 (toll i) := by kgrow [tm, Blue.mass_price (other i)]
  have h : bends k F =[∼0.01] -(toll i • (2 : K) • coeffZ G 2) :=
    (p.mono (by norm_num)).trans (by rw [Blur, neg_sub_neg]; exact (pb.scale0 tp).symm)

  have c := (slotCost_fitQuartet i (ideal_fit i) (ideal_fit i)).quartet.surge_curvature i (other i)
  let C := -(coeffZ G 2).re
  have cp : 0 < C ∧ C ≐ₖ[haze] 1 := by
    have a := (link i).pos
    have b := (link i).bend
    rw [c, neg_mul, ← mul_neg] at a b
    change 0 < _ * C at a
    change _ * C ≐ₖ[haze] 1 at b
    kgrow [a, b, center_size i]
  have diff : Price 0.01 (camber k i - toll i * C) := by
    let a := (bends k F - -(toll i • (2 : K) • coeffZ G 2)).re
    have w : camber k i - toll i * C = a / 2 + diagonal i 0 / (stride k) ^ 2 := by
      simp only [camber, stride, ite_eq_right hn, C, a, bends, F, diagonal, KC.smul_re, KC.sub_re,
        KC.neg_re]
      kring
    have pa : Price 0.01 a := by unfold a; kgrow [h.price]
    rw [w]
    kgrow [pa, cen, stride_cost hk]
  have z : 0 < camber k i ∧ camber k i ≐ₖ[haze] mass (other i) := by
    kgrow [cp, t, tm, diff, Blue.mass_price (other i)]
  exact ⟨by kgrow [z, Blue.mass_price (other i)], fun _ => z⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale
