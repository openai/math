module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIExpanded
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Local carriers of tube amplitudes

Intrinsic spinor characterization of ADS qpackwall tubes: `Expanded`
plus helicity. This gives the sharp joint bandwidth on synthesis.

* A profile with the phase (helicity) law corresponds bijectively, subject
  to equatorial support, to its polar film. The inverse uses any longitude
  gauge. Locally, to recover the profile from the film we need no angle
  coordinate for spin phase: only its character enters, and it has an explicit
  algebraic formula.
* On a patch of the tube, the phase of the polar profile is τ E + G φ
  (with axial angular momentum G frozen at the central longitude).
  After demodulation, holomorphic on spinor discs of width p−b, where
  the carrier energy has price −2b. These are the discs corresponding to
  relative resolution p.
* The carrier phase itself is holomorphic on much larger discs, width −b.
  Unmodulating we obtain bandwidth p in spinor space.
* Radiation correspondence: apply the sharp exchange between films to
  identify tubes exactly on both sides, including liftability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith

open ZoomCalc KSpin
open scoped ComplexConjugate
variable [Zoom]

/-! ## Algebraic synthesis -/

variable {p b : ℝ} {s : RayRow} {x : Rad} {g : Film}

/-- Tube condition without assuming softness of the spinor profile. -/
structure Localized (p : ℝ) (s : RayRow) (x : Rad) : Prop where
  helic : helic x
  film : PolarTube p s (polar s.r x)

theorem phase_origin (θ : K) : phase θ 0 = 0 := by simp [phase]

theorem helic_origin (h : helic x) : x 0 = 0 := by
  funext i
  have hw : winding i ≠ 0 := by fin_cases i <;> norm_num
  have e := h (K.pi / winding i) 0 i
  rw [phase_origin, mul_div_cancel₀ _ hw, KC.phase_pi, neg_one_mul] at e
  exact neg_eq_self.mp e.symm

theorem half_turn {k : K} (hk : IntK k) (i : Fin 2) :
    KC.phase (winding i * (K.pi * k)) = 1 := by
  rw [show winding i * (K.pi*k) = 2*K.pi*((winding i / 2)*k) by karith, ← KC.wave]
  have hw : IntK (winding i / 2) := by
    fin_cases i <;> norm_num
    · exact (IntK.natCast 2).neg
    · exact IntK.natCast 2
  exact (hw.mul hk).wave_eq_one

theorem polar_periodic (h : helic x) (r : KS3) (E φ v : K) {k : K} (hk : IntK k) :
    polar r x (E, φ + 2*K.pi*k, v) = polar r x (E, φ, v) := by
  funext i
  simp only [polar_eq, polarPt_period _ _ _ _ hk, Pi.smul_apply]
  rw [h, half_turn hk, one_mul]

theorem tube_localized (hx : Tube p s x) : Localized p s x :=
  ⟨hx.ess.2, lifts_polar _ hx.ess.softZ.lifts, polar_periodic hx.ess.2 _,
    hx.support, hx.hol⟩

/-- Every helicity amplitude can be read in any polar coordinates. -/
theorem helic_read (h : helic x) (r : KS3) {y : Polar} (he : 0 < y.1) (θ : K) (i : Fin 2) :
    x (phase θ (polarPt r y)) i =
      (gauge y.1)⁻¹ • (KC.phase (winding i * θ) * polar r x y i) := by
  rw [polar_eq, Pi.smul_apply, mul_smul_comm, inv_smul_smul₀ (gauge_pos he).ne', h]

theorem unpolar_origin (r : KS3) (g : Film) : unpolar r g 0 = 0 := by
  rw [unpolar, ite_eq_left rfl]

/-- Apply the definition of synthesis, with its witness. -/
theorem unpolar_at (r : KS3) (g : Film) {z : Sp} (hz : z ≠ 0) (i : Fin 2) :
    ∃ (y : Polar) (θ : K), 0 < y.1 ∧ z = phase θ (polarPt r y) ∧
      unpolar r g z i = (gauge y.1)⁻¹ • (KC.phase (winding i * θ) * g y i) := by
  obtain ⟨he, _, e⟩ := polarWitness_spec r hz
  rw [unpolar, ite_eq_right hz]
  exact ⟨_, _, he, e, rfl⟩

theorem unpolar_polar (h : helic x) (r : KS3) : unpolar r (polar r x) = x := by
  funext z
  by_cases hz : z = 0
  · rw [hz, unpolar_origin, helic_origin h]
  funext i
  obtain ⟨y, θ, he, e, eq⟩ := unpolar_at r (polar r x) hz i
  rw [eq, e, helic_read h _ he]

namespace Dial

variable (d : Dial p b s)
include d

theorem active (hg : PolarTube p s g) {y : Polar} (hy : g y ≠ 0) :
    0 < y.1 ∧ |y.2.2| < 1 :=
  let ⟨e, a⟩ := hg.support _ _ _ hy
  ⟨d.energy_pos e, KS2.equator_abs_lt_one (d.offset_high a)⟩

private theorem same (hg : PolarTube p s g) {y y' : Polar} {θ θ' : K}
    (e : phase θ (polarPt s.r y) = phase θ' (polarPt s.r y')) (hy : g y ≠ 0) (i : Fin 2) :
    (gauge y.1)⁻¹ • (KC.phase (winding i * θ) * g y i) =
      (gauge y'.1)⁻¹ • (KC.phase (winding i * θ') * g y' i) := by
  obtain ⟨h, hv⟩ := d.active hg hy
  obtain ⟨E, φ, v⟩ := y
  obtain ⟨E', φ', v'⟩ := y'
  change 0 < E at h
  change |v| < 1 at hv
  obtain ⟨rfl, rfl, k, l, hk, hl, rfl, et⟩ := polar_unique h hv e
  have eθ : θ' = θ + K.pi*(l+l-k) := by karith [et]
  rw [hg.periodic _ _ _ hk, eθ, mul_add (winding i), KC.phase_add,
    half_turn ((hl.add hl).sub hk), mul_one]

theorem synthesis (hg : PolarTube p s g) {y : Polar}
    (he : 0 < y.1) (θ : K) (i : Fin 2) :
    unpolar s.r g (phase θ (polarPt s.r y)) i =
      (gauge y.1)⁻¹ • (KC.phase (winding i * θ) * g y i) := by
  have h : phase θ (polarPt s.r y) ≠ 0 := by
    rwa [← erg_pos, erg_phase, erg_polarPt, max_eq_left he.le]
  obtain ⟨u, ψ, _, e, eq⟩ := unpolar_at s.r g h i
  rw [eq]
  by_cases hu : g u = 0
  · by_cases hy : g y = 0
    · simp only [hu, hy, Pi.zero_apply, mul_zero, smul_zero]
    · exact (same d hg e hy i).symm
  · exact same d hg e.symm hu i

theorem helic_unpolar (hg : PolarTube p s g) : helic (unpolar s.r g) := by
  intro θ z i
  by_cases h : z = 0
  · rw [h, phase_origin, unpolar_origin, Pi.zero_apply, mul_zero]
  obtain ⟨y, ψ, he, e, eq⟩ := unpolar_at s.r g h i
  rw [eq, e, ← phase_add, d.synthesis hg he, mul_add, KC.phase_add, mul_assoc, mul_smul_comm]

theorem polar_unpolar (hg : PolarTube p s g) : polar s.r (unpolar s.r g) = g := by
  funext y
  by_cases he : 0 < y.1
  · funext i
    rw [polar_eq, Pi.smul_apply, ← phase_zero (polarPt s.r y), d.synthesis hg he,
      smul_inv_smul₀ (gauge_pos he).ne', mul_zero, KC.phase_zero, one_mul]
  · exact (not_not.mp (fun h => he (polar_ne.mp h).1)).trans
      (not_not.mp (fun h => he (d.active hg h).1)).symm

theorem localized_unpolar (hg : PolarTube p s g) : Localized p s (unpolar s.r g) :=
  ⟨d.helic_unpolar hg, (d.polar_unpolar hg).symm ▸ hg⟩

end Dial

/-! ## Sections and angular gauge factor -/

/-- The coordinates y give z, up to phase. -/
structure ReadsPolar (r : KS3) (z : Sp) (y : Polar) : Prop where
  ne : z ≠ 0
  energy : erg z = y.1
  heading : KS2.rotate r⁻¹ (dir z) = KS2.longitude y.2.1 y.2.2

def fiberIP (i : Fin 2) : Sp → Sp → KC :=
  arr2 spIP (Function.swap spIP) i

/-- The transition scalar from polar film to helicity component i.
Use `a = polarPt r y`. -/
def transition (i : Fin 2) (z a : Sp) : KC :=
  (gauge (erg z))⁻¹ • ((4*erg z)⁻¹ • fiberIP i z a)^4

theorem fiber_free (i : Fin 2) : FreeBil (fiberIP i) := by
  fin_cases i
  · exact free_spIP
  · exact free_spIP.symm

theorem phase_four (t : K) : KC.phase t ^ 4 = KC.phase (4*t) := by
  rw [show 4*t = t+t+(t+t) by karith, KC.phase_add, KC.phase_add]
  ring

theorem fiber_power (i : Fin 2) (a : Sp) (θ : K) (h : erg a ≠ 0) :
    ((4*erg a)⁻¹ • fiberIP i (phase θ a) a)^4 = KC.phase (winding i * θ) := by
  have e (c : KC) : (4*erg a)⁻¹ • (c * spIP a a) = c := by
    rw [spIP_self, show a ⬝ᵥ a = 4*erg a by rw [erg]; karith,
      mul_comm c, ← KC.smul_def, inv_smul_smul₀ (mul_ne_zero (by karith) h)]
  rw [phase_eq_spC]
  fin_cases i
  · change ((4*erg a)⁻¹ • spIP (spC _ _) _)^4 = KC.phase (-4 * θ)
    rw [spIP_spC_left, e, KC.conj_phase, phase_four, mul_neg, neg_mul]
  · change ((4*erg a)⁻¹ • spIP _ (spC _ _))^4 = KC.phase (4 * θ)
    rw [spIP_spC_right, e, phase_four]

namespace ReadsPolar

variable {r : KS3} {z : Sp} {y : Polar}

theorem pos (h : ReadsPolar r z y) : 0 < y.1 := h.energy ▸ erg_pos.mpr h.ne

theorem exists_phase (h : ReadsPolar r z y) :
    ∃ θ, phase θ (polarPt r y) = z := by
  apply exists_sp_phase
  · rw [erg_polarPt, h.energy, max_eq_left h.pos.le]
  · obtain ⟨E, φ, v⟩ := y
    have e : 0 < E := h.pos
    rw [dir_polarPt _ e, lon]
    simpa only [rot_back] using congrArg (KS2.rotate r) h.heading.symm

theorem of_phase {θ : K} (he : 0 < y.1) (e : z = phase θ (polarPt r y)) :
    ReadsPolar r z y := by
  obtain ⟨E, φ, v⟩ := y
  change 0 < E at he
  have hy : erg z = E := by rw [e, erg_phase, erg_polarPt_of_pos r he]
  exact ⟨erg_pos.mp (hy.trans_gt he), hy,
    by rw [e, dir_phase, dir_polarPt r he, lon, back_rot]⟩

theorem pt (r : KS3) (he : 0 < y.1) : ReadsPolar r (polarPt r y) y :=
  of_phase he (phase_zero _).symm

theorem exists_of_ne (r : KS3) (hz : z ≠ 0) : ∃ y, ReadsPolar r z y :=
  let ⟨e, _, h⟩ := polarWitness_spec r hz
  ⟨_, of_phase e h⟩

theorem exists_of_support (r : KS3) (hx : helic x) (hz : x z ≠ 0) : ∃ y, ReadsPolar r z y :=
  exists_of_ne r (fun e => hz (by rw [e, helic_origin hx]))

theorem formula (h : ReadsPolar r z y) (hx : helic x) (i : Fin 2) :
    x z i = transition i z (polarPt r y) * polar r x y i := by
  obtain ⟨θ, e⟩ := h.exists_phase
  have hp := h.pos
  have hn : erg (polarPt r y) ≠ 0 := by rw [erg_polarPt, max_eq_left hp.le]; exact hp.ne'
  rw [← e, helic_read hx r hp, transition, erg_phase, fiber_power _ _ _ hn,
    erg_polarPt, max_eq_left hp.le, smul_mul_assoc]

theorem polar_ne (h : ReadsPolar r z y) (hx : helic x) (hz : x z ≠ 0) :
    polar r x y ≠ 0 := by
  intro e
  apply hz
  funext i
  rw [h.formula hx, e, Pi.zero_apply, mul_zero]

end ReadsPolar

/-! ## The tube support condition -/

namespace Dial

variable (d : Dial p b s)
include d

theorem to_patch (hx : Localized p s x) {z : Sp} (hz : x z ≠ 0) {y : Polar}
    (h : ReadsPolar s.r z y) : s.Patch p y.2.1 z := by
  obtain ⟨c, a⟩ := hx.film.support _ _ _ (h.polar_ne hx.helic hz)
  have e : s.lat z = y.2.2 := by
    rw [RayRow.lat, RayRow.view, h.heading,
      KS2.longitude_z _ (KS2.equator_abs_lt_one (d.offset_high a)).le]
  refine ⟨by rw [h.energy]; exact c, by rwa [e], ?_⟩
  rw [e, RayRow.view, h.heading, sub_self]
  exact .zero

theorem support (hx : Localized p s x) {z : Sp} (hz : x z ≠ 0) :
    ∃ φ, s.Patch p φ z :=
  let ⟨_, h⟩ := ReadsPolar.exists_of_support s.r hx.helic hz
  ⟨_, d.to_patch hx hz h⟩

variable {φ : K} {z : Sp}

theorem point (h : s.Patch p φ z) : ExactPrice (-b) z :=
  have e : ExactPrice (2*(-b)) (erg z) := by
    rw [mul_neg, ← neg_mul]
    exact d.energy h.energy
  ⟨price_erg.mp e.price, low_erg.mp e.low⟩

theorem big (h : s.Patch p φ z) : 1 < erg z := by
  have e := Price.one.high (by linarith only [d.pos] : -2*b < 0)
    |>.abs_lt (d.energy h.energy).low
  rwa [abs_one, abs_of_nonneg (erg_nonneg _)] at e

theorem belt (h : s.Patch p φ z) : High 0 (s.lat z) := d.offset_high h.strip

theorem meridian (h : s.Patch p φ z) : Price p (s.bearing φ z - φ) :=
  KS2.price_azimuth_sub (d.belt h) d.pulse h.span

theorem to_support (h : s.Patch p φ z) {y : Polar} (a : ReadsPolar s.r z y) :
    Price (-p) (y.1 - s.F y.2.1) ∧ Price (-p) (s.F 0 * y.2.2) := by
  have g := h.span
  rw [RayRow.view, a.heading] at g
  obtain ⟨v, k, hk, e⟩ := KS2.price_of_longitude_sub (d.belt h) d.pulse g
  constructor
  · have u : Price p (y.2.1 - (φ + K.pi*(k+k))) := by
      rw [show y.2.1 - (φ + K.pi*(k+k)) = y.2.1 - φ - k*(2*K.pi) by karith]
      exact e
    have du := d.oscF u
    rw [d.periodF φ (hk.add hk)] at du
    rw [← a.energy]
    exact h.energy.sub_trans du.sub_symm
  · rw [d.offset, ← sub_add_cancel y.2.2 (s.lat z)]
    exact (v.mono (by linarith only [d.le])).add (d.offset.mp h.strip)

end Dial
/-! ## Lifting through the inverse -/

section

variable {A R : Type} [Reps A R] {U : Set A} {z : A → Sp}

/-- To lift families supported off low energy, one can restrict to nonzero spinors. -/
theorem lifts_big {B S : Type} [Reps B S] [Zero B] {f : A → B}
    (hz : LiftsOn z U)
    (hb : ∀ a ∈ U, f a ≠ 0 → 1 < erg (z a))
    (hf : LiftsOn f {a | a ∈ U ∧ z a ≠ 0}) :
    LiftsOn f U := by
  have e := hz.post lifts_erg
  refine LiftsOn.glue₂ (DetectOn.lt (.const 0) e) (DetectOn.lt e (.const 1)) ?_ ?_ ?_
  · intro a _
    rcases lt_or_ge 0 (erg (z a)) with g|g
    · exact .inl g
    · exact .inr (g.trans_lt zero_lt_one)
  · exact hf.mono fun _ ha => ⟨ha.1, erg_pos.mp ha.2⟩
  · exact (LiftsOn.const 0).congr fun _ ha =>
      (not_not.mp fun n => ha.2.not_ge (hb _ ha.1 n).le).symm

theorem lifts_transition (i : Fin 2) {u : A → Sp}
    (hz : LiftsOn z U) (hn : ∀ a ∈ U, z a ≠ 0) (hu : LiftsOn u U) :
    LiftsOn (fun a => transition i (z a) (u a)) U :=
  let e := hz.post lifts_erg
  ((e.post lifts_gauge).inv (fun a ha => (gauge_pos (erg_pos.mpr (hn a ha))).ne')).smul
    ((((LiftsOn.const 4 |>.mul e).inv
      (fun a ha => mul_ne_zero (by karith) (erg_pos.mpr (hn a ha)).ne')).smul
      ((fiber_free i).lifts hz hu)).pow 4)

theorem lifts_view {s : A → RayRow}
    (hr : LiftsOn (fun a => (s a).r) U) (hz : LiftsOn z U)
    (hn : ∀ a ∈ U, z a ≠ 0) :
    LiftsOn (fun a => (s a).view (z a)) U := by
  have l : Lifts (fun p : KS3 × KS2 => KS2.rotate p.1⁻¹ p.2) :=
    ⟨(fun p => S2.rotate p.1⁻¹ p.2), fun _ _ _ h => h.fst.ks3_inv.ks2_rotate h.snd⟩
  exact (hr.pair (liftsOn_dir.comp hz hn)).post l

theorem Localized.active (hx : Localized p s x) (hs : RowGood p s) {z : Sp} (hz : x z ≠ 0) :
    1 < erg z ∧ High 0 (s.lat z) :=
  let ⟨_, d⟩ := exists_dial hs
  let ⟨_, h⟩ := d.support hx hz
  ⟨d.big h, d.belt h⟩

variable {p : A → ℝ} {s : A → RayRow} {x : A → Rad}

/-- Pointwise synthesis preserves liftability. -/
theorem lifts_read (hs : ∀ a ∈ U, RowGood (p a) (s a))
    (hr : LiftsOn (fun a => (s a).r) U)
    (hx : ∀ a ∈ U, Localized (p a) (s a) (x a))
    (hz : LiftsOn z U)
    (hf : ∀ V ⊆ U, ∀ y : A → Polar, LiftsOn y V →
      LiftsOn (fun a => polar (s a).r (x a) (y a)) V) :
    LiftsOn (fun a => x a (z a)) U := by
  refine lifts_big hz (fun _ ha g => ((hx _ ha).active (hs _ ha) g).1) ?_
  let W := {a | a ∈ U ∧ z a ≠ 0}
  have k : W ⊆ U := fun _ h => h.1
  refine lifts_angle (lifts_view (hr.mono k) (hz.mono k) (fun _ h => h.2))
    (fun _ ha g => ((hx _ ha.1).active (hs _ ha.1) g).2) ?_
  intro V j y ly eq
  have hu := j.trans k
  have ly' := ((hz.mono hu).post lifts_erg).pair ly
  have lp := ((hr.mono hu).pair ly').post lifts_polarPt
  apply LiftsOn.pi
  intro i
  refine ((lifts_transition i (hz.mono hu) (fun _ h => (j h).2) lp).mul
    ((hf V hu _ ly').apply i)).congr ?_
  intro a ha
  have e : ReadsPolar (s a).r (z a) (erg (z a), y a) :=
    ⟨(j ha).2, rfl, (eq a ha).symm⟩
  exact (e.formula (hx a (hu ha)).helic i).symm

theorem liftPacket_polar (hs : ∀ a ∈ U, RowGood (p a) (s a))
    (hr : LiftsOn (fun a => (s a).r) U)
    (hx : ∀ a ∈ U, Localized (p a) (s a) (x a)) :
    LiftPacket (fun a => polar (s a).r (x a)) U ↔ LiftPacket x U := by
  constructor
  · intro h
    exact lifts_read (U := (Prod.fst ⁻¹' U : Set (A × Sp)))
      (x := fun a => x a.1) (s := fun a => s a.1) (p := fun a => p a.1)
      (fun a => hs a.1) (hr.comp LiftsOn.id.fst fun _ ha => ha) (fun a => hx a.1) LiftsOn.id.snd
      (fun _ j _ ly => h.comp (LiftsOn.id.fst.pair ly) fun _ ha => j ha)
  · intro h
    have r : LiftsOn (fun a : A × Polar => (s a.1).r) (Prod.fst ⁻¹' U) :=
      hr.comp LiftsOn.id.fst fun _ ha => ha
    exact (LiftsOn.id.snd.fst.post lifts_gauge).smul
      (h.comp (LiftsOn.id.fst.pair ((r.pair LiftsOn.id.snd).post lifts_polarPt)) fun _ ha => ha)

end

theorem Localized.lifts (hx : Localized p s x) (hs : RowGood p s) : Lifts x :=
  lifts_read (fun _ _ => hs) (.const _) (fun _ _ => hx) LiftsOn.id
    (fun _ _ _ ly => ly.post hx.film.lifts)
/-! ## Patch radii -/

namespace Dial

variable (d : Dial p b s)
include d

variable {φ : K} {z w : Sp}

/-- Recognize the patch without first recalculating latitude exactly. -/
theorem build (he : Price (-p) (erg z - s.F φ)) {v : K} (hv : Price (2*b-p) v)
    (h : Price p ((s.view z).1 - (KS2.longitude φ v).1)) :
    s.Patch p φ z := by
  have α : 0 < 2*b-p := sub_pos.mpr d.sep
  have v₀ := hv.high α
  have hl : Price p (s.lat z - v) := by
    have hl : Price p (s.lat z - (KS2.longitude φ v).1 2) := h.apply 2
    rwa [KS2.longitude_z _ (KS2.equator_abs_lt_one v₀).le] at hl
  have pl : Price (2*b-p) (s.lat z) := by
    rw [← sub_add_cancel (s.lat z) v]
    exact (hl.mono (by linarith only [d.le])).add hv
  exact ⟨he, d.offset.mpr pl,
    h.sub_trans (KS2.price_longitude_sub v₀ (pl.high α) (by simp) hl.sub_symm)⟩

theorem recenter (h : s.Patch p φ z) {θ : K} (g : Price p (θ-φ)) :
    s.Patch p θ z :=
  have w := d.belt h
  ⟨h.energy.sub_trans (d.oscF g).sub_symm, h.strip,
    h.span.sub_trans (KS2.price_longitude_sub w w g.sub_symm (by simp))⟩

theorem price_view (h : s.Patch p φ z) {q : ℝ} (g : Price (q-b) (w-z)) :
    Price q ((s.view w).1 - (s.view z).1) := by
  rw [RayRow.view, RayRow.view, ← price_krad_iff, krad_rotate_sub, price_krad_iff]
  exact ((price_sub_dir (d.point h).low g.sub_symm).mono (by linarith)).sub_symm

theorem high_dir (h : s.Patch p φ z) {q : ℝ} (g : High q (w-z)) :
    High (q+b) ((dir w).1 - (dir z).1) :=
  let ⟨_, hr, gr⟩ := g
  ⟨_, by linarith only [hr], (price_sub_dir (d.point h).low gr.sub_symm).sub_symm⟩

theorem high_view (h : s.Patch p φ z) {q : ℝ} (g : High q (w-z)) :
    High (q+b) ((s.view w).1 - (s.view z).1) := by
  rw [RayRow.view, RayRow.view, ← high_krad_iff, krad_rotate_sub, high_krad_iff]
  exact d.high_dir h g

theorem price_in (h : s.Patch p φ z) (g : w ∈ disc (-b) z) :
    ExactPrice (-b) w := by
  have hw : High (-b) (w-z) := g
  simpa only [add_sub_cancel] using (d.point h).add hw

theorem fuel_in (h : s.Patch p φ z) (g : w ∈ disc (-b) z) :
    ExactPrice (-2*b) (erg w) := by
  rw [show -2*b = 2*(-b) by linarith]
  exact ⟨price_erg.mpr (d.price_in h g).price, low_erg.mpr (d.price_in h g).low⟩

theorem widen (g : Price (p-b) (w-z)) : w ∈ disc (-b) z :=
  g.high (by linarith only [d.pulse])

theorem widen' (g : w ∈ disc (p-b) z) : w ∈ disc (-b) z :=
  d.widen (High.price g)

theorem stable (h : s.Patch p φ z) (g : Price (p-b) (w-z)) : s.Patch p φ w :=
  have u : Price (-p) (erg w - erg z) :=
    (price_sub_erg (d.price_in h (d.widen g)).price (d.point h).price g).mono
      (by linarith only [d.le])
  d.build (u.sub_trans h.energy) (d.offset.mp h.strip) ((d.price_view h g).sub_trans h.span)

theorem stable' (h : s.Patch p φ z) (g : w ∈ disc (p-b) z) : s.Patch p φ w :=
  d.stable h (High.price g)

theorem atlas (h : s.Patch p φ z) :
    ReadsPolar s.r z (erg z, s.bearing φ z, s.lat z) :=
  ⟨(d.point h).low.ne_zero, rfl,
    (KS2.longitude_azimuth _ (KS2.fore_pos (d.belt h) (h.span.high d.pulse))).symm⟩

theorem view_in (h : s.Patch p φ z) (g : w ∈ disc (-b) z) :
    (s.view w).1 ∈ disc 0 (KS2.longitude φ (s.lat z)).1 :=
  ((d.high_view h g).mono (by linarith : (0:ℝ) ≤ -b+b)).sub_trans (h.span.high d.pulse)

end Dial

/-! ## Holomorphy of the carrier -/

/-- The azimuth difference from the chart angle is globally bounded,
even off the patch. -/
theorem price_azimuth (φ : K) (n : Fin 3 → K) :
    Price 0 (KS2.azimuth φ n - φ) :=
  Price.pi_const.of_abs_le (by
    rw [abs_of_pos K.pi_pos]
    exact (KS2.abs_azimuth_sub_le ..).trans (by karith [K.pi_pos]))

namespace Dial

variable (d : Dial p b s) {φ : K} {z : Sp}
include d

theorem price_carrier (h : s.Patch p φ z) (w : Sp) (g : w ∈ disc (-b) z) :
    Price (-2*b) (s.carrier φ w) :=
  ((d.time.mul (d.fuel_in h g).price).mono (by linarith : -2*b ≤ 0+ -2*b)).add
    (((d.turn φ).mul (price_azimuth φ (s.view w).1)).mono (by linarith))

variable [ArcTheory]

theorem hol_view (h : s.Patch p φ z) :
    Hol (fun w => (s.view w).1) (disc (-b) z) :=
  fun _ a g => KSph.arc_iff.mp (arc_rotate s.r⁻¹ (hol_dir (d.point h).low a g))

theorem hol_lat (h : s.Patch p φ z) : Hol s.lat (disc (-b) z) := (d.hol_view h).apply 2

variable [ElemTheory]

theorem hol_bearing (h : s.Patch p φ z) : Hol (s.bearing φ) (disc (-b) z) :=
  (KS2.hol_azimuth (d.belt h)).comp (d.hol_view h) (fun _ g => d.view_in h g)

theorem hol_carrier (h : s.Patch p φ z) : Hol (s.carrier φ) (disc (-b) z) :=
  ((Hol.const _).mul (hol_erg.mono (Set.subset_univ _))).add
    ((Hol.const _).mul ((d.hol_bearing h).sub (.const _)))

theorem high_bearing (h : s.Patch p φ z) {w : Sp} (g : w ∈ disc (p-b) z) :
    High p (s.bearing φ w - s.bearing φ z) := by
  have e := ((d.hol_bearing h).sub (Hol.const φ)).high_sub_disc
    (fun _ _ => price_azimuth ..) (d.widen' g) mem_disc_self g
  rw [sub_sub_sub_cancel_right] at e
  exact e.mono (by linarith)

end Dial

/-! ## Cell geometry in polar coordinates -/

def track (p : ℝ) (s : RayRow) (y : Polar) : Prop :=
  Price (-p) (y.1 - s.F y.2.1) ∧ Price (-p) (s.F 0 * y.2.2)

def cell (p : ℝ) (s : RayRow) (y : Polar) : Set Polar :=
  {u | High p ((u.1-y.1)/(s.F 0)) ∧ High p (u.2-y.2)}

def chart (s : RayRow) (φ : K) (z : Sp) : Polar :=
  (erg z, s.bearing φ z, s.lat z)

variable {y u : Polar}

theorem cell_self : y ∈ cell p s y := by simp [cell]

theorem cell_symm (h : u ∈ cell p s y) : y ∈ cell p s u :=
  ⟨by rw [← neg_sub, neg_div]; exact h.1.neg, h.2.sub_symm⟩

namespace Dial

variable (d : Dial p b s) {φ : K} {z : Sp}
include d

theorem chart_track (h : s.Patch p φ z) : track p s (chart s φ z) :=
  d.to_support h (d.atlas h)

theorem put (h : track p s y) (a : ReadsPolar s.r z y) : s.Patch p y.2.1 z :=
  d.build (by rw [a.energy]; exact h.1) (d.offset.mp h.2) (by
    rw [RayRow.view, a.heading, sub_self]
    exact .zero)

theorem pt (h : track p s y) : s.Patch p y.2.1 (polarPt s.r y) :=
  d.put h (.pt _ (d.energy_pos h.1))

theorem track_cell (h : track p s y) (g : u ∈ cell p s y) : track p s u := by
  constructor
  · have e : Price (-p) (u.1-y.1) :=
      (d.radial.mp g.1).price.mono (by linarith only [d.le])
    exact (e.sub_trans h.1).sub_trans (d.oscF g.2.fst.price).sub_symm
  · rw [d.offset, ← sub_add_cancel u.2.2 y.2.2]
    exact (g.2.snd.price.mono (by linarith only [d.le])).add (d.offset.mp h.2)

theorem ceil (h : track p s y) : High 0 y.2.2 :=
  d.offset_high h.2

theorem chart_bearing (h : track p s y) (q : Price p (y.2.1-φ)) :
    s.bearing φ (polarPt s.r y) = y.2.1 := by
  rw [RayRow.bearing, RayRow.view, (ReadsPolar.pt s.r (d.energy_pos h.1)).heading]
  refine KS2.azimuth_longitude (KS2.equator_abs_lt_one (d.ceil h)) ?_
  have e := (q.high d.pulse).abs_lt
    (sub_zero (0:ℝ) ▸ (ExactPrice.pi_const.div two).low : Low 0 (K.pi/2))
  rwa [abs_of_pos (by karith [K.pi_pos] : 0 < K.pi/2)] at e

variable [ElemTheory] [ArcTheory]

theorem to_cell (h : s.Patch p φ z) :
    Set.MapsTo (chart s φ) (disc (p-b) z) (cell p s (chart s φ z)) := by
  intro w g
  have a := hol_erg.mono (Set.subset_univ (disc (-b) z))
  have e : High (p-2*b) (erg w - erg z) :=
    (a.high_sub_disc (fun _ q => (d.fuel_in h q).price) (d.widen' g) mem_disc_self g).mono
      (by linarith)
  have v : High p (s.lat w - s.lat z) :=
    ((d.high_view h g).apply 2).mono (by linarith)
  exact ⟨d.radial.mpr e, (d.high_bearing h g).pair v⟩

theorem hol_chart (h : s.Patch p φ z) :
    Hol (chart s φ) (disc (p-b) z) :=
  ((hol_erg.mono (Set.subset_univ _)).pair ((d.hol_bearing h).pair (d.hol_lat h))).mono
    (fun _ g => d.widen' g)

theorem hol_pt (h : track p s y) :
    Hol (polarPt s.r) (cell p s y) := by
  intro v a m
  have e := arc_sqrt a.fst (fun _ ht => d.energy (d.track_cell h (m ht)).1)
  have u := hol_lonSp y.2.1 (KS2.equator_abs_lt_one (d.ceil h)) (KS2.exact_round_inner (d.ceil h))
  exact ((Arc.const _).mul e).smul (arc_spin (.const _)
    (u a.snd fun _ ht => (m ht).2.mono d.pulse.le))

end Dial

/-! A price estimate for moving a polar point radially and angularly at once. -/

theorem price_unit_sub [ArcTheory] [ElemTheory] (r : KS3) {a a' : Ang}
    (v : High 0 a.2) (h : Price p (a'-a)) :
    Price p (polarUnit r a'.1 a'.2 - polarUnit r a.1 a.2) := by
  rw [polarUnit, polarUnit, ← (kOrth_spin r).free.sub]
  exact (kOrth_spin r).free.price (price_sub_lonSp (KS2.equator_abs_lt_one v)
    (KS2.exact_round_inner v) h.sub_symm.fst h.sub_symm.snd).sub_symm

theorem price_pt_sub [ArcTheory] [ElemTheory] (r : KS3)
    (e : ExactPrice (-2*b) y.1) (hy : 0 < y.1) (hu : 0 < u.1) (v : High 0 y.2.2)
    (he : Price (p-2*b) (u.1-y.1)) (hw : Price p (u.2-y.2)) :
    Price (p-b) (polarPt r u - polarPt r y) := by
  rw [polarPt_eq, polarPt_eq]
  apply Price.sub_trans (b := (2*K.sqrt y.1) • polarUnit r u.2.1 u.2.2)
  · rw [← sub_smul, ← mul_sub]
    have g := two.price.mul (price_sub_sqrt hy.le hu.le e.low he)
    exact (g.smul (price_unit (dot_polarUnit ..))).mono (by linarith)
  · rw [← smul_sub]
    have g := two.price.mul e.price.sqrt
    exact (g.smul (price_unit_sub r v hw)).mono (by linarith)

theorem Dial.pt_into [ArcTheory] [ElemTheory] (d : Dial p b s) (h : track p s y) :
    Set.MapsTo (polarPt s.r) (cell p s y) (disc (p-b) (polarPt s.r y)) := by
  intro u m
  obtain ⟨q, hq, he⟩ := d.radial.mp m.1
  obtain ⟨r, hr, hw⟩ := m.2
  have g : p < min (q + 2*b) r := lt_min (by linarith) hr
  exact ⟨_, sub_lt_sub_right g _, price_pt_sub _ (d.energy h.1) (d.energy_pos h.1)
    (d.energy_pos (d.track_cell h m).1) (d.ceil h)
    (he.mono (sub_le_iff_le_add.mpr (min_le_left ..))) (hw.mono (min_le_right ..))⟩

/-! ## From polar modulation to patch modulation -/

theorem four : ExactPrice 0 (4:K) := by
  rw [show (4:K) = 2*2 by karith]
  exact zero_add (0:ℝ) ▸ two.mul two

theorem exact_gauge {E : K} (h : 0 < E) (e : ExactPrice (-2*b) E) :
    ExactPrice (-b) (gauge E) := by
  have g := ((four.mul ExactPrice.pi_const).mul e).sqrt (mul_pos area_pos h).le
  rw [show (0+0+ -2*b)/2 = -b by linarith] at g
  exact g

theorem arc_gauge [ElemTheory] {E : K → K} (a : Arc E)
    (e : ∀ t ∈ delta, ExactPrice p (E t)) :
    Arc (fun t => gauge (E t)) := by
  simp only [gauge_eq]
  exact (Arc.const _).mul (arc_sqrt a e)

theorem arc_transition [ArcTheory] [ElemTheory] (i : Fin 2) {z u : K → Sp}
    (az : Arc z) (au : Arc u)
    (e : ∀ t ∈ delta, ExactPrice (-2*b) (erg (z t))) :
    Arc (fun t => transition i (z t) (u t)) := by
  have h (t : K) (ht : t ∈ delta) : 0 < erg (z t) :=
    (erg_nonneg _).lt_of_ne (e t ht).low.ne_zero.symm
  have w (t : K) (ht : t ∈ delta) := exact_gauge (h t ht) (e t ht)
  exact ((arc_gauge (arc_erg az) e).inv (fun t ht => (w t ht).price)
    (w _ zero_mem_delta).low).smul
    ((((Arc.const _).mul (arc_erg az)).inv (fun t ht => (four.mul (e t ht)).price)
      (four.mul (e _ zero_mem_delta)).low |>.smul ((fiber_free i).arc az au)).pow _)

def tag (s : RayRow) (φ : K) (y : Polar) : K :=
  -(s.τ * y.1 + s.G φ * (y.2.1 - φ))

theorem film_tag [ElemTheory] (hs : RowGood p s) (h : PolarTube p s g)
    {φ : K} (w : Price p (y.2.1 - φ)) :
    Hol (fun v => KC.phase (tag s φ v) • g v) (cell p s y) := by
  refine adjust (h.hol y) ?_ ?_
  · exact ((((Hol.const _).mul Hol.id.fst).add
      ((Hol.const _).mul (Hol.id.snd.fst.sub (.const _)))).neg).sub
      (((Hol.const _).mul Hol.id.fst).sub ((Hol.const _).mul Hol.id.snd.fst))
  · intro v hv u hu
    have e : Price 0 ((s.G y.2.1 - s.G φ) * (v.2.1-u.2.1)) :=
      ((hs.oscG w).mul (hv.2.sub_trans hu.2.sub_symm).fst.price).mono (by linarith)
    convert e using 1
    rw [tag, tag]
    karith

section

variable [ArcTheory] [ElemTheory]

theorem Localized.expanded (hx : Localized p s x) (hs : RowGood p s) (i : Fin 2) :
    Expanded p s (fun z => x z i) := by
  refine ⟨(hx.lifts hs).apply _, ?_, ?_⟩
  · obtain ⟨_, d⟩ := exists_dial hs
    exact fun z h => d.support hx (fun e => h (by rw [e]; rfl))
  · intro b hb φ z hz
    let d : Dial p b s := ⟨hs, hb⟩
    have a := d.hol_chart hz
    have f := ((film_tag (y := chart s φ z) hs hx.film (d.meridian hz)).comp
      a (d.to_cell hz)).apply i
    have g : Hol (fun w => transition i w (polarPt s.r (chart s φ w))) (disc (p-b) z) :=
      fun _ l m => arc_transition i l
        (((d.hol_pt (d.chart_track hz)).comp a (d.to_cell hz)) l m)
        (fun _ ht => d.fuel_in hz (d.widen' (m ht)))
    refine (g.mul f).congr ?_
    intro w hw
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [(d.atlas (d.stable' hz hw)).formula hx.helic i]
    exact mul_left_comm _ _ _

theorem expanded (hx : Tube p s x) (hs : RowGood p s) (i : Fin 2) :
    Expanded p s (fun z => x z i) :=
  (tube_localized hx).expanded hs i

/-! ## Sharp ordinary bandwidth -/

theorem band {f : Sp → KC} (hf : Expanded p s f) (hs : RowGood p s) :
    Band p f := by
  obtain ⟨b, d⟩ := exists_dial hs
  refine ⟨hf.lifts, ?_, ?_⟩
  · intro z h
    obtain ⟨φ, hp⟩ := hf.support z h
    exact (d.point hp).price.mono (neg_le_neg d.le)
  · intro z
    by_cases h : ∀ w ∈ disc p z, f w = 0
    · exact (Hol.const 0).congr (fun _ g => (h _ g).symm)
    push Not at h
    obtain ⟨w, hw, ne⟩ := h
    obtain ⟨φ, hφ⟩ := hf.support w ne
    have sub : disc p z ⊆ disc (p-b) w := by
      intro u hu
      exact (High.sub_trans hu (High.sub_symm hw)).mono (by linarith only [d.pos])
    have wide : disc p z ⊆ disc (-b) w := fun _ g => d.widen' (sub g)
    refine demod (P := fun u => -s.carrier φ u) ((hf.hol d.exact hφ).mono sub)
      ((d.hol_carrier hφ).mono wide).neg ?_
    intro u hu v hv
    rw [neg_sub_neg]
    exact ((d.hol_carrier hφ).price_sub_disc (d.price_carrier hφ) (wide hv) (wide hu)
      (High.sub_trans hv (High.sub_symm hu)).price).mono (by linarith only [d.le])

end

theorem annular {f : Sp → KC} (hf : Expanded p s f) (hs : RowGood p s) :
    ∀ z, f z ≠ 0 → Low p z := by
  obtain ⟨_, d⟩ := exists_dial hs
  intro z h
  obtain ⟨_, hφ⟩ := hf.support z h
  exact (d.point hφ).low.mono (by linarith only [d.pulse, d.pos])

private theorem exists_part {a : Hel} (h : a ≠ 0) : ∃ i, a i ≠ 0 := by
  by_contra! e
  exact h (funext e)

section

variable [ArcTheory] [ElemTheory]

theorem expanded_rad (hs : RowGood p s) (h : helic x)
    (hx : ∀ i, Expanded p s (fun z => x z i)) :
    RadBand p x :=
  have e := fun i => band (hx i) hs
  { band := {
      lifts := LiftsOn.pi fun i => (hx i).lifts
      support _ w := let ⟨_, a⟩ := exists_part w; (e _).support _ a
      hol _ _ a b i := (e i).hol _ a b }
    helic := h
    annular _ w := let ⟨_, a⟩ := exists_part w; annular (hx _) hs _ a }

theorem Localized.rad (hx : Localized p s x) (hs : RowGood p s) : RadBand p x :=
  expanded_rad hs hx.helic (hx.expanded hs)

theorem Localized.tube (hx : Localized p s x) (hs : RowGood p s) : Tube p s x :=
  ⟨(hx.rad hs).ess, hx.film.support, hx.film.hol⟩

theorem rad (hx : Tube p s x) (hs : RowGood p s) : RadBand p x :=
  (tube_localized hx).rad hs

theorem unpolar_tube (hs : RowGood p s) (hg : PolarTube p s g) :
    Tube p s (unpolar s.r g) :=
  let ⟨_, d⟩ := exists_dial hs
  (d.localized_unpolar hg).tube hs

/-! ## Converse intrinsic test -/

theorem of_expanded (hs : RowGood p s) (h : helic x)
    (hx : ∀ i, Expanded p s (fun z => x z i)) :
    Tube p s x := by
  obtain ⟨b, d⟩ := exists_dial hs
  have ts (y : Polar) (hy : polar s.r x y ≠ 0) : track p s y := by
    obtain ⟨he, w⟩ := polar_ne.mp hy
    obtain ⟨i, a⟩ := exists_part w
    obtain ⟨φ, hφ⟩ := (hx i).support _ a
    exact d.to_support hφ (.pt _ he)
  refine ⟨(expanded_rad hs h hx).ess, fun _ _ _ => ts _, ?_⟩
  intro y
  by_cases hy : track p s y
  swap
  · refine (Hol.const 0).congr ?_
    intro u hu
    have e : polar s.r x u = 0 :=
      not_not.mp (fun g => hy (d.track_cell (ts u g) (cell_symm hu)))
    simp only [e, smul_zero]
  have x_pt : Hol (fun u =>
      KC.phase (-s.carrier y.2.1 (polarPt s.r u)) • x (polarPt s.r u)) (cell p s y) :=
    fun _ a m i => (((hx i).hol d.exact (d.pt hy)).comp (d.hol_pt hy) (d.pt_into hy)) a m
  have g : Hol (fun u => gauge u.1) (cell p s y) :=
    fun _ a m => arc_gauge a.fst fun _ ht => d.energy (d.track_cell hy (m ht)).1
  refine ((Hol.const (KC.phase (-(s.G y.2.1 * y.2.1)))).smul' (g.smul x_pt)).congr ?_
  intro u hu
  have t := d.track_cell hy hu
  dsimp only
  rw [smul_comm (gauge _), ← mul_smul, ← KC.phase_add, polar_eq,
    RayRow.carrier, d.chart_bearing t hu.2.fst.price,
    (ReadsPolar.pt s.r (d.energy_pos t.1)).energy]
  congr 2
  karith

end

/-! ## Polar and radiation correspondence -/

theorem polar_tube (hx : Tube p s x) : PolarTube p s (polar s.r x) :=
  (tube_localized hx).film

theorem polar_unpolar (hs : RowGood p s) (hg : PolarTube p s g) :
    polar s.r (unpolar s.r g) = g :=
  let ⟨_, d⟩ := exists_dial hs
  d.polar_unpolar hg

theorem price_polar (hs : RowGood p s) (hx : Tube p s x) {a : ℝ} (px : Price a x) :
    Price (a-p) (polar s.r x) := by
  obtain ⟨_, d⟩ := exists_dial hs
  intro y
  by_cases e : polar s.r x y = 0
  · rw [e]; exact .zero
  have he := (hx.support _ _ _ e).1
  have g := exact_gauge (d.energy_pos he) (d.energy he)
  exact (g.price.smul (px (polarPt s.r y))).mono (by linarith only [d.le])

theorem price_unpolar (hs : RowGood p s) (hg : PolarTube p s g) {a : ℝ} (pg : Price a g) :
    Price a (unpolar s.r g) := by
  obtain ⟨_, d⟩ := exists_dial hs
  intro z i
  by_cases hz : z = 0
  · rw [hz, unpolar_origin, Pi.zero_apply]
    exact .zero
  obtain ⟨y, θ, hp, _, eq⟩ := unpolar_at s.r g hz i
  rw [eq]
  by_cases e : g y = 0
  · rw [e, Pi.zero_apply, mul_zero, smul_zero]
    exact .zero
  have ge := exact_gauge hp (d.energy (hg.support _ _ _ e).1)
  exact (ge.inv.price.smul ((Price.phase _).mul (pg y i))).mono (by linarith only [d.pos])

theorem arc_polar_iff (r : KS3) {x : K → Rad} (hx : ∀ t ∈ delta, helic (x t)) :
    Arc (fun t => polar r (x t)) ↔ Arc x := by
  constructor
  · intro h z
    by_cases hz : z = 0
    · exact (Arc.const 0).congr fun t ht => (hz ▸ helic_origin (hx t ht)).symm
    obtain ⟨y, a⟩ := ReadsPolar.exists_of_ne r hz
    intro i
    exact ((Arc.const _).mul ((h y).apply i)).congr
      (fun t ht => (a.formula (hx t ht) i).symm)
  · intro h y
    exact (Arc.const (gauge y.1)).smul (h _)

theorem arc_fixed_iff [ElemTheory] [FourierTheory]
    (r : KS3) {x : K → Rad} (hx : ∀ t ∈ delta, RadNice (x t)) :
    Arc (fun t => radiation r (x t)) ↔ Arc x :=
  (arc_match (fun t ht => match_nice r (hx t ht))).symm.trans
    (arc_polar_iff r fun _ h => (hx _ h).ess.2)

theorem price_radiation [FourierTheory] (hs : RowGood p s) (hx : Tube p s x)
    {a : ℝ} (px : Price a x) :
    Price (a-10*p) (radiation s.r x) := by
  rw [radiation_eq]
  exact (price_project (polar_tube hx).lifts (short_polar hs (polar_tube hx))
    (price_polar hs hx px)).mono (by linarith only [hs.width_pos])

variable [ElemTheory] [ArcTheory]

theorem match_tube (hs : RowGood p s) (hx : Tube p s x) :
    Match (polar s.r x) (radiation s.r x) :=
  match_nice _ (rad hx hs).nice

variable [FourierTheory]

theorem radiation_tube (hs : RowGood p s) (hx : Tube p s x) :
    ScreenTube p s (radiation s.r x) :=
  ((match_tube hs hx).tube hs).mp (polar_tube hx)

theorem restore_tube (hs : RowGood p s) (hg : ScreenTube p s g) :
    PolarTube p s (restore g) :=
  ((match_restore (soft_screen hs hg)).tube hs).mpr hg

theorem unradiation_tube (hs : RowGood p s) (hg : ScreenTube p s g) :
    Tube p s (unradiation s.r g) := by
  rw [unradiation_eq]
  exact unpolar_tube hs (restore_tube hs hg)

theorem unradiation_radiation (hs : RowGood p s) (hx : Tube p s x) :
    unradiation s.r (radiation s.r x) = x := by
  rw [unradiation_eq, (match_tube hs hx).backward, unpolar_polar hx.ess.2]

theorem radiation_unradiation (hs : RowGood p s) (hg : ScreenTube p s g) :
    radiation s.r (unradiation s.r g) = g := by
  rw [radiation_eq, unradiation_eq, polar_unpolar hs (restore_tube hs hg)]
  exact (match_restore (soft_screen hs hg)).forward

theorem price_unradiation (hs : RowGood p s) (hg : ScreenTube p s g)
    {a : ℝ} (pg : Price a g) :
    Price (a-10*p) (unradiation s.r g) := by
  rw [unradiation_eq]
  exact (price_unpolar hs (restore_tube hs hg)
    (price_restore hg.lifts (short_screen hs hg) pg)).mono (by linarith only [hs.width_pos])

theorem lifts_radiation_iff {A R : Type} [Reps A R] {B : Set A} {p : A → ℝ}
    {s : A → RayRow}
    (hs : ∀ a ∈ B, RowGood (p a) (s a))
    (hp : ∃ b, ∀ a ∈ B, p a ≤ b)
    (lr : LiftsOn (fun a => (s a).r) B)
    {x : A → Rad} (hx : ∀ a ∈ B, Tube (p a) (s a) (x a)) :
    LiftPacket (fun a => radiation (s a).r (x a)) B ↔ LiftPacket x B := by
  rw [← liftPacket_polar hs lr (fun _ ha => tube_localized (hx _ ha))]
  constructor
  · intro h
    refine (liftsOn_restore h (fun _ ha =>
      short_screen (hs _ ha) (radiation_tube (hs _ ha) (hx _ ha)))).congr ?_
    exact fun _ ha => congrFun (match_tube (hs _ ha) (hx _ ha)).backward _
  · intro h
    obtain ⟨b, hb⟩ := hp
    simp only [radiation_eq]
    exact liftsOn_project (q := -2*b) h
      (fun a ha => (short_polar (hs _ ha) (polar_tube (hx _ ha))).mono (by linarith only [hb a ha]))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant
