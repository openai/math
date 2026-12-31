module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy.Toolkit

/-!
# Scalar fusion

## Hard sectors and transposed oscillator regularity

Here we treat `Safety` for hard labels and finish the elementary
environment laws. The hard space is given by an oscillator sector:
the Fourier–Hermite support, in the plane geometry, stays in a small
neighborhood of a prescribed level and angular frequency.

We also prove the key fact about the *polar* condition of pairing
narrowly with these sectors: oscillator regularity. In degree ≤1 (for
three- and four-costly-leaf tests), we expand in oscillator modes;
angular differentiation of the radial moment against each mode,
after rescaling, gives the oscillator applied to the input. This
exploits that the mode is itself near the characteristic set.

This encodes the mechanism behind the three-leaf-to-one-leaf angular
tests in ADS janchor.

## Fusion

We construct the graded spaces (`MilkTheory`). Up to degree two
take the closed span of the safety sector and the pair generators;
in degree three or four we already have the polar space. The proof:

* closure properties of this span, including multiplication by degree zero;
* oscillator regularity at hard labels, by solving to arbitrary prices
  modulo safety;
* pairing of opposite spans;
* multiplication via costly-leaf counting, using the pair generators for
  degree one times degree one, and testing against the complementary degree
  if the output degree exceeds two.

See ADS janchor, "Angular rates of balanced products".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom]

/-! ## Hard sectors -/

section
open Set Filter

variable {f g : Scalar} {l k : Label} {u : K → KC} {p q b w : ℝ}

/-! ## Linear properties -/

def coefficient (P : Plane) (n : Note) : Scalar →ₗ[KC] KC where
  toFun := P.coeff n
  map_add' f g := by
    simp only [Plane.coeff, Pi.add_apply, mul_add, smul_add, pave_add]
  map_smul' c f := by
    rw [Plane.coeff, Plane.coeff, RingHom.id_apply, ← pave_smul]
    congr 1
    ext X : 1
    rw [Pi.smul_apply, mul_smul_comm, smul_comm]

lemma sector_linear (P : Plane) (l : Label) (h j : K) (b w : ℝ) :
    Linear (P.Sector l h j b w) where
  zero := fun _ _ _ _ _ hn => (hn (map_zero (coefficient ..))).elim
  add := by
    intro f g hf hg h k hi hp hk hn
    by_cases h : P.coeff (l.1, 0, h, k) f ≠ 0
    · exact hf hi hp hk h
    refine hg hi hp hk fun hg => hn ((map_add (coefficient ..) f g).trans ?_)
    change P.coeff _ f + P.coeff _ g = 0
    rw [hg, not_ne_iff.mp h, add_zero]
  scale := by
    intro c f hf _ _ hi hp hk hn
    refine hf hi hp hk fun h => hn ?_
    exact (map_smul (coefficient ..) c f).trans (by change c • P.coeff _ f = 0; rw [h, smul_zero])

section
variable [Request] [Design] [Forecast] {s : Stage} {c : Cellar} {a : Plaque}

abbrev slot (s : Stage) (w : ℝ) (l : Label) (a : Plaque) : Class :=
  s.Sector l a.center (a.key s.toPlane l) (a.levelCost s.bandN w) w

lemma safety_soft :
    Safety s w 0 a = Trail s w (a.trailCost w) := by
  funext f
  exact ite_eq_left rfl

lemma safety_mix (hl : l ≠ 0) (ha : a.IsMix) :
    Safety s w l a = (· = 0) := by
  funext f
  rw [Safety, ite_eq_right hl, ite_eq_left ha]

lemma safety_slot (hl : l ≠ 0) (ha : ¬a.IsMix) :
    Safety s w l a = fun f => Profile l f ∧ slot s w l a f := by
  funext f
  rw [Safety, ite_eq_right hl, ite_eq_right ha]

omit [Request] [Design] [Forecast] in
lemma linear_eq_zero : Linear ((· = 0) : Class) where
  zero := rfl
  add := by rintro _ _ rfl rfl; exact add_zero _
  scale := by rintro _ _ rfl; exact smul_zero _

lemma safety_linear : Linear (Safety s w l a) := by
  by_cases hl : l = 0
  · rw [hl, safety_soft]
    exact Trail.linear
  by_cases ha : a.IsMix
  · rw [safety_mix hl ha]
    exact linear_eq_zero
  rw [safety_slot hl ha]
  have h : Linear (slot s w l a) := sector_linear ..
  exact {
    zero := ⟨Profile.zero, h.zero⟩
    add := fun hf hg => ⟨hf.1.add hg.1, h.add hf.2 hg.2⟩
    scale := fun c _ hf => ⟨hf.1.const_smul c, h.scale c hf.2⟩
  }

/-! ## From slots to wide fields -/

lemma jar_wide (hf : Wide s.bandR l f) (hl : Low 0 l.q) : Jar s l f := by
  refine ⟨hf.toProfile, _, (margins s).band_collar, fun X hn => ?_⟩
  have h := ((hf.within X hn).div hl).sqrt
  rw [mul_div_cancel_left₀ _ hl.ne_zero, K.sqrt_sq_eq_abs, price_abs_iff, sub_zero] at h
  exact h.mono (by linarith only [(margins s).band])

section
variable [PlaneTheory] [ModeTheory]

lemma slot_wide (e : Env s w c) (h : Addr s c l a) (hl : l ≠ 0)
    (hf : Profile l f) (hs : slot s w l a f) :
    Wide s.bandR l f := by
  apply ((ModeTheory.spectral e.plane).window_iff (e.fits h hl) hf).mpr
  intro _ _ hi hp hk hn
  obtain ⟨h₁, h₂⟩ := hs hi hp hk hn
  rw [sub_zero, sub_zero]
  exact ⟨plus_price (e.center h) (h₁.mono (neg_le_neg (e.cost_band a))),
    plus_price (e.key h hl) (h₂.mono (neg_le_neg e.le_band))⟩

omit [PlaneTheory] [ModeTheory] in
lemma Safety.hard (hf : Safety s w l a f) (hl : l ≠ 0) :
    Profile l f ∧ slot s w l a f := by
  by_cases ha : a.IsMix
  · rw [safety_mix hl ha] at hf
    exact hf ▸ ⟨Profile.zero, (sector_linear ..).zero⟩
  rwa [safety_slot hl ha] at hf

lemma Safety.wide (hf : Safety s w l a f) (e : Env s w c)
    (h : Addr s c l a) (hl : l ≠ 0) : Wide s.bandR l f :=
  slot_wide e h hl (hf.hard hl).1 (hf.hard hl).2

lemma Safety.jar (hf : Safety s w l a f) (e : Env s w c)
    (h : Addr s c l a) : Jar s l f := by
  by_cases hl : l = 0
  · subst l
    rw [safety_soft] at hf
    exact hf.toJar
  exact jar_wide (hf.wide e h hl) (h.low hl)

end

/-! ## Closing the elementary environment contract -/

omit [Zoom] [Request] [Design] [Forecast] in
theorem makeEnvTheory
    [PlaneTheory] [ModeTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] :
    EnvTheory where
  laws e := {
    tiny_soft := .inl rfl
    small_hard := Small.nonzero
    addr_hard := Addr.q
    addr_chamber := Addr.chamber
    addr_opp := Addr.opp
    addr_audible := e.audible
    addr_shift := e.addr_shift
    shift_pitch := Addr.shift_pitch
    trail_moment hf := hf.narrow e.road
    trail_chamber hf hb _ := e.trail_chamber hf hb
    trail_of_chamber := e.trail_of_chamber
    safe_zero _ := safety_linear.zero
    safe_jar h hf := hf.jar e h
    safe_wide h hl hf := hf.wide e h hl
    safe_add _ := safety_linear.add
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.Dairy.makeEnvTheory

/-! ## Stability under operations -/

abbrev region (s : Stage) (w : ℝ) (l : Label) (a : Plaque) : Class :=
  s.Region l a.center (a.key s.toPlane l) (a.levelCost s.bandN w) w

lemma Safety.region [ModeTheory] (hf : Safety s w l a f) (e : Env s w c)
    (h : Addr s c l a) (hl : l ≠ 0) : region s w l a f :=
  (ModeTheory.spectral e.plane).region (h.q hl)
    (hf.hard hl).1 (e.cost a) le_rfl (hf.hard hl).2

lemma trail_nonneg (e : Env s w c) (a : Plaque) : 0 ≤ a.trailCost w :=
  (a.trail_eq w).elim (·.ge) (fun h => e.pos.le.trans h.ge)

structure Stable (s : Stage) (w : ℝ) (l : Label) (P : Class) : Prop where
  radial {f : Scalar} : P f → P (rad f)
  angular {f : Scalar} {u : K → KC} : P f → UniformZ w u → CircuitPeriodic u → P (ang u f)
  deriv {f : Scalar} : P f → ∀ i, P (Cal.D i f)
  roll {f : Scalar} {o : K} : P f → l = 0 → Soft.Sign o → P (Soft.roll s o f)

lemma stable_empty (hl : l ≠ 0) : Stable s w l (· = 0) where
  radial := by rintro _ rfl; exact funext fun _ => smul_zero _
  angular := by rintro _ _ rfl _ _; exact funext fun _ => mul_zero _
  deriv := by rintro _ rfl _; exact funext fun _ => difZ_const _ _ _
  roll := fun _ h => (hl h).elim

lemma Env.safe_stable [PlaneTheory] [ModeTheory] [IntegrationTheory] [ElemTheory]
    [ArcTheory] [TransferTheory] [FilterTheory]
    (e : Env s w c) (h : Addr s c l a) : Stable s w l (Safety s w l a) := by
  by_cases hl : l = 0
  · rw [hl, safety_soft]
    exact {
      radial hf := hf.radial e.road
      angular hf := hf.angular
      deriv hf := hf.D e.road
      roll hf _ := hf.roll e.road (trail_nonneg e _)
    }
  by_cases ha : a.IsMix
  · rw [safety_mix hl ha]
    exact stable_empty hl
  have both {f} (hj : Jar s l f) (hs : slot s w l a f) : Safety s w l a f := by
    rw [safety_slot hl ha]
    exact ⟨hj.toProfile, hs⟩
  exact {
    radial hf := both (hf.jar e h).radial (hf.region e h hl).x_mul
    angular hf hu hp := both ((hf.jar e h).angular hu hp)
      ((hf.region e h hl).angle_mul _ hu hp)
    deriv hf i := both ((hf.jar e h).D i) ((hf.region e h hl).deriv i)
    roll _ h := (hl h).elim
  }

/-! ## Price closure of safety -/

section
variable [PlaneTheory] [ArcTheory] [IntegrationTheory]

lemma Env.area (e : Env s w c) : SmoothUnit w s.A :=
  .of_reg e.plane.A_reg e.plane.bounds.A e.plane.bounds.A_unit

lemma Env.rate (e : Env s w c) : SmoothUnit w s.clockRate := by
  have h := SmoothUnit.of_reg e.plane.ρ_reg e.plane.bounds.ρ e.plane.bounds.ρ_unit
  have h' : SmoothUnit w (fun _ => s.Φ) :=
    ⟨UniformZ.const _, fun _ => e.plane.bounds.Φ.exactPrice,
      fun _ => by rw [sub_self]; exact High.zero⟩
  unfold Plane.clockRate
  simpa only [one_div, sq] using (h'.mul (h.mul h)).inv

/-- Continuity of each coefficient on fields with belt support, with
an arbitrary loss (depending on the note). -/
lemma Env.coeff_cont [ModeTheory] [GenericTheory] (e : Env s w c)
    {n : Note} (hq : n.q ≠ 0) (hi : IntK n.level) (hp : 0 ≤ n.level)
    (l : Label) (p : ℝ) :
    ∃ q, ∀ f : Scalar, Jar s l f → Price q f → Price p (s.coeff n f) := by
  have h := ((ModeTheory.spectral e.plane).basis hq hi hp).profile.conjKC
  obtain ⟨r, hr⟩ := h.exists_price
  refine ⟨p + Soft.collar s - r, fun f hf hq => ?_⟩
  have weight := e.area.mul e.rate
  have hw : Reg (fun X : K4 => s.A (X 3) * s.clockRate (X 3)) :=
    ⟨_, weight.toUniformZ.comp (w := w) (UniformZ.id.apply 3) fun _ _ h => High.apply h 3⟩
  unfold Plane.coeff
  nth_rw 1 [← add_neg_cancel_right p (Soft.collar s)]
  refine price_pave (hw.smul (h.reg.mul hf.reg)).lifts ?_ ?_
  · apply price_pi_iff.mpr
    intro X
    apply ((weight.price (X 3)).smul ((hr.apply X).mul (hq.apply X))).mono
    rw [zero_add, add_sub_cancel]
  · intro X hn
    refine hf.sealed.belt X fun hz => hn ?_
    rw [hz, mul_zero, smul_zero]

lemma Env.safe_closed [ModeTheory] [GenericTheory] (e : Env s w c) (h : Addr s c l a) :
    Closed s l (Safety s w l a) := by
  by_cases hl : l = 0
  · rw [hl, safety_soft]; exact Trail.closed
  intro f hf hap
  by_cases ha : a.IsMix
  · rw [safety_mix hl ha] at hap ⊢
    exact funext fun X => hap.vanishes (by rintro _ rfl; rfl)
  rw [safety_slot hl ha]
  refine ⟨hf.toProfile, ?_⟩
  intro j k hi hp hk hn
  by_contra out
  apply hn
  apply zero_of_price
  intro p
  obtain ⟨q, hq⟩ := e.coeff_cont (n := (l.1, 0, j, k)) (h.q hl) hi hp l p
  obtain ⟨g, hg, hfg⟩ := hap q
  have hz : s.coeff (l.1, 0, j, k) g = 0 :=
    not_ne_iff.mp fun hn => out ((hg.hard hl).2 hi hp hk hn)
  rw [← sub_zero (s.coeff (l.1, 0, j, k) f), ← hz]
  exact map_sub (coefficient ..) f g ▸ hq _ (hf.sub (hg.jar e h)) hfg

end

/-! ## Wide class: closure and uniform width -/

lemma wide_linear : Linear (Wide s.bandR l : Class) where
  zero := ⟨Profile.zero, fun _ h => (h rfl).elim, fun _ _ => Hol.const _⟩
  add := by
    intro f g hf hg
    refine ⟨hf.toProfile.add hg.toProfile, ?_, fun x t => (hf.hol x t).add (hg.hol x t)⟩
    intro X hn
    by_cases h : f X = 0
    · exact hg.within X fun h' => hn (by rw [Pi.add_apply, h, h', add_zero])
    exact hf.within X h
  scale := by
    intro c f hf
    exact ⟨hf.toProfile.const_smul c,
      fun X hn => hf.within X fun h => hn (by rw [Pi.smul_apply, h, smul_zero]),
      fun x t => (Hol.const c).mul (hf.hol x t)⟩

lemma wide_closed : Closed s l (Wide s.bandR l) := by
  intro f hf hap
  refine ⟨hf.toProfile, ?_, fun x t => hap.hol _ (fun _ hg => hg.hol x t)⟩
  intro X hn
  by_contra h
  exact hn (hap.vanishes fun _ hg => not_ne_iff.mp fun hn => h (hg.within X hn))

lemma wide_uniform [ElemTheory] (hf : Wide s.bandR l f) (h : s.Audible l) :
    UniformZ s.bandR f := by
  have hq := h.top.mono (neg_le_neg (margins s).n_band)
  have hb : Price (-s.bandR) l.b := by
    rw [← div_mul_cancel₀ l.b h.low.ne_zero]
    exact (h.pitch.mul h.top).mono
      (by linarith only [(margins s).offset, (margins s).pitch])
  refine ⟨hf.reg.lifts, fun X => ?_⟩
  have hp : Hol (fun Y => ph l (Y 0) (Y 1) 0) (disc s.bandR X) := by
    simp only [ph, mul_zero, add_zero]
    refine (UniformZ.phase.hol (l.b * X 0 + l.q * X 1)).comp
      (((Hol.const _).mul (Hol.id.apply 0)).add ((Hol.const _).mul (Hol.id.apply 1))) ?_
    intro Y hY
    change High 0 (l.b * Y 0 + l.q * Y 1 - _)
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
    exact ((hb.mul_high (High.apply hY 0)).add (hq.mul_high (High.apply hY 1))).mono
      (neg_add_cancel _).ge
  refine (hp.mul ((hf.hol (X 2) (X 3)).comp
    ((Hol.id.apply 2).pair (Hol.id.apply 3)) ?_)).congr (fun Y _ => (hf.flo.from_section Y).symm)
  intro Y hY
  refine ⟨(hq.mul_high ((High.apply hY 2).pow (by decide : 0 < 2))).mono ?_, High.apply hY 3⟩
  rw [Nat.cast_ofNat, two_mul, neg_add_cancel_left]

end

/-! ## Oscillator transpose -/

section
variable (P : Plane) (l : Label) (σ : K)

def potential (X : K4) : K :=
  let x := X 2
  let t := X 3
  ((l.b - P.B t * x * l.q) / P.A t) ^ 2 -
    P.C t * x ^ 2 * l.q ^ 2 - 2 * σ * l.q * P.B t / P.A t

lemma potential_neg (X : K4) :
    potential P (-l) (-σ) X = potential P l σ X := by
  dsimp only [potential]
  rw [show (-l).b = -l.b from rfl, show (-l).q = -l.q from rfl,
    mul_neg, neg_sub_neg, div_pow, sub_sq_comm, ← div_pow,
    neg_sq, mul_neg 2 σ, neg_mul_neg]

def slope (t : K) : K :=
  difZ P.A t 1 / P.A t

lemma osc_eq (f : Scalar) (X : K4) :
    P.osc l σ f X =
      (P.clockRate (X 3))⁻¹ •
        (potential P l σ X • f X - Cal.D 2 (Cal.D 2 f) X -
          l.q • (KC.I * (2 * Cal.D 3 f X + slope P (X 3) • f X))) := rfl

variable [ArcTheory] [TransferTheory] [FilterTheory]

lemma osc_flux (hf : Reg f) (hg : Reg g) :
    P.osc l σ f * g - f * P.osc (-l) (-σ) g =
      ang (fun t => ((P.clockRate t)⁻¹ : K))
        (Cal.D 2 (f * Cal.D 2 g) - Cal.D 2 (Cal.D 2 f * g) -
          (2 * (l.q : KC) * KC.I) •
            (Cal.D 3 (f * g) + ang (fun t => slope P t) (f * g))) := by
  rw [D_mul hf (hg.D 2), D_mul (hf.D 2) hg, D_mul hf hg]
  funext X
  simp only [ang, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
    osc_eq, potential_neg, show (-l).q = -l.q from rfl, neg_smul, KC.smul_def]
  ring

variable [IntegrationTheory]

lemma osc_transpose (hf : Profile l f) (hg : Profile (-l) g) (t : K) :
    moment (P.osc l σ f * g) t - moment (f * P.osc (-l) (-σ) g) t =
      ((P.clockRate t)⁻¹ : K) •
        (-(2 * (l.q : KC) * KC.I) *
          (moment (Cal.D 3 (f * g)) t + (slope P t : KC) * moment (f * g) t)) := by
  have hr {k u} (hu : Profile k u) := moment_radial hu.reg hu.short
  rw [← Pi.sub_apply, ← moment_sub, osc_flux P l σ hf.reg hg.reg, moment_ang]
  rw [moment_sub, moment_sub, hr (hf.mul (hg.D 2)), hr ((hf.D 2).mul hg),
    moment_smul, moment_add]
  rw [sub_zero, zero_sub, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, moment_ang,
    KC.smul_def, smul_eq_mul, neg_mul]

end

lemma uniform_of_deriv [IntegrationTheory] {v : K → KC}
    (hu : Lifts u) (hv : UniformZ w v) (h : ∀ t, HasDifZ u t 1 (v t)) :
    UniformZ w u := by
  refine ⟨hu, fun t => ?_⟩
  have hloc := hol_local_int (F := fun z => v z.1) (x := t) (t := t) (w := w)
    (LiftsOn.id.fst.post hv.lifts) ((hv.hol t).comp Hol.id.fst (fun _ hz => hz.1))
    (b := w)
  have hp : Hol (fun y => ∫ᶻ r in t..y, v r) (disc w t) :=
    hloc.comp (f := fun x => (x, x)) (Hol.id.pair Hol.id) fun _ hz => ⟨hz, hz⟩
  refine (hp.add (Hol.const (u t))).congr fun x _ => ?_
  exact eq_sub_iff_add_eq.mp (IntegrationTheory.integralZ_eq_sub (a := t) (b := x)
    (hu.restrict _) (hv.lifts.restrict _) (fun x _ => h x))

lemma rotate_flux {Q A B R L M D S Z : KC}
    (hq : Q ≠ 0) (ha : A ≠ 0) (hr : R ≠ 0)
    (h : S - (2 * -Q * L) * M =
      R⁻¹ * (-(2 * Q * KC.I) * (D + B / A * M))) :
    Z * KC.I * (-L * R) * (A * M) + Z * (B * M + A * D) =
      Z * ((-(2 * Q * KC.I))⁻¹ * (R * A * S)) := by
  have c : -(2 * Q * KC.I) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hq) KC.I_ne_zero)
  rw [mul_assoc Z, mul_assoc Z, ← mul_add]
  congr 1
  rw [eq_inv_mul_iff_mul_eq₀ c, mul_assoc R, sub_eq_iff_eq_add.mp h,
    mul_add A, mul_add R, mul_left_comm R A, ← mul_assoc R, mul_inv_cancel₀ hr, one_mul]
  -- first term A * (c *...), rewrite.
  rw [mul_left_comm A (-(2 * Q * KC.I)), mul_add A D, ← mul_assoc A (B / A), mul_div_cancel₀ B ha]
  linear_combination (2 * Q * L * R * A * M) * KC.I_sq

section
variable [Request] [Design] [Forecast] {s : Stage} {c : Cellar} {a : Plaque}

def phase (s : Stage) (L : K) (t : K) : KC :=
  KC.phase (-L * s.θ t)

variable [PlaneTheory] [ElemTheory]

lemma Env.phase_uniform (e : Env s w c) {L : K} (hL : Price (-w) L) :
    UniformZ w (phase s L) := by
  have h := e.plane.calculus.θ_uniform
  refine UniformZ.phase.comp ((UniformZ.const (-L)).mul' h) fun x y hy => ?_
  change High 0 (-L * s.θ y - -L * s.θ x)
  rw [← mul_sub]
  apply High.mono (hL.neg.mul_high (p := -w) (q := w) ?_) (neg_add_cancel _).ge
  by_cases h : y = x
  · rw [h, sub_self]; exact High.zero
  have hs := (e.plane.bounds.θ_secant y x h).price.mul_high hy
  rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr h), zero_add] at hs

variable [ArcTheory]

lemma Env.has_phase (e : Env s w c) (L t : K) :
    HasDifZ (phase s L) t 1
      (phase s L t * KC.I * (-(L : KC) * (s.clockRate t : KC))) := by
  have h := (ArcTheory.hasDifZ (e.plane.calculus.θ_uniform.holAt t) 1).const_smul (-L)
  rw [e.plane.calculus.θ_dif, div_div, mul_comm _ s.Φ, ← Plane.clockRate] at h
  simpa only [phase, smul_eq_mul, KC.ofK_mul, KC.ofK_neg] using! h.phase

variable [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory]

/-- It suffices that the angular test pass with the oscillator applied to
`f`, against the same mode. -/
lemma Env.test_mode (e : Env s w c) (hl : l.q ≠ 0)
    (hf : Profile l f) (hg : Profile (-l) g)
    {L σ : K} (hL : Price (-w) L)
    (eig : s.osc (-l) (-σ) g = (2 * (-l).q * L) • g)
    (htest : Narrow w (s.osc l σ f * g)) :
    Narrow w (f * g) := by
  let rot (t : K) := phase s L t * (s.A t • moment (f * g) t)
  let source (t : K) := phase s L t *
    ((-(2 * (l.q : KC) * KC.I))⁻¹ *
      ((s.clockRate t : KC) * (s.A t : KC) * moment (s.osc l σ f * g) t))
  have prod := hf.mul hg
  have hd (t : K) : HasDifZ rot t 1 (source t) := by
    refine ((e.has_phase L t).mul ((ArcTheory.hasDifZ (e.plane.A_reg.holAt t) 1).smul
      (hasDifZ_moment prod.reg prod.short t))).congr_value ?_
    simp only [KC.smul_def]
    apply rotate_flux ((KC.ofK_eq_zero _).not.mpr hl)
      ((KC.ofK_eq_zero _).not.mpr (e.area.ne t))
      ((KC.ofK_eq_zero _).not.mpr (e.rate.ne t))
    have h := osc_transpose s.toPlane l σ hf hg t
    have eig' : s.osc (-l) (-σ) g = (2 * -(l.q : KC) * L) • g := by
      rw [eig]
      funext X
      rw [Pi.smul_apply, Pi.smul_apply, KC.smul_def, smul_eq_mul,
        show (-l).q = -l.q from rfl, KC.ofK_mul, KC.ofK_mul, KC.ofK_ofNat, KC.ofK_neg]
    rwa [eig', mul_smul_comm, moment_smul, Pi.smul_apply, smul_eq_mul,
      slope, KC.ofK_div, KC.smul_def, KC.ofK_inv] at h
  have area := e.area.toUniformZ
  have rot_uniform : UniformZ w rot := by
    refine uniform_of_deriv ?_ ?_ hd
    · exact (e.phase_uniform hL).lifts.mul (area.lifts.smul
        (reg_moment prod.reg prod.short).lifts)
    · exact (e.phase_uniform hL).mul'
        ((UniformZ.const _).mul' ((e.rate.toUniformZ.ofK.mul' area.ofK).mul' htest))
  have him : (fun t => (s.A t)⁻¹ • (phase s (-L) t * rot t)) = moment (f * g) := by
    funext t
    unfold rot
    rw [← mul_assoc, phase, phase, ← KC.phase_add, neg_mul (-L), neg_add_cancel,
      KC.phase_zero, one_mul, inv_smul_smul₀ (e.area.ne t)]
  rw [Narrow, ← him]
  exact e.area.inv.toUniformZ.smul ((e.phase_uniform hL.neg).mul' rot_uniform)

end

/-! ## Expansion -/

abbrev Index := K × K

abbrev grid : MeasureZ Index := gridZ

/-- Test an expansion term by term; joint lifts ensure we can
exchange the radial integral and spectral sum. -/
lemma narrow_expansion [IntegrationTheory] [GenericTheory]
    (hf : Profile l f) (hg : Profile k g)
    (F : Index → Scalar)
    (hl : LiftsOn (Function.uncurry F) (grid.set ×ˢ Set.univ))
    (hs : ∃ Z, CompactZ Z ∧ Z ⊆ grid.set ∧
      ∀ z ∈ grid.set, ∀ X, F z X ≠ 0 → z ∈ Z)
    (hex : ∀ X, (∫ᶻ z, F z X ∂grid) = g X)
    (ht : ∀ z ∈ grid.set, Narrow w (f * F z)) :
    Narrow w (f * g) := by
  let H t z x := (f * F z) (section4 x t)
  have hlift (t) : LiftsOn (Function.uncurry (H t)) (grid.set ×ˢ volumeZ.set) := by
    have hx : LiftsOn (fun p => section4 p.2 t) (grid.set ×ˢ volumeZ.set) :=
      liftsOn_section LiftsOn.id.snd (.const _)
    exact (hx.post hf.reg.lifts).mul
      (hl.comp (LiftsOn.id.fst.pair hx) (fun _ hp => ⟨hp.1, mem_univ _⟩))
  have hsupp (t) : SupportZ (Function.uncurry (H t)) (grid.set ×ˢ volumeZ.set) := by
    obtain ⟨Z, hZ, hZG, hF⟩ := hs
    obtain ⟨B, hB, hfB⟩ := hf.short.compact
    rw [volumeZ_set]
    refine ⟨_, hZ.prod hB, prod_mono hZG (subset_univ _), ?_⟩
    rintro ⟨z, x⟩ hp hn
    change f _ * F z _ ≠ 0 at hn
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hn
    exact ⟨hF z hp.1 _ h2, hfB _ h1⟩
  have hp := hf.mul hg
  refine ⟨(reg_moment hp.reg hp.short).lifts, fun t => ?_⟩
  have hol : Hol (fun t => ∫ᶻ z, moment (f * F z) t ∂grid) (disc w t) :=
    hol_integralZ (fun z hz => UniformZ.hol (ht z hz) t)
      (fun t _ => GenericAPI.FubiniTheory.integrableZ_integralZ (hlift t) (hsupp t))
  refine hol.congr (fun t _ => (GenericAPI.FubiniTheory.integralZ_swap
    (hlift t) (hsupp t)).trans ?_)
  simp only [H, moment, Pi.mul_apply, int_mul, hex]

lemma sector_mono {P : Plane} {h₁ h₂ k₁ k₂ : K} {r : ℝ}
    (hb : b ≤ r) (hh : Price (-r) (h₁ - h₂)) (hk : Price (-w) (k₁ - k₂))
    (hf : P.Sector l h₁ k₁ b w f) :
    P.Sector l h₂ k₂ r w f := by
  intro _ _ hi hp hj hn
  obtain ⟨h, k⟩ := hf hi hp hj hn
  exact ⟨(h.mono (neg_le_neg hb)).sub_trans hh, k.sub_trans hk⟩

lemma sector_syn {P : Plane} {h k : K} {l' : Label}
    (hl : l.Syn l') (hf : P.Sector l h k b w f) :
    P.Sector l' h k b w f := by
  intro _ _ hi hp hj hn
  rw [← hl.1] at hn
  have hj' : IntK (l'.ell - l.ell) := hl.symm.2
  exact hf hi hp (by simpa only [sub_add_sub_cancel] using hj.add hj') hn

lemma basis_zero (P : Plane) {n : Note} (hn : n.level < 0) :
    P.basis n = 0 := by
  funext X
  simp only [Plane.basis, Hermite.scaled, Hermite.H, ite_eq_left hn, mul_zero, zero_div,
    zero_smul, Pi.zero_apply]

lemma grid_int {z} (hz : z ∈ grid.set) : IntK z.1 ∧ IntK z.2 := by
  rwa [mem_gridZ_set, cartInt_prod, cartInt_k, cartInt_k] at hz

def note (l : Label) (σ : K) (z : Index) :=
  l.note (σ, z.1, l.ell + z.2)

lemma note_key (l : Label) {z} (hz : z ∈ grid.set) :
    IntK (l.ell + z.2 - l.ell) :=
  by rw [add_sub_cancel_left]; exact (grid_int hz).2

/-- Reduce to individual modes with nonzero coefficients. -/
lemma narrow_basis [IntegrationTheory] [GenericTheory]
    {P : Plane} (hP : P.SpectralLaws w)
    (hf : Profile l f) (hg : Profile k g) (hk : k.q ≠ 0) (σ : K)
    (ht : ∀ h j, IntK h → 0 ≤ h → IntK (j - k.ell) →
      P.coeff (k.note (σ, h, j)) g ≠ 0 → Narrow w (f * P.basis (k.note (σ, h, j)))) :
    Narrow w (f * g) := by
  let N := note k σ
  let C z := P.coeff (N z) g
  have h := hP.analysis hk hg σ
  have hlC : LiftsOn C grid.set :=
    h.lifts_coeff.comp (f := fun z : Index => (z.1, k.ell + z.2))
      (LiftsOn.id.fst.pair ((LiftsOn.const k.ell).add LiftsOn.id.snd))
      fun _ hz => (grid_int hz).1
  have hiC : IntegrableZ C grid := by
    apply hlC.integrable_gridZ
    obtain ⟨p, hp⟩ := h.supports
    obtain ⟨q, hq⟩ := PriceFinite.exists_price k.ell
    refine ⟨min p q, fun z hz hn => ?_⟩
    have hz := mem_gridZ_set.mpr hz
    obtain ⟨h₁, h₂⟩ := (hp _ _ (grid_int hz).1 (note_key k hz)).1 hn
    refine price_prod_iff.mpr ⟨h₁.mono (min_le_left ..), ?_⟩
    simpa only [add_sub_cancel_left] using
      (h₂.mono (min_le_left ..)).sub (hq.mono (min_le_right ..))
  refine narrow_expansion hf hg (fun z => C z • P.basis (N z)) ?_ ?_ h.expand ?_
  · have hlN : Lifts N := (LiftsOn.const _).pair ((LiftsOn.const _).pair
      (LiftsOn.id.fst.pair ((LiftsOn.const k.ell).add LiftsOn.id.snd)))
    exact (hlC.comp (f := fun p : Index × K4 => p.1) LiftsOn.id.fst (fun _ h => h.1)).mul
      (hP.lifts_basis.comp (f := fun p : Index × K4 => (N p.1, p.2))
        ((LiftsOn.id.fst.post hlN).pair LiftsOn.id.snd)
        fun _ h => ⟨hk, (grid_int h.1).1⟩)
  · obtain ⟨Z, hZ, hsub, hmem⟩ := hiC.support
    exact ⟨Z, hZ, hsub, fun _ hz _ hn => hmem _ hz fun e => hn (by rw [e, zero_smul]; rfl)⟩
  · intro z hz
    by_cases he : C z = 0
    · rw [he, zero_smul, mul_zero]
      exact Narrow.zero
    rw [mul_smul_comm]
    apply Narrow.scale
    rcases lt_or_ge z.1 0 with hn | hp
    · rw [basis_zero (n := N z) P hn, mul_zero]
      exact Narrow.zero
    exact ht z.1 (k.ell + z.2) (grid_int hz).1 hp (note_key k hz) he

lemma Plaque.level_zero {a : Plaque} (ha : a.grade < 2) (N w : ℝ) :
    a.levelCost N w = 0 := by
  cases a <;> first | rfl | exact (lt_irrefl 2 ha).elim

lemma Plaque.not_mix {a : Plaque} (ha : a.grade < 2) :
    ¬a.IsMix := by
  intro h
  cases a <;> first | exact h | exact lt_irrefl 2 ha

variable [Request] [Design] [Forecast] {s : Stage} {c : Cellar} {a : Plaque}
section
variable [PlaneTheory] [ModeTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [TransferTheory] [FilterTheory] [ElemTheory]

/-- Oscillator transpose for the low-grade safety tests. -/
lemma Env.test_osc (e : Env s w c) (h : Addr s c (-l) a) (hl : l ≠ 0)
    (ha : a.grade < 2) {σ : K} (hσ : Price 0 σ)
    (hf : Profile l f)
    (ht : ∀ g, Safety s w (-l) a g → Narrow w (s.osc l σ f * g))
    (hg : Safety s w (-l) a g) : Narrow w (f * g) := by
  have hm := neg_ne_zero.mpr hl
  have hq := h.q hm
  have sp := ModeTheory.spectral e.plane
  apply narrow_basis sp hf (hg.hard hm).1 hq (-σ)
  intro m k hi hp hk hn
  obtain ⟨hc, hk'⟩ := (hg.region e h hm).spin hσ.neg hi hk hn
  have hz := a.level_zero ha s.bandN w
  rw [hz, neg_zero] at hc
  let n := (-l).note (-σ, m, k)
  have hs : n.lab.Syn (-l) := ⟨rfl, hk⟩
  have basis := sp.basis (n := n) hq hi hp
  have prof := basis.profile.syn hs
  have hΛ : Price (-w) (s.Λ n) := e.Λ_test hσ.neg hc hk'
  have hpq : l.q ≠ 0 := neg_ne_zero.mp hq
  refine e.test_mode hpq hf prof hΛ (σ := σ) basis.osc (ht _ ?_)
  rw [safety_slot hm (Plaque.not_mix ha)]
  refine ⟨prof, ?_⟩
  rw [slot, hz]
  exact sector_mono le_rfl (by rw [neg_zero]; exact hc) hk'
    (sector_syn hs (sp.basis_sector hq hi hp hσ.neg))

end

/-! ## The polar space -/

/-- Condition for high-degree fields: narrow radial moment when tested
against the opposite low-degree sector. For soft fields we include
control near the center. -/
structure Polar (s : Stage) (w : ℝ) (l : Label) (a : Plaque) (f : Scalar) :
    Prop extends Jar s l f where
  mid : l = 0 → Mid w f
  test {g : Scalar} : Safety s w (-l) a.opp g → Narrow w (f * g)

lemma Polar.linear : Linear (Polar s w l a) where
  zero := ⟨Jar.zero, fun _ => Mid.zero, fun _ => by rw [zero_mul]; exact Narrow.zero⟩
  add hf hg := by
    refine ⟨hf.toJar.add hg.toJar,
      fun h => Mid.linear.add (hf.mid h) (hg.mid h), fun hh => ?_⟩
    rw [add_mul]; exact (hf.test hh).add (hg.test hh)
  scale x _ hf := by
    refine ⟨hf.toJar.scale x, fun h => Mid.linear.scale _ (hf.mid h), fun hh => ?_⟩
    rw [smul_mul_assoc]; exact (hf.test hh).scale _

lemma safety_base_opp :
    Safety s w (-0) Plaque.base.opp = Trail s w 0 := by
  rw [neg_zero, safety_soft]
  rfl

lemma polar_soft :
    Polar s w 0 .base f ↔ Jar s 0 f ∧ Mid w f ∧ Tests s w f := by
  constructor
  · exact fun h => ⟨h.toJar, h.mid rfl, fun _ hf => h.test (safety_base_opp ▸ hf)⟩
  · rintro ⟨h, h', ht⟩
    exact ⟨h, fun _ => h', fun hf => ht (safety_base_opp ▸ hf)⟩

variable [IntegrationTheory] [GenericTheory]

/-- Passing a test to the price closure. -/
lemma Approx.test {P : Class} (h : Approx P f) (hf : Jar s l f)
    (hp : ∀ x, P x → Jar s l x)
    (hg : Jar s k g) (ht : ∀ x, P x → Narrow w (x * g)) :
    Narrow w (f * g) := by
  let Q x := Jar s (k + l) x ∧ Narrow w x
  have hap : Approx Q (g * f) := h.mul g hg.toProfile.exists_price
    fun x hx => .of_mem ⟨hg.mul (hp x hx), mul_comm x g ▸ ht x hx⟩
  rw [mul_comm]
  exact hap.narrow (hg.mul hf) (fun _ => And.left) (fun _ => And.right)

variable [PlaneTheory] [ModeTheory]

lemma Env.polar_closed (e : Env s w c) (h : Addr s c l a) :
    Closed s l (Polar s w l a) := by
  intro f hf hap
  exact ⟨hf, fun hl => hap.mid (fun _ hx => hx.mid hl),
    fun hg => hap.test hf (fun _ hx => hx.toJar) (hg.jar e h.opp) (fun _ hx => hx.test hg)⟩

variable [ArcTheory] [SafetyTheory]

omit [ModeTheory] in
lemma Env.safe_moment (e : Env s w c) (h : Addr s c l a)
    (hf : Safety s w l a f) (hg : Safety s w (-l) a.opp g) :
    Narrow w (f * g) := by
  by_cases hl : l = 0
  · subst l
    rw [safety_soft] at hf
    rw [neg_zero, safety_soft] at hg
    exact ((hf.mono (a.trail_le e.pos.le)).mul
      (hg.mono (a.opp.trail_le e.pos.le))).narrow e.road
  exact (SafetyTheory.laws e).moment h hl hf hg

lemma Env.polar_safe (e : Env s w c) (h : Addr s c l a)
    (hf : Safety s w l a f) :
    Polar s w l a f := by
  refine ⟨hf.jar e h, ?_, fun hg => e.safe_moment h hf hg⟩
  rintro rfl
  rw [safety_soft] at hf
  exact hf.mid e.road

variable [TransferTheory] [FilterTheory] [ElemTheory]

lemma Env.polar_layer (e : Env s w c) (h : Addr s c l a) (ha : a.grade < 2) :
    Layer s w l a (Polar s w l a) where
  toLinear := Polar.linear
  jar hf := hf.toJar
  closed := e.polar_closed h
  radial {f} hf := by
    refine ⟨hf.toJar.radial, fun hl => (hf.mid hl).radial, ?_⟩
    intro g hg
    have he : rad f * g = f * rad g := by
      funext X
      rw [Pi.mul_apply, Pi.mul_apply, rad, rad, smul_mul_assoc, mul_smul_comm]
    exact he ▸ hf.test ((e.safe_stable h.opp).radial hg)
  angular {u} hu hp {f} hf := by
    refine ⟨hf.toJar.angular hu hp, fun hl => (hf.mid hl).angular hu, ?_⟩
    intro g hg
    have he : ang u f * g = f * ang u g := by
      funext X
      rw [Pi.mul_apply, Pi.mul_apply, ang, ang, mul_assoc, mul_left_comm]
    exact he ▸ hf.test ((e.safe_stable h.opp).angular hg hu hp)
  deriv i {f} hf := by
    refine ⟨hf.toJar.D i, ?_, ?_⟩
    · rintro rfl
      exact (hf.mid rfl).D hf.flo.still i
    · intro g hg
      have hj := hg.jar e h.opp
      have hp := (hf.toJar.mul hj).toProfile
      rw [add_neg_cancel] at hp
      rw [eq_sub_iff_add_eq.mpr (D_mul hf.reg hj.reg i).symm]
      exact ((hf.test hg).D hp i).sub (hf.test ((e.safe_stable h.opp).deriv hg i))
  roll hl _ _ ho hf := by
    subst l
    obtain rfl := h.soft.resolve_right (by rintro rfl; exact lt_irrefl 2 ha)
    rw [polar_soft] at hf ⊢
    exact ⟨hf.1.roll e.road ho, hf.2.2.mid_roll e.road hf.1 hf.2.1 ho,
      hf.2.2.roll e.road hf.1 ho⟩
  mid hl _ hf := hf.mid hl
  safe hf := e.polar_safe h hf
  osc hl _ _ hσ f hf hp := by
    have hj := jar_wide hf (h.low hl)
    exact ⟨hj, fun hz => (hl hz).elim, fun hg => e.test_osc h.opp hl
      (by rwa [a.grade_opp]) (sign_unit hσ) hf.toProfile (fun _ hg => hp.test hg) hg⟩

omit [PlaneTheory] [ModeTheory] [IntegrationTheory] [GenericTheory]
    [ArcTheory] [TransferTheory] [FilterTheory] in
lemma Env.polar_shift (e : Env s w c) (h : Addr s c l a) (sh : Shift s l k)
    (hf : Polar s w l a f) :
    Polar s w k a (retime l k f) := by
  refine ⟨hf.toJar.retime sh.charge, fun hz => (sh.symm.nonzero hz).elim, ?_⟩
  intro g hg
  rw [retime_pair]
  exact hf.test ((SafetyTheory.laws e).shift (e.addr_shift h sh).opp h.opp sh.neg.symm hg)
end

/-! ## Fusion -/

variable [Request] [Design] [Forecast]

abbrev Pool := Label → Plaque → Class

/-- Closure under linear operations and price limits relative to jars.
In `limit`, `P` gives the approximants (so we can take inductive closure). -/
inductive Hull (s : Stage) (w : ℝ) (E : Pool) (l : Label) (a : Plaque) :
    Scalar → Prop where
  | safe {f} : Safety s w l a f → Hull s w E l a f
  | sheet {f} : a.HasExtra → E l a f → Hull s w E l a f
  | add {f g} : Hull s w E l a f → Hull s w E l a g → Hull s w E l a (f + g)
  | scale (x : KC) {f} : Hull s w E l a f → Hull s w E l a (x • f)
  | limit {f} {P : Class} : Jar s l f → Approx P f →
      (∀ x, P x → Hull s w E l a x) → Hull s w E l a f

variable {s : Stage} {w : ℝ} {c : Cellar} {E : Pool}
variable {l k : Label} {a : Plaque} {f g : Scalar} {u : K → KC}

lemma Hull.zero : Hull s w E l a 0 := .safe safety_linear.zero

lemma Hull.linear : Linear (Hull s w E l a) :=
  ⟨zero, add, scale⟩

lemma Hull.sub (hf : Hull s w E l a f) (hg : Hull s w E l a g) :
    Hull s w E l a (f - g) :=
  linear.sub hf hg

lemma Hull.closed : Closed s l (Hull s w E l a) :=
  fun _ hf hap => .limit hf hap fun _ h => h

lemma Hull.of_blend (ha : a.HasExtra)
    (hf : blend (Safety s w l a) (E l a) f) :
    Hull s w E l a f := by
  induction hf using Submodule.span_induction with
  | mem f h => exact Or.elim h safe (sheet ha)
  | zero => exact zero
  | add _ _ _ _ hf hg => exact add hf hg
  | smul x _ _ h => exact scale x h

/-- Pool satisfying the extra laws, over an environment. -/
structure Fusion (s : Stage) (w : ℝ) (c : Cellar) (E : Pool) :
    Prop extends Env s w c, ExtraLaws s w c E

/-! ## Elementary properties -/

section
variable [PlaneTheory] [ModeTheory]

namespace Hull

lemma jar (hf : Hull s w E l a f) (e : Fusion s w c E) (h : Addr s c l a) :
    Jar s l f := by
  induction hf with
  | safe hf => exact hf.jar e.toEnv h
  | sheet ha hf => exact (e.sheets h ha).jar hf
  | add _ _ hf hg => exact hf.add hg
  | scale _ _ hf => exact hf.scale _
  | limit hj => exact hj

lemma wide (hf : Hull s w E l a f) (e : Fusion s w c E) (h : Addr s c l a) (hl : l ≠ 0) :
    Wide s.bandR l f := by
  induction hf with
  | safe hf => exact hf.wide e.toEnv h hl
  | sheet ha hf => exact (e.sheets h ha).wide hl hf
  | add _ _ hf hg => exact wide_linear.add hf hg
  | scale _ _ hf => exact wide_linear.scale _ hf
  | limit hj hap _ hi => exact wide_closed hj (hap.mono (fun _ => hi _))

omit [PlaneTheory] [ModeTheory] in
lemma off [SafetyTheory]
    (hf : Hull s w E l a f) (e : Fusion s w c E) (h : Addr s c l a) (hl : l ≠ 0) :
    Off f := by
  induction hf with
  | safe hf => exact (SafetyTheory.laws e.toEnv).off h hl hf
  | sheet ha hf => exact (e.sheets h ha).off hf
  | add _ _ hf hg => exact Off.linear.add hf hg
  | scale _ _ hf => exact Off.linear.scale _ hf
  | limit _ hap _ hi => exact hap.off hi

end Hull

variable [ArcTheory] [IntegrationTheory]

namespace Hull

lemma uniform [ElemTheory]
    (hf : Hull s w E l a f) (e : Fusion s w c E) (h : Addr s c l a) :
    UniformZ (s.fy 0.2) f := by
  have hq := (add_le_add_right e.upper (Soft.collar s)).trans (margins s).coarse
  by_cases hl : l = 0
  · subst l
    induction hf with
    | safe hf =>
      rw [safety_soft] at hf
      exact (hf.uniform e.road).mono' hq
    | sheet ha hf => exact (e.sheets h ha).soft rfl hf
    | add _ _ hf hg => exact hf.add' hg
    | scale x _ hf => exact (UniformZ.const x).mul' hf
    | limit _ hap _ hi => exact hap.uniform (fun _ => hi _)
  · exact (wide_uniform (hf.wide e h hl) (e.audible h hl)).mono'
      (((margins s).band_collar.le.trans (le_add_of_nonneg_right e.pos.le)).trans hq)

omit [ModeTheory] in
lemma mid (hf : Hull s w E 0 a f) (e : Fusion s w c E) (h : Addr s c 0 a) :
    Mid w f := by
  induction hf with
  | safe hf => rw [safety_soft] at hf; exact hf.mid e.road
  | sheet ha hf => exact ((e.sheets h ha).off hf).mid e.pos.le
  | add _ _ hf hg => exact Mid.linear.add hf hg
  | scale _ _ hf => exact Mid.linear.scale _ hf
  | limit _ hap _ hi => exact hap.mid hi

lemma low [GenericTheory]
    (hf : Hull s w E l a f) (e : Fusion s w c E) (h : Addr s c l a)
    (ha : a.grade < 2) : Safety s w l a f := by
  induction hf with
  | safe hf => exact hf
  | sheet he => exact (ha.ne (Plaque.two_extra he)).elim
  | add _ _ hf hg => exact safety_linear.add hf hg
  | scale _ _ hf => exact safety_linear.scale _ hf
  | limit hj hap _ hi => exact e.safe_closed h hj (hap.mono (fun _ => hi _))

end Hull

/-! ## Multiplication and pairing -/

variable [GenericTheory] [SafetyTheory]

omit [PlaneTheory] [ModeTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] in
lemma Env.safe_mul (e : Env s w c)
    (hb : Addr s c k .base) (h : Addr s c l a) (hr : Addr s c (k + l) a)
    (m : Meet k l) (hf : Safety s w k .base f) (hg : Safety s w l a g) :
    Safety s w (k + l) a (f * g) := by
  by_cases hl : k ≠ 0 ∨ l ≠ 0
  · exact (SafetyTheory.laws e).mul hb h hr m hl hf hg
  · simp only [not_or, not_ne_iff] at hl
    obtain ⟨rfl, rfl⟩ := hl
    rw [safety_soft] at hf hg
    rw [zero_add, safety_soft]
    exact (hf.mono (trail_nonneg e a)).mul hg

omit [ArcTheory] in
lemma Fusion.mul_base (e : Fusion s w c E)
    (hb : Addr s c k .base) (h : Addr s c l a) (hr : Addr s c (k + l) a)
    (m : Meet k l) (hf : Safety s w k .base f) (hg : Hull s w E l a g) :
    Hull s w E (k + l) a (f * g) := by
  have hj := hf.jar e.toEnv hb
  induction hg with
  | safe hg => exact .safe (e.safe_mul hb h hr m hf hg)
  | sheet ha hg => exact .sheet ha ((e.sheets h ha).mul hb hr m hf hg)
  | add _ _ hg hh => rw [mul_add]; exact .add hg hh
  | scale _ _ hg => rw [mul_smul_comm]; exact .scale _ hg
  | limit hg hap _ hi =>
    exact Hull.closed (hj.mul hg) (hap.mul f hj.toProfile.exists_price
      (fun _ hx => .of_mem (hi _ hx)))

omit [ArcTheory] [SafetyTheory] in
/-- It suffices to test against the generators of a hull. -/
lemma Hull.test (hf : Hull s w E l a f) (e : Fusion s w c E) (h : Addr s c l a)
    (hg : Jar s k g)
    (hs : ∀ y, Safety s w l a y → Narrow w (y * g))
    (he : a.HasExtra → ∀ y, E l a y → Narrow w (y * g)) :
    Narrow w (f * g) := by
  induction hf with
  | safe hf => exact hs _ hf
  | sheet ha hf => exact he ha _ hf
  | add _ _ hf hf' => rw [add_mul]; exact hf.add hf'
  | scale _ _ hf => rw [smul_mul_assoc]; exact hf.scale _
  | limit hf hap hx hi => exact hap.test hf (fun _ hy => (hx _ hy).jar e h) hg hi

lemma Fusion.pair (e : Fusion s w c E) (h : Addr s c l a)
    (hf : Hull s w E l a f) (hg : Hull s w E (-l) a.opp g) :
    Narrow w (f * g) := by
  apply hf.test e h (hg.jar e h.opp)
  · intro y hy
    rw [mul_comm]
    refine hg.test e h.opp (hy.jar e.toEnv h) ?_ ?_
    · intro z hz
      rw [mul_comm]
      exact e.safe_moment h hy hz
    · intro ha z hz
      exact (e.sheets h.opp ha).moment_safe hz (by rwa [neg_neg, a.opp_invol])
  · intro ha y hy
    rw [mul_comm]
    refine hg.test e h.opp ((e.sheets h ha).jar hy) ?_ ?_
    · intro z hz
      rw [mul_comm]
      exact (e.sheets h ha).moment_safe hy hz
    · intro _ z hz
      rw [mul_comm]
      exact (e.sheets h ha).moment hy hz

/-! ## Stability -/

variable [TransferTheory] [FilterTheory] [ElemTheory]

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [SafetyTheory]
  [TransferTheory] [FilterTheory] [ElemTheory] in
lemma Hull.map (hf : Hull s w E l a f) (e : Fusion s w c E) (h : Addr s c l a)
    (T : Scalar → Scalar)
    (add : ∀ {f g}, Jar s l f → Jar s l g → T (f + g) = T f + T g)
    (scale : ∀ {f}, Jar s l f → ∀ x : KC, T (x • f) = x • T f)
    (safe : ∀ {f}, Safety s w l a f → Safety s w k a (T f))
    (sheet : ∀ {f}, a.HasExtra → E l a f → Hull s w E k a (T f))
    (jar : ∀ {f}, Jar s l f → Jar s k (T f))
    (limit : ∀ {P Q : Class} {f}, Jar s l f → Approx P f →
      (∀ y, P y → Hull s w E l a y) → (∀ y, P y → Approx Q (T y)) →
      Approx Q (T f)) :
    Hull s w E k a (T f) := by
  induction hf with
  | safe hf => exact .safe (safe hf)
  | sheet ha hf => exact sheet ha hf
  | add hf hg hf' hg' =>
    rw [add (hf.jar e h) (hg.jar e h)]
    exact .add hf' hg'
  | scale _ hf hf' => rw [scale (hf.jar e h)]; exact .scale _ hf'
  | limit hj hap hx hi =>
    exact Hull.closed (jar hj) (limit hj hap hx (fun y hy => .of_mem (hi y hy)))

lemma Fusion.sheet_roll (e : Fusion s w c E) (h : Addr s c 0 a)
    {o} (ho : Soft.Sign o) (ha : a.HasExtra) (hf : E 0 a f) :
    Hull s w E 0 a (Soft.roll s o f) := by
  have H := e.sheets h ha
  obtain ⟨v, hv, ht⟩ := H.primitive rfl hf
  rw [← sub_add_cancel f (Cal.D 2 v), roll_add, (H.jar hv).roll_D ho]
  apply Hull.add
  · apply Hull.safe
    obtain rfl := h.soft.resolve_left (by
      rintro rfl
      have := Plaque.two_extra ha
      cases this)
    rw [safety_soft]
    exact ht.roll e.road e.pos.le ho
  · obtain ⟨χ, hχ, hv'⟩ := (e.road.rope_flag le_rfl ho 3).trim e.road le_rfl
      ((H.jar hv).sealed.mul _)
    -- Use a degree-zero trail as multiplier.
    have meet : Meet 0 0 := ⟨0, .inl rfl, .inl rfl, .inl (zero_add _)⟩
    have hχ' : Safety s w 0 .base χ := by rw [safety_soft]; exact hχ
    rw [hv']
    have hb : Addr s c 0 .base := Or.inl rfl
    exact zero_add (0 : Label) ▸ e.mul_base hb h (by rwa [zero_add]) meet hχ' (.sheet ha hv)

lemma Fusion.stable (e : Fusion s w c E) (h : Addr s c l a) :
    Stable s w l (Hull s w E l a) where
  radial hf := by
    refine hf.map e h rad
      (fun _ _ => funext fun _ => smul_add ..)
      (fun _ x => funext fun _ => smul_comm _ x _)
      (e.safe_stable h).radial
      (fun ha hf => .sheet ha ((e.sheets h ha).radial hf))
      Jar.radial ?_
    exact fun hj hap hx => hap.radial hj.belt (fun _ hy => ((hx _ hy).jar e h).belt)
  angular hf hu hp :=
    hf.map e h (ang _)
      (fun _ _ => funext fun _ => mul_add ..)
      (fun _ _ => funext fun _ => mul_left_comm ..)
      (fun hf => (e.safe_stable h).angular hf hu hp)
      (fun ha hf => .sheet ha ((e.sheets h ha).angular hf hu hp))
      (fun hf => hf.angular hu hp)
      (fun _ hap _ => hap.angular hu hp)
  deriv hf i :=
    hf.map e h (Cal.D i)
      (fun hf hg => D_add hf.reg hg.reg _)
      (fun hf => D_smul hf.reg _)
      (fun hf => (e.safe_stable h).deriv hf i)
      (fun ha hf => .sheet ha ((e.sheets h ha).deriv hf i))
      (fun hf => hf.D _)
      (fun _ hap hx => hap.deriv (fun _ hy => (hx _ hy).uniform e h) i)
  roll {f o} hf hl ho := by
    subst l
    exact hf.map e h (Soft.roll s o)
      (fun _ _ => roll_add ..)
      (fun _ _ => roll_smul ..)
      (fun hf => (e.safe_stable h).roll hf rfl ho)
      (e.sheet_roll h ho)
      (fun hf => hf.roll e.road ho)
      (fun hj hap hx => hap.roll hj e.road ho (fun _ hy => (hx _ hy).jar e h))

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory] in
lemma Hull.shift (hf : Hull s w E l a f) (e : Fusion s w c E) (h : Addr s c l a)
    (sh : Shift s l k) :
    Hull s w E k a (retime l k f) :=
  hf.map e h (retime l k)
    (fun _ _ => funext fun _ => mul_add ..)
    (fun _ _ => funext fun _ => mul_left_comm ..)
    ((SafetyTheory.laws e.toEnv).shift h (e.addr_shift h sh) sh)
    (fun ha hf => .sheet ha ((e.sheets h ha).shift hf (e.addr_shift h sh) sh))
    (fun hf => hf.retime sh.charge)
    (fun _ hap _ => hap.retime _ _)

end

/-! ## Oscillator regularity by iteration -/

section
variable (s l) (σ : K)

lemma osc_zero : s.osc l σ 0 = 0 := by
  funext X
  simp only [osc_eq, D_zero, Pi.zero_apply, smul_zero, mul_zero, add_zero, sub_zero]

variable [ArcTheory] [TransferTheory] [FilterTheory]

lemma osc_add (hf : Reg f) (hg : Reg g) :
    s.osc l σ (f + g) = s.osc l σ f + s.osc l σ g := by
  funext X
  simp only [osc_eq, D_add hf hg, D_add (hf.D _) (hg.D _), Pi.add_apply, smul_add, mul_add]
  rw [add_add_add_comm, add_sub_add_comm, add_sub_add_comm, smul_add]

lemma osc_scale (hf : Reg f) (x : KC) :
    s.osc l σ (x • f) = x • s.osc l σ f := by
  funext X
  simp only [osc_eq, D_smul hf, D_smul (hf.D _), Pi.smul_apply]
  rw [smul_comm x, smul_sub x, smul_sub x, smul_comm x, smul_comm x,
    ← mul_smul_comm x, smul_add x, ← mul_smul_comm x, smul_comm x]

lemma osc_sub (hf : Reg f) (hg : Reg g) :
    s.osc l σ (f - g) = s.osc l σ f - s.osc l σ g := by
  rw [eq_sub_iff_add_eq, ← osc_add _ _ _ (hf.sub hg) hg, sub_add_cancel]

end

def Range (s : Stage) (w : ℝ) (E : Pool) (l : Label) (a : Plaque) (σ : K) : Class :=
  fun f => ∃ v d, Hull s w E l a v ∧ Safety s w l a d ∧ f = s.osc l σ v + d

variable {σ : K}

lemma Range.safe (hf : Safety s w l a f) : Range s w E l a σ f :=
  ⟨0, f, .zero, hf, by rw [osc_zero, zero_add]⟩

section
variable [PlaneTheory] [ModeTheory] [ArcTheory] [TransferTheory] [FilterTheory]

lemma Range.linear (e : Fusion s w c E) (h : Addr s c l a) :
    Linear (Range s w E l a σ) where
  zero := .safe safety_linear.zero
  add := by
    rintro _ _ ⟨f, d, hf, hd, rfl⟩ ⟨g, d', hg, hd', rfl⟩
    refine ⟨_, _, hf.add hg, safety_linear.add hd hd', ?_⟩
    rw [osc_add _ _ _ (hf.jar e h).reg (hg.jar e h).reg, add_add_add_comm]
  scale := by
    rintro x _ ⟨f, d, hf, hd, rfl⟩
    refine ⟨_, _, .scale x hf, safety_linear.scale x hd, ?_⟩
    rw [smul_add, osc_scale _ _ _ (hf.jar e h).reg]

lemma Range.iterate (e : Fusion s w c E) (h : Addr s c l a) (hl : l ≠ 0)
    (ha : a.HasExtra) (hσ : σ = 1 ∨ σ = -1)
    (hf : E l a f) {p : ℝ} (hp : Price p f) (n : ℕ) :
    ∃ g, Range s w E l a σ g ∧ Price (p + n * (w / 2)) (f - g) := by
  induction n generalizing f p with
  | zero =>
    exact ⟨0, (linear e h).zero, by rwa [Nat.cast_zero, zero_mul, add_zero, sub_zero]⟩
  | succ n ih =>
    obtain ⟨v, r, hv, hr, hpr, d⟩ := (e.sheets h ha).osc_step hσ hl hf hp
    have hy : Range s w E l a σ (f + r) :=
      ⟨v, _, .sheet ha hv, safety_linear.neg d, by rw [neg_sub, add_sub_cancel]⟩
    obtain ⟨g, hg, hg'⟩ := ih hr hpr
    refine ⟨_, (linear e h).sub hy hg, ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ (w / 2), ← add_assoc,
      add_sub_assoc f, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact hg'.neg

variable [IntegrationTheory] [GenericTheory]

lemma Range.approx (e : Fusion s w c E) (h : Addr s c l a) (hl : l ≠ 0)
    (hσ : σ = 1 ∨ σ = -1)
    (hf : Hull s w E l a f) :
    Approx (Range s w E l a σ) f := by
  induction hf with
  | safe hf => exact .of_mem (.safe hf)
  | sheet ha hf =>
    obtain ⟨p, hp⟩ := ((e.sheets h ha).jar hf).toProfile.exists_price
    intro q
    obtain ⟨n, hn⟩ := exists_nat_gt ((q - p) / (w / 2))
    obtain ⟨g, hg, hg'⟩ := iterate e h hl ha hσ hf hp n
    exact ⟨g, hg, hg'.mono (sub_le_iff_le_add'.mp
      ((div_lt_iff₀ (half_pos e.pos)).mp hn).le)⟩
  | add _ _ hf hg => exact (linear e h).approx.add hf hg
  | scale _ _ hf => exact (linear e h).approx.scale _ hf
  | limit _ hap _ hi => exact hap.bind (fun _ => hi _)

lemma Fusion.osc (e : Fusion s w c E) (h : Addr s c l a) (hl : l ≠ 0)
    (hs : Mode.OscPrice s.toPlane s.bandR l (Safety s w l a)) :
    Mode.OscRule s.toPlane s.bandR l (Hull s w E l a) := by
  intro σ hσ u hu hos
  apply Hull.closed (jar_wide hu (h.low hl))
  intro p
  obtain ⟨loss, hprice⟩ := hs
  obtain ⟨_, ⟨v, d, hv, hd, rfl⟩, hp⟩ := Range.approx e h hl hσ hos (p + loss)
  rw [← sub_sub, ← osc_sub _ _ _ hu.reg (hv.jar e h).reg] at hp
  obtain ⟨y, _, hy, hp⟩ := hprice hσ (wide_linear.sub hu (hv.wide e h hl))
    (hd.wide e.toEnv h hl) hd _ hp
  exact ⟨_, hv.add (.safe hy), by rwa [add_sub_cancel_right, sub_sub] at hp⟩

end

/-! ## The grading -/

def Room (s : Stage) (w : ℝ) (E : Pool)
    (d : ℕ) (l : Label) (a : Plaque) : Class :=
  if d ≤ 2 then Hull s w E l a else Polar s w l a

omit [Request] [Design] [Forecast] in
lemma Meet.symm (m : Meet l k) : Meet k l :=
  let ⟨_, hl, hk, h⟩ := m
  ⟨_, hk, hl, add_comm l k ▸ h⟩

omit [Zoom] [Request] [Design] [Forecast] in
lemma rotate {G : Type} [AddCommGroup G] (x y : G) :
    y + -(x + y) = -x := by
  rw [neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]

omit [Request] [Design] [Forecast] in
lemma Meet.turn (m : Meet l k) : Meet k (-(l + k)) :=
  let ⟨_, hl, hk, h⟩ := m
  ⟨_, hk, h.neg, by rw [rotate]; exact hl.neg⟩

section
variable [PlaneTheory] [ModeTheory] [ArcTheory] [IntegrationTheory]
  [GenericTheory] [SafetyTheory]
variable {b r : Plaque}

namespace Fusion

lemma first (e : Fusion s w c E)
    (ha : Addr s c l a) (hb : Addr s c k b) (hr : Addr s c (l + k) r)
    (grade : a.grade + b.grade = r.grade) (hw : a.word + b.word = r.word)
    (m : Meet l k) (hf : Hull s w E l a f) (hg : Hull s w E k b g)
    (zero : a.grade = 0) : Hull s w E (l + k) r (f * g) := by
  obtain rfl := Plaque.base_of_zero zero
  rw [zero, zero_add] at grade
  rw [Plaque.word, zero_add] at hw
  obtain rfl := hb.unique e.toEnv hr grade hw
  exact e.mul_base ha hb hr m (hf.low e ha (zero.trans_lt (by decide))) hg

lemma mul_low (e : Fusion s w c E)
    (ha : Addr s c l a) (hb : Addr s c k b) (hr : Addr s c (l + k) r)
    (grade : a.grade + b.grade = r.grade) (hw : a.word + b.word = r.word)
    (m : Meet l k) (hf : Hull s w E l a f) (hg : Hull s w E k b g) :
    Hull s w E (l + k) r (f * g) := by
  by_cases h : a.grade = 0
  · exact e.first ha hb hr grade hw m hf hg h
  by_cases h' : b.grade = 0
  · rw [add_comm, mul_comm]
    exact e.first hb ha (add_comm l k ▸ hr)
      ((add_comm ..).trans grade) ((add_comm ..).trans hw) m.symm hg hf h'
  have := r.grade_le
  have gr : r.grade = 2 := by omega
  have ff := hf.low e ha (by omega)
  have gg := hg.low e hb (by omega)
  obtain ⟨i, rfl⟩ := Plaque.one_of_one (show a.grade = 1 by omega)
  obtain ⟨j, rfl⟩ := Plaque.one_of_one (show b.grade = 1 by omega)
  rcases hr.pair (i := i) (j := j) gr hw.symm with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|rfl|rfl
  · exact .of_blend (.inl rfl) (e.two ha hb hr m ff gg)
  · exact .safe ((SafetyTheory.laws e.toEnv).mul_twin ha hb hr m ff gg)
  · exact .of_blend (.inr trivial) (e.mix ha hb hr m ff gg)
  · rw [add_comm, mul_comm]
    exact .of_blend (.inr trivial) (e.mix hb ha (add_comm l k ▸ hr) m.symm gg ff)

variable {d t : ℕ}

/-- Pairing against the complementary degree. -/
lemma pair_high (e : Fusion s w c E)
    (ha : Addr s c l a) (grade : a.Degree d)
    (hf : Room s w E d l a f) (hg : Hull s w E (-l) a.opp g) :
    Narrow w (f * g) := by
  rw [Room] at hf
  split_ifs at hf with hd
  · exact e.pair ha hf hg
  have := grade.high (by omega)
  exact hf.test (hg.low e ha.opp (by rw [a.grade_opp]; omega))

variable [TransferTheory] [FilterTheory] [ElemTheory]

lemma layer (e : Fusion s w c E) (h : Addr s c l a) (grade : a.Degree d) :
    Layer s w l a (Room s w E d l a) := by
  rw [Room]
  split_ifs with hd
  · have hs := e.stable h
    exact {
      toLinear := Hull.linear
      jar hf := hf.jar e h
      closed := Hull.closed
      radial := hs.radial
      angular hu hp _ hf := hs.angular hf hu hp
      deriv i _ hf := hs.deriv hf i
      roll hl _ _ ho hf := hs.roll hf hl ho
      mid := by rintro rfl _ hf; exact hf.mid e h
      safe := Hull.safe
      osc := e.osc h
    }
  have := grade.high (by omega)
  exact e.polar_layer h (by omega)

lemma mul_ordered (e : Fusion s w c E)
    (ha : Addr s c l a) (hb : Addr s c k b) (hr : Addr s c (l + k) r)
    (da : a.Degree d) (db : b.Degree t) (dr : r.Degree (d + t))
    (hw : a.word + b.word = r.word) (m : Meet l k)
    (hf : Room s w E d l a f) (hg : Room s w E t k b g)
    (ord : t ≤ d) :
    Room s w E (d + t) (l + k) r (f * g) := by
  rw [Room]
  split_ifs with hd
  · -- Low degrees
    have h : d ≤ 2 := by omega
    rw [Room, ite_eq_left h] at hf
    rw [Room, ite_eq_left (ord.trans h)] at hg
    apply e.mul_low ha hb hr _ hw m hf hg
    rw [← da.low h, ← db.low (ord.trans h), dr.low hd]
  -- Output degree three or four
  have ja := dr.high (by omega)
  have jb := da.high (by omega)
  have ht : t ≤ 2 := by omega
  have := db.low ht
  have act := e.layer ha da
  rw [Room, ite_eq_left ht] at hg
  refine ⟨(act.jar hf).mul (hg.jar e hb), ?_, ?_⟩
  · intro hr
    by_cases hk : k = 0
    · subst k
      rw [add_zero] at hr
      exact (act.mid hr hf).mul (hg.mid e hb)
    rw [mul_comm]
    exact ((hg.off e hb hk).mul f).mid e.pos.le
  -- Transpose: multiply the smaller-degree field by the opposite test
  -- (total degree ≤ two), then use pairing in the original degree.
  intro x hx
  rw [mul_assoc]
  apply e.pair_high ha da hf
  rw [← rotate l k]
  apply e.mul_low hb hr.opp (by rw [rotate]; exact ha.opp) _ _ m.turn hg (.safe hx)
  · rw [a.grade_opp, r.grade_opp]; omega
  · rw [r.word_opp, a.word_opp, ← hw, rotate]

lemma crate (e : Fusion s w c E) : Crate s w c (Room s w E) where
  layer := e.layer
  shift := by
    intro d l k a f ha da sh
    rw [Room, Room]
    split_ifs
    · exact fun hf => hf.shift e ha sh
    · exact e.polar_shift ha sh
  mul := by
    intro d t l k a b r f g ha hb hr da db dr hw m hf hg
    rcases le_total t d with ord | ord
    · exact e.mul_ordered ha hb hr da db dr hw m hf hg ord
    · rw [add_comm l k, add_comm d t, mul_comm]
      rw [add_comm] at hr
      rw [add_comm] at dr
      rw [add_comm] at hw
      exact e.mul_ordered hb ha hr db da dr hw m.symm hg hf ord

end Fusion
end

omit [Zoom] [Request] [Design] [Forecast] in
theorem makeMilkTheory
    [PlaneTheory] [ModeTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] [ElemTheory] [SafetyTheory] [ExtraTheory] :
    MilkTheory where
  modules e := by
    obtain ⟨E, hE⟩ := ExtraTheory.laws e
    exact ⟨_, Fusion.crate ⟨e, hE⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.Dairy.makeMilkTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy
