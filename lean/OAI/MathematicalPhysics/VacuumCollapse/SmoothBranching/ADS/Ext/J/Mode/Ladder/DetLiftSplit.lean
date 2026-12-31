module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.DetLiftVariation

/-!
# Splitting an ideal leg

Take the regular Hermite branch formula through the wavelet
ladder. We differentiate the split field, getting the expected
principal rule by the eikonal identity for the two branch phases;
thus the packet symbol does give the principal amplitude there.
We use this both for the original wave and for the variation of it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DPrice

open ZoomCalc Det
open scoped Matrix ComplexConjugate
open WF

variable [Zoom] [Request] [Design] [Forecast] {g : Setup}

abbrev width (g : Setup) := g.s.ny 0.001
abbrev precision (g : Setup) := g.s.ny 0.9

namespace Row

variable (r : Row g)

abbrev leg := asLeg g.s r.r
abbrev D : K4 → Prop := Beam.Regular g.p r.leg
abbrev carrier := Lift.carrier g.s r.r

def v (b : Bool) (X : K4) : K := Beam.V g.p r.leg b (Beam.screen g.p X)
def path (b : Bool) (X : K4) : PathPoint :=
  ((Beam.screen g.p X 0, X 3), r.y, r.v b X)

def edge (b : Bool) (X : K4) : KC :=
  Beam.scone g.p r.leg r.l (Beam.screen g.p X) (r.v b X)

/-- WKB normalization from the packet normalization. -/
def gain : K := Lift.gain g.s r.r * r.amp

end Row

/-- Slow factors in a branch decomposition, with variable price. -/
structure Silk (r : Row g) (p : ℝ) (f : K4 → KC) : Prop where
  lifts : LiftsOn f {X | r.D X}
  hol {X} : r.D X → Hol f (disc (width g) X)
  price {X} : r.D X → Price p (f X)

namespace Silk

variable {r : Row g} {p q : ℝ} {f f' : K4 → KC}

theorem const {c} (h : Price p c) : Silk r p (fun _ => c) :=
  ⟨.const _, fun _ => .const _, fun _ => h⟩

theorem mul (h : Silk r p f) (h' : Silk r q f') :
    Silk r (p + q) (fun X => f X * f' X) :=
  ⟨h.lifts.mul h'.lifts, fun d => (h.hol d).mul (h'.hol d),
    fun d => (h.price d).mul (h'.price d)⟩

theorem mul0 (h : Silk r p f) (h' : Silk r 0 f') :
    Silk r p (fun X => f X * f' X) := by simpa using h.mul h'

theorem mono (h : Silk r p f) (le : q ≤ p) : Silk r q f :=
  ⟨h.lifts, h.hol, fun d => (h.price d).mono le⟩

theorem add (h : Silk r p f) (h' : Silk r p f') :
    Silk r p (fun X => f X + f' X) :=
  ⟨h.lifts.add h'.lifts, fun d => (h.hol d).add (h'.hol d),
    fun d => (h.price d).add (h'.price d)⟩

theorem star (h : Silk r p f) : Silk r p (fun X => conj (f X)) :=
  ⟨h.lifts.conj, fun d _ ha ha' => by
    have c := h.hol d ha ha'
    constructor
    · simpa using c.1
    · simpa using c.2.neg,
    fun d => (h.price d).conj⟩

theorem angle {u : K → KC} (h : UniformZ g.w u) (c : Price p u) :
    Silk r p (fun X => u (X 3)) where
  lifts := (LiftsOn.id.apply 3).post h.lifts
  price _ := c _
  hol {X} _ := (h.hol (X 3)).comp (Hol.id.apply 3)
    fun _ hx => (High.mono hx (by eprice [g.s.weight_pos] : g.w ≤ width g)).apply 3

end Silk

def Plump (r : Row g) := Tall g.s r.r

namespace Plump

variable {r : Row g} (t : Plump r)
include t

theorem pc : ExactPrice (-g.s.bandN) r.q := by
  simpa [Params.ny, Params.fy] using Tall.q_price t

theorem good : Beam.Good r.leg := by
  refine ⟨Tall.asLeg_price t, ?_⟩
  change ExactPrice _ (r.q / g.s.n)
  simpa using t.pc.div (price_n g.s)

variable [BeamTheory]

theorem facts : Beam.RayFacts g.p g.narrow r.leg :=
  (BeamTheory.laws g.hp).ray t.good

theorem wide {X} (d : r.D X) : disc (width g) X ⊆ {X | r.D X} :=
  fun _ hx => t.facts.regular d (High.mono hx (by eprice [g.s.weight_pos]))

omit t in
theorem cmp : Beam.Compare g.s r.note r.leg :=
  BeamTheory.compare g.valid r.note r.ne

theorem price_v (b) {X} (d : r.D X) : Price 0 (r.v b X) :=
  (t.facts.unit _ d.2).price

variable [ArcTheory]

theorem chart {f : Beam.Screen → K} {D} (h : Beam.Slow g.narrow f D)
    (hd : ∀ X, r.D X → D (Beam.screen g.p X)) :
    Beam.Slow (width g) (fun X => f (Beam.screen g.p X)) r.D := by
  have s := (BeamTheory.laws g.hp).screen
  have p : 0 ≤ g.narrow := by eprice [g.s.weight_pos]
  have w : g.narrow ≤ width g := by eprice [g.s.weight_pos]
  refine ⟨h.lifts.comp (s.lifts.mono fun _ d => d.1) hd, fun {X} d => ?_,
      fun d => h.price (hd _ d)⟩
  have a := s.hol d.1
  refine (h.hol (hd _ d)).comp (a.mono fun _ hx => High.mono hx w) fun Y hy => ?_
  have c := a.high_sub_disc (p := 0)
    (fun _ hz => s.price (t.facts.regular d (High.mono hz p)).1)
    (High.mono hy w) mem_disc_self hy
  exact c.mono (by eprice [g.s.weight_pos])

theorem normal : Beam.Slow (width g) r.normal r.D := by
  have e : r.normal = fun X => Beam.Z g.p r.leg (Beam.screen g.p X) :=
    funext fun X => ((cmp (r := r)).center X).symm
  rw [e]
  exact t.chart t.facts.Z fun _ d => d.2.price

theorem dx_silk [TransferTheory] [FilterTheory] {f p} (h : Silk r p f) :
    Silk r (p - width g) (fun X => difZ f X (Pi.single 2 1)) := by
  constructor
  · have a := h.lifts.difZ_local fun _ d => ⟨t.wide d, h.hol d⟩
    have b : LiftsOn (fun X => (X, (Pi.single 2 1 : K4))) {X | r.D X} :=
      LiftsOn.id.pair (.const (Pi.single 2 1 : K4))
    have e := a.comp b fun _ hx => ⟨hx, trivial⟩
    exact e
  · intro X d
    exact (h.hol d).hol_difZ_const (.disc ..) (Pi.single 2 1)
  · intro X d
    have p0 : Price 0 (Pi.single 2 1 : K4) := by
      intro i; rw [Pi.single_apply]; split; exact .one; exact .zero
    simpa using (h.hol d).price_difZ_disc (fun _ hx => h.price (t.wide d hx))
      mem_disc_self p0
end Plump

/-! ## Normalization -/

def density (p : Plane) (s : K) : K := K.sqrt (p.A s * p.ρ s)

theorem Setup.pd (g : Setup) (s) : 0 < g.p.A s * g.p.ρ s :=
  mul_pos (g.hp.A_pos _) (g.hp.ρ_pos _)

theorem Setup.density_price [PlaneTheory] (g : Setup) (s) : ExactPrice 0 (density g.p s) := by
  simpa [density] using ((g.exactA s).mul (g.exactρ s)).sqrt (g.pd s).le

theorem Setup.density_inv [PlaneTheory] [ArcTheory] [ElemTheory] (g : Setup) :
    UniformZ g.narrow (fun s => (density g.p s)⁻¹) :=
  ((g.seedA.mul g.seedρ).unif.sqrt (fun s => (g.exactA s).mul (g.exactρ s))).inv g.density_price

theorem Setup.S [PlaneTheory] (g : Setup) {s} (ps : Price 0 s) : Price 0 (g.p.S s) := by
  simpa using (g.bounds.S s).price.add
    (show Price 0 (-g.p.Ω * s) by dprice [g.bounds.Ω.price, ps])

def spinPhase (g : Setup) (s : K) := g.σ * g.p.S s

theorem silkPhase [PlaneTheory] [ArcTheory] [ElemTheory] (r : Row g) :
    Silk r 0 (fun X => KC.phase (spinPhase g (X 3))) := by
  have w : 0 ≤ width g := by eprice [g.s.weight_pos]
  have h : UniformZ (width g) (spinPhase g) :=
    .mul' (.const _) (g.calculus.S_uniform.mono' (by eprice [g.s.weight_pos]))
  refine ⟨((LiftsOn.id.apply 3).post h.lifts).phase, fun {X} d => ?_, fun _ => ?_⟩
  · have p := h.hol (X 3)
    refine ((hol_phase _).comp p (p.mapsTo_disc (p := 0) fun a ha => ?_)).comp
      (Hol.id.apply 3) (fun _ hx => High.apply hx 3)
    have y : Price 0 a := by simpa using ((High.mono ha w).price.add (d.1.apply 3))
    unfold spinPhase; dprice [g.spin.price, g.S y]
  · dprice []

namespace Row
variable (r : Row g)

abbrev c := Radial.factor r.l
def charge := K.sqrt (2 * |r.leg.q|)

/-- Branch-independent factor before radial amplitude. -/
def pre (X : K4) : KC :=
  r.gain * ((density g.p (X 3))⁻¹ : K) * KC.phase (spinPhase g (X 3))

theorem n_pos (g : Setup) : 0 < g.s.n := mon_pos _

theorem abs_leg : |r.leg.q| = |r.q| / g.s.n := by
  change |r.q / g.s.n| = _
  rw [abs_div, abs_of_pos (n_pos g)]

theorem gain_eq [ModeTheory] : r.gain = r.charge⁻¹ / r.c := by
  have q := abs_pos.mpr r.ne
  have e : 2 * |r.q| * g.s.τ = (g.s.n * g.s.τ) * (2 * |r.leg.q|) := by
    rw [r.abs_leg]
    have n := n_pos g
    field_simp
  have p := mul_pos (n_pos g) (tau_pos g)
  rw [gain, Lift.gain, r.amp_eq, e, K.sqrt_mul p.le, mul_inv, div_mul_eq_mul_div, ← mul_assoc,
    mul_inv_cancel₀ (K.sqrt_pos.mpr p).ne', one_mul]
  rfl

/-- Branch sign in action coordinates. -/
def orient (b : Bool) := r.q / |r.q| * Beam.sgn b

theorem orient_eq (b) : r.orient b = g.ε * Beam.sgn b := by
  rw [orient, (div_eq_iff (abs_ne_zero.mpr r.ne)).mpr r.sign_abs.symm]

theorem orientation (b) : UnitSign (r.orient b) := by
  rw [r.orient_eq]
  exact g.sign.mul (by cases b; exact .inr rfl; exact .inl rfl)

def act (X) := Radial.action |r.q| r.l (r.normal X)
def radialAmp (X) := Radial.amp |r.q| r.l (r.normal X)
def branchAmp (b) (X) :=
  if r.orient b = 1 then r.radialAmp X else conj (r.radialAmp X)

theorem oscillation [BeamTheory] (b X) :
    r.carrier b X * KC.phase (spinPhase g (X 3)) =
      KC.phase (r.phase X) * KC.phase (r.orient b * r.act X) := by
  have cmp := Plump.cmp (r := r)
  have e := cmp.phase b X
  have z : g.s.Λ r.note = 0 := sub_self (g.p.baseKey r.r)
  have s : r.note.spin = g.σ := r.spin
  dsimp only at e
  rw [cmp.center, s, z, zero_mul, sub_zero] at e
  unfold carrier Lift.carrier
  change KC.phase (g.s.n * Beam.full _ r.leg b X) * _ = _
  rw [e, spinPhase, ← KC.phase_add, sub_add_cancel, KC.phase_add]
  rfl

end Row

namespace Plump

variable {r : Row g} (t : Plump r)
include t

theorem large : Radial.Large g.s.bandN |r.q| r.l :=
  ⟨by eprice [g.s.weight_pos], t.pc.abs,
   by simpa [Params.ny, Params.fy] using Tall.level_price t,
   abs_pos.mpr r.ne, Tall.level_pos t, r.int⟩

variable [BeamTheory]

omit t in
theorem energy (X) :
    Radial.energy |r.q| r.l (r.normal X) = Beam.rad g.p r.leg (Beam.screen g.p X) := by
  have cmp := cmp (r := r)
  have e := cmp.energy (Beam.screen g.s.toPlane X)
  rw [cmp.center] at e
  exact e

omit t in
theorem interior {X} (d : r.D X) :
    Radial.Interior 0 |r.q| r.l (r.normal X) := by
  unfold Radial.Interior
  rw [energy]
  exact ⟨d.2.pos, d.2.gap.low⟩

variable [HermiteTheory]

omit t [BeamTheory] in
theorem radialLaws (g : Setup) : Radial.Laws Radial.amp Radial.factor g.s.bandN 0 :=
  HermiteTheory.laws _ _ (by eprice [g.s.weight_pos]) le_rfl (by eprice [g.s.weight_pos])

omit [BeamTheory] in
theorem formula : Radial.Formula g.s.bandN 0 |r.q| r.l (Radial.amp |r.q| r.l) r.c :=
  (radialLaws g).formula t.large

theorem decompose {X} (d : r.D X) :
    (r.radial 0 (r.normal X) : KC) =
      ∑ b, r.branchAmp b X * KC.phase (r.orient b * r.act X) := by
  rw [Row.radial, Row.height_zero, Row.weight_zero, one_mul,
    show Hermite.scaled r.q = Hermite.scaled |r.q| by funext h x; simp [Hermite.scaled],
    t.formula.form (interior d)]
  have e (z : KC) : ((2 * z.re : K) : KC) = z + conj z := by ext <;> simp [two_mul]
  change ((2 * (r.radialAmp X * KC.phase (r.act X)).re : K) : KC) = _
  rw [e, map_mul, KC.conj_phase]
  rcases g.sign with s|s <;>
    simp [Row.branchAmp, r.orient_eq, s, Beam.sgn, add_comm, show (-1 : K) ≠ 1 by norm_num]

theorem base_split {X} (d : r.D X) :
    r.gain * r.wavelet 0 X =
      ∑ b, r.carrier b X * (r.pre X * r.branchAmp b X) := by
  rw [Row.wavelet, t.decompose d, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Row.envelope, Row.pre, KC.ofK_inv, ← density, div_eq_mul_inv]
  linear_combination - (r.gain : KC) * (density g.p (X 3) : KC)⁻¹ *
    r.branchAmp b X * r.oscillation b X

theorem branch_slow [ArcTheory] (b) : Silk r 0 (r.branchAmp b) := by
  have h : Silk r 0 r.radialAmp := by
    refine ⟨?_, fun d => ?_, fun d => by simpa [Row.radialAmp] using t.formula.price (interior d)⟩
    · have a := (LiftsOn.const |r.q|).pair ((LiftsOn.const r.l).pair t.normal.lifts)
      have e := (radialLaws g).lifts_amp.comp a fun _ d => ⟨t.large, interior d⟩
      exact e
    · exact (t.formula.hol (interior d)).comp (t.normal.hol d)
        ((t.normal.hol d).mapsTo_disc fun _ hx => t.normal.price (t.wide d hx))
  unfold Row.branchAmp
  split; exact h; exact h.star

theorem branch_lead (b) {X} (d : r.D X) :
    Price g.s.bandN
      (r.branchAmp b X - (r.c / K.sqrt |r.v b X|) • KC.phase (Beam.maslov r.leg r.l (r.v b X))) := by
  have e : |r.v b X| =
      (Radial.energy |r.q| r.l (r.normal X)).sqrt := by
    rw [energy, Row.v, Beam.V, abs_mul, abs_of_nonneg (K.sqrt_nonneg _)]
    cases b <;> simp [Beam.sgn]
  have m : Beam.maslov r.leg r.l (r.v b X) =
      -(r.orient b * (K.pi * r.l / 2)) := by
    rw [Row.v, t.facts.maslov _ _ d.2, Row.orient,
      r.abs_leg, show r.leg.q = _ / _ from rfl,
      div_div_div_cancel_right₀ (Row.n_pos g).ne']
  rw [m, e, Row.branchAmp, Row.radialAmp]
  have j := t.formula.lead (interior d)
  rw [mul_zero, sub_zero] at j
  rcases r.orientation b with h|h
  · rwa [h, ite_eq_left rfl, one_mul]
  · have j := j.conj
    rw [KC.smul_def, map_sub, map_mul, KC.conj_ofK, KC.conj_phase] at j
    rwa [h, ite_eq_right (by norm_num : (-1 : K) ≠ 1), neg_one_mul, KC.smul_def]

variable [ModeTheory]

omit [BeamTheory] in
theorem gain_price : Price 0 r.gain := by
  rw [r.gain_eq, Row.charge]
  have p := t.good.charge
  have q : ExactPrice 0 (K.sqrt (2 * |r.leg.q|)) := by
    have h : ExactPrice 0 (2 * |r.leg.q|) := by dprice [p]
    simpa using h.sqrt (by positivity)
  dprice [t.formula.unit, q]

omit [BeamTheory] in
theorem match_edge (b X) :
    r.pre X * ((r.c / K.sqrt |r.v b X|) • KC.phase (Beam.maslov r.leg r.l (r.v b X))) =
      r.edge b X := by
  let d := 2 * |r.leg.q|
  have p : 0 ≤ d := by unfold d; positivity
  have s : r.leg.spin = g.σ := r.spin
  have j : (r.gain : KC) * r.c = (d.sqrt : KC)⁻¹ := by
    rw [r.gain_eq, ← KC.ofK_mul, div_mul_cancel₀ _ t.formula.unit.ne_zero, KC.ofK_inv]
    rfl
  rw [Row.edge, Beam.scone, s, Row.pre, KC.smul_def, KC.ofK_div, KC.phase_add,
    show Beam.screen g.p X 1 = X 3 from rfl, spinPhase]
  let u := g.p.A (X 3)
  let v := g.p.ρ (X 3)
  rw [show K.sqrt (d * u * v * |r.v b X|) = d.sqrt * density g.p (X 3) * K.sqrt |r.v b X| by
    rw [mul_assoc d u, K.sqrt_mul (mul_nonneg p (g.pd _).le), K.sqrt_mul p]; rfl]
  simp only [KC.ofK_mul, KC.ofK_inv, div_eq_mul_inv, mul_inv_rev, ← j]
  ring

variable [PlaneTheory] [ArcTheory] [ElemTheory]

omit [BeamTheory] in
theorem pre : Silk r 0 r.pre := by
  have h : Price 0 (fun s => (((density g.p s)⁻¹ : K) : KC)) :=
    fun s => by dprice [g.density_price s]
  exact ((Silk.const t.gain_price.ofK).mul0
    (.angle ((g.density_inv.mono' g.wide).ofK) h)).mul0 (silkPhase r)
end Plump

/-! ## The wavelet induction -/

structure Split (r : Row g) (f : K4 → KC) (F : PathPoint → KC)
    (p q : ℝ) : Prop where
  formula :
    ∃ u : Bool → K4 → KC,
      (∀ b, Silk r p (u b)) ∧
      (∀ b X, r.D X → Price q (u b X - r.edge b X * F (r.path b X))) ∧
      ∀ X, r.D X → r.gain * f X = ∑ b, r.carrier b X * u b X

namespace Row

variable (r : Row g)

theorem zeta [BeamTheory] (b X) : ζ g.p (r.path b X) = r.normal X := by
  have h : ζ g.p (r.path b X) = Beam.Z g.p r.leg (Beam.screen g.p X) := by
    rw [ζ, mul_comm]; rfl
  exact h.trans ((Plump.cmp (r := r)).center X)

theorem path_px (b X) :
    Beam.px g.p r.leg (Beam.screen g.p X) (r.v b X) = px g.p (r.path b X) :=
  congrFun (TT.mast_eq g.hp (r.path b X)) 2

/-- Full-branch ladder rule. -/
def push (a : ℤ) (b : Bool) (u : K4 → KC) (X : K4) :=
  color g.p a (r.path b X) * u X +
    ((r.q : KC)⁻¹ * a * g.p.ρ (X 3)) * difZ u X (Pi.single 2 1)

end Row

namespace Plump

variable {r : Row g} (t : Plump r)
include t

variable [BeamTheory] [ElemTheory] [ArcTheory]

theorem dx_phase (b) {X} (d : r.D X) :
    HasDifZ (r.carrier b) X (Pi.single 2 1)
      (r.carrier b X * KC.I * (r.q * px g.p (r.path b X))) := by
  have ha : HolAt (Beam.full g.p r.leg b) X := ⟨_, (t.facts.full b).hol d⟩
  have h := ha.hasDifZ (Pi.single 2 1)
  rw [t.facts.eikonal b d, dotProduct_single, mul_one] at h
  change HasDifZ _ _ _ ((r.q / g.s.n) * Beam.px g.p r.leg (Beam.screen g.p X) (r.v b X)) at h
  have h := (HasDifZ.const g.s.n).mul h
  rw [zero_mul, zero_add, ← mul_assoc, mul_div_cancel₀ _ (Row.n_pos g).ne', r.path_px] at h
  rw [← KC.ofK_mul]
  exact h.phase

private def atX (r : Row g) (a : ℤ) (X : K4) (u v : KC) :=
  (r.normal X : KC) * u + a * (g.p.ρ (X 3) * (v / r.q - KC.I * r.tilt X * u))

private theorem push_one (a b) {X} (d : r.D X) {u} (h : Silk r 0 u) :
    ∃ v, HasDifZ (fun Y => r.carrier b Y * u Y) X (Pi.single 2 1) v ∧
      atX r a X (r.carrier b X * u X) v = r.carrier b X * r.push a b u X := by
  have p : HolAt u X := ⟨_, h.hol d⟩
  refine ⟨_, (t.dx_phase b d).mul (p.hasDifZ _), ?_⟩
  have s : px g.p (r.path b X) = r.tilt X + (r.path b X).V / g.p.ρ (X 3) := by rw [px, r.zeta]; rfl
  rw [atX, Row.push, color, r.zeta, s, KC.ofK_add, KC.ofK_div]
  have a' : (g.p.ρ (X 3) : KC) ≠ 0 := by simpa using (g.hp.ρ_pos (X 3)).ne'
  have q := r.cne
  field_simp
  ring

theorem push_split [LightTheory] (m : ℤ) {a} (ha : Step a) (e : Outward m a)
    {u : Bool → K4 → KC} (h : ∀ b, Silk r 0 (u b))
    (eq : ∀ X, r.D X → r.gain * r.wavelet m X = ∑ b, r.carrier b X * u b X)
    (X) (d : r.D X) :
    r.gain * r.wavelet (m + a) X = ∑ b, r.carrier b X * r.push a b (u b) X := by
  simp only [Fintype.sum_bool] at eq ⊢
  obtain ⟨v, hv, V⟩ := t.push_one a true d (h true)
  obtain ⟨w, hw, W⟩ := t.push_one a false d (h false)
  have dw := r.dx_wavelet X m
  let f := fun Y => r.gain * r.wavelet m Y
  have chain : HasDifZ f X (Pi.single 2 1) (v + w) :=
    (hv.add hw).congr (Filter.eventually_of_mem (disc_mem_nhdsZ _) fun Y hy => (eq Y (t.wide d hy)).symm)
  have da := ((HasDifZ.const (r.gain : KC)).mul dw).difZ.symm.trans chain.difZ
  have b : (r.gain : KC) * Cal.D 2 (r.wavelet m) X = v + w := by
    rw [Cal.D_zoom, dw.difZ]
    rwa [zero_mul, zero_add] at da
  have l := r.ladder_wavelet m ha X
  rw [along, ite_eq_left e, KC.ofK_one, one_mul] at l
  rw [← l, ← V, ← W]
  trans atX r a X (r.gain * r.wavelet m X) (v + w)
  · rw [← b, Row.ladder, Row.kick, atX]; ring
  · rw [eq X d]
    unfold atX; ring

omit [ElemTheory] in
theorem color_silk (a : ℤ) (b) : Silk r 0 (fun X => color g.p a (r.path b X)) := by
  have v := t.chart (t.facts.velocity b) fun _ d => d.2
  have v' : Silk r 0 (fun X => (r.v b X : KC)) :=
    ⟨v.lifts.ofK, fun d _ ha hy => .ofK (v.hol d ha hy), fun d => (v.price d).ofK⟩
  have n : Silk r 0 (fun X => (r.normal X : KC)) :=
    ⟨t.normal.lifts.ofK, fun d _ ha hy => .ofK (t.normal.hol d ha hy),
      fun d => (t.normal.price d).ofK⟩
  simp only [color, r.zeta]
  have p : Price 0 (KC.I * a) := by dprice []
  exact n.add ((Silk.const p).mul0 v')

variable [PlaneTheory] [LightTheory] [HermiteTheory] [ModeTheory]
variable [TransferTheory] [FilterTheory]

theorem split_wavelet (m : ℤ) :
    Split r (r.wavelet m) (harmonic g.p m) 0 (precision g) := by
  induction m using outward_induction with
  | zero =>
    refine ⟨_, fun b => t.pre.mul0 (t.branch_slow b), fun b X d => ?_, fun _ => t.base_split⟩
    rw [harmonic_zero, mul_one, ← t.match_edge, ← mul_sub]
    exact ((t.pre.price d).mul (t.branch_lead b d)).mono (by eprice [g.s.weight_pos])
  | step m a ha e ih =>
    obtain ⟨u, h, c, eq⟩ := ih.formula
    have p : Price g.s.bandN ((r.q : KC)⁻¹ * a) := by dprice g.s.weight_pos [t.pc]
    have y : Silk r 0 (fun X => (g.p.ρ (X 3) : KC)) :=
      Silk.angle g.seedρ.wide.ofK (fun s => (g.seedρ.price s).ofK)
    have k := fun b => ((Silk.const p).mul0 y).mul (t.dx_silk (h b))
    refine ⟨_, ?_, ?_, t.push_split m ha e h eq⟩
    · intro b
      exact ((t.color_silk a b).mul0 (h b)).add ((k b).mono (by eprice [g.s.weight_pos]))
    · intro b X d
      rw [Row.push, harmonic_out _ ha e, mul_left_comm (r.edge ..), add_sub_right_comm, ← mul_sub]
      exact ((((t.color_silk a b).price d).mul (c b X d)).mono (zero_add _).ge).add
        (((k b).price d).mono (by eprice [g.s.weight_pos]))

end Plump

namespace Plump
variable {r : Row g} (t : Plump r) [BeamTheory]
include t

theorem sample (b) {X} (d : r.D X) : Sample r (r.path b X) := by
  refine ⟨t.pc, ⟨d.2.price.apply 0, t.good.price.fst.snd.fst, t.price_v b d⟩, rfl, ?_⟩
  rw [radius2, r.zeta]
  change Price _ (_ + Beam.V _ _ _ _ ^ 2 - _)
  rw [Beam.V_sq d.2.pos.le, ← energy, Radial.energy]
  unfold Row.energy
  simp

end Plump

abbrev smallFee (s : Stage) := -(s.ny 0.00001)

section
variable [BeamTheory] [HermiteTheory] [ModeTheory] [LightTheory]
variable [PlaneTheory] [ElemTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem Packet.split {r : Row g} (t : Plump r) (tight : g.tight) {ℓ d f F}
    (h : Packet g ℓ d f F) (de : d ≤ 643) :
    Split r (f r) F (smallFee g.s) (g.s.ny 0.85) := by
  have cost := g.pay (d := d) (by omega)
  induction h with
  | add _ _ ih jh =>
    obtain ⟨u, a, b, c⟩ := ih.formula
    obtain ⟨v, x, y, z⟩ := jh.formula
    refine ⟨_, fun i => (a i).add (x i), fun i X d => ?_, fun X d => ?_⟩
    · rw [mul_add, add_sub_add_comm]
      exact (b i X d).add (y i X d)
    · simp only [mul_add, c X d, z X d, Finset.sum_add_distrib]
  | @atom c u hc hu m _ =>
    obtain ⟨v, h, a, e⟩ := (t.split_wavelet m).formula
    let P := g.s.ny (-0.000001)
    have pc : Silk r P (fun _ => c r.desk) :=
      ⟨.const _, fun _ => .const _, fun d =>
        (hc.price tight (t.sample true d).quantum).mono cost⟩
    have pu : Silk r P (fun X => u (X 3)) :=
      Silk.angle (hu.unif tight) ((hu.price tight).mono cost)
    refine ⟨_, fun b => ((pc.mul pu).mul0 (h b)).mono (by unfold P; eprice [g.s.weight_pos]),
      fun b X d => ?_, fun X d => ?_⟩
    · have s := t.sample b d
      have p := (hc.price tight s.classical).mono cost
      have q := (s.lip tight hc).mono (add_le_add le_rfl cost)
      rw [show (r.path b X).t = X 3 from rfl, mul_left_comm (r.edge ..)]
      rw [← sub_add_cancel (c r.desk) (c (face g.p (r.path b X))), add_mul, add_mul, add_sub_assoc, ← mul_sub]
      exact ((((q.sub_symm.mul (pu.price d)).mul ((h b).price d)).mono
         (by unfold P; eprice [g.s.weight_pos]))).add
        (((p.mul (pu.price d)).mul (a b X d)).mono (by unfold P; eprice [g.s.weight_pos]))
    · rw [mul_left_comm, e X d, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem Tensor.split {r : Row g} (t : Plump r) (tight : g.tight)
    {ℓ d f F} (h : Tensor g ℓ d f F) (de : d ≤ 643)
    {z : KC} (p : Price 0 z)
    {u} (eq : z • (r.gain : KC) • f r = u)
    {G : Bool → MF} (symb : ∀ b X, z • (r.edge b X • F (r.path b X)) = G b X) :
    Lift.Split g.s r.r (smallFee g.s) u G := by
  choose v S err formula using fun i j => ((h.part i j).split t tight de).formula
  let w := fun i j b X => z * v i j b X
  have s (i j b) : Silk r (smallFee g.s) (w i j b) :=
    ((Silk.const p).mul (S i j b)).mono (zero_add _).ge
  refine ⟨fun b X => Matrix.of fun i j => w i j b X, fun b => .matrix fun i j => (s i j b).lifts,
    fun b X d => ⟨?_, ?_, ?_⟩, fun X d => ?_⟩
  · intro x hx hy i j
    exact (s i j b).hol d hx hy
  · exact fun i j => (s i j b).price d
  · rw [← symb]
    intro i j
    change Price _ (z * v i j b X - z * _)
    rw [← mul_sub]
    exact (p.mul (err i j b X d)).mono (zero_add _).ge
  · rw [← eq]
    refine Matrix.ext fun i j => ?_
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.of_apply,
      formula i j X d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end

theorem Row.chief (r : Row g) (b X) :
    Lift.chief g.s r.r b X = r.edge b X • principalWave g.p g.σ (r.path b X) := by
  have e : Beam.eta g.p r.leg (Beam.screen g.p X) (r.v b X) =
      polarization g.p g.σ (r.path b X) := by
    have s : r.leg.spin = g.σ := r.spin
    have t : (Beam.screen g.p X) 1 = (r.path b X).t := rfl
    have c : Beam.crossY g.p r.leg (Beam.screen g.p X) =
        transverse g.p (r.path b X).t (r.path b X).y (radialX g.p (r.path b X)) := rfl
    rw [Beam.eta, s, t, r.path_px, c]
    funext i
    fin_cases i <;> simp [polarization, Plane.pol, last, endRatio, KC.smul_def]
    ring
  change _ • Beam.polarization g.p r.leg (Beam.screen g.p X) (r.v b X) = _
  rw [Beam.polarization, e]; rfl

theorem Plump.chief [BeamTheory] {r : Row g} (t : Plump r)
    (b) {X} (d : r.D X) :
    Price 0 (Lift.chief g.s r.r b X) := by
  have v : Price 0 (Beam.screen g.p X, r.v b X) := ⟨d.2.price, t.price_v b d⟩
  exact (((t.facts.scone r.l b).price d.2).smul (t.facts.polarization.price v)).mono (zero_add _).ge

variable {s : Stage} {r : Reed}

def taut (hs : s.Valid) (h : s.TestReed r) : Setup where
  s := s
  valid := hs
  ε := if 0 ≤ r.q then 1 else -1
  σ := r.spin
  sign := by split; exact .one; exact .inr rfl
  spin := (show s.Tuned _ from h).valid.spin
  tight := True

def chosen (hs : s.Valid) (h : s.TestReed r) : Row (taut hs h) where
  r := r
  test := h
  spin := rfl
  sign := by
    change |r.q| = (if 0 ≤ r.q then 1 else -1) * r.q
    split
    · rw [one_mul, abs_of_nonneg (by assumption)]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge (by assumption))]

variable [BeamTheory] [HermiteTheory] [ModeTheory] [LightTheory]
variable [PlaneTheory] [ElemTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem Plump.wave {r : Row g} (t : Plump r) (tight : g.tight) :
    Lift.Split g.s r.r 0 (Lift.gain g.s r.r • r.X) (Lift.chief g.s r.r) := by
  have eq : (1 : KC) • (r.gain : KC) • r.wave = Lift.gain g.s r.r • r.X := by
    rw [one_smul, Row.gain, KC.ofK_mul, mul_smul, r.scaled]
    exact IsScalarTower.algebraMap_smul KC (Lift.gain g.s r.r) _
  obtain ⟨u, l, h, e⟩ := Tensor.wave.split t tight (by decide) .one eq
    (G := Lift.chief g.s r.r) (fun b X => by rw [one_smul, r.chief])
  refine ⟨u, l, fun b X d => ?_, e⟩
  obtain ⟨w, _, v⟩ := h b X d
  exact ⟨w, by simpa using (v.mono (by eprice [g.s.weight_pos])).add (t.chief b d), v⟩

theorem plain (hs : s.Valid) : Lift.PlainLaw s :=
  fun _ h t => Plump.wave (r := chosen hs h) t trivial

theorem Plump.mark {r : Row g} (t : Plump r) (tight : g.tight)
    {ℓ L} (h : Turn g ℓ L) :
    Lift.Split g.s r.r (smallFee g.s)
      ((Lift.gain g.s r.r / g.s.n) • r.mark ℓ L)
      (fun b X => Lift.turn g.s r.r (ray g.p ℓ L) b X • Lift.chief g.s r.r b X) := by
  refine h.tensor.split t tight le_rfl t.good.charge.price.ofK ?_ ?_
  · rw [r.fatten,
      ← IsScalarTower.algebraMap_smul KC (Lift.gain g.s r.r / g.s.n), smul_smul, smul_smul]
    congr 1
    change (((r.q / g.s.n) : K) : KC) * ((Lift.gain _ _ * r.amp : K) : KC) =
      ((Lift.gain g.s r.r / g.s.n : K) : KC) * (r.amp * (r.q : KC))
    push_cast; ring
  · intro b X
    have e : Lift.turn g.s r.r (ray g.p ℓ L) b X =
        r.leg.q • source0 g.p ℓ L (r.path b X) := by rw [← turn_source]; rfl
    rw [e, r.chief, smul_comm (r.edge ..), KC.smul_def, mul_smul]

variable [ProfileTheory] [IntegrationTheory] [GenericTheory] [CombatTheory]

theorem answered (hs : s.Valid) {k} (hk : OkTag s k)
    {L} (h : Bud s (tag s k).ell L) (silent : Silenced s k L) :
    Lift.ResponseLaw s k L := by
  refine ⟨_, law hs hk h silent, fun r hr t => ?_⟩
  let g := taut hs hr
  let i := chosen hs hr
  have e : var0 s k L r = i.mark (tag s k).ell L := i.marked k
  rw [e]
  exact Plump.mark (r := i) t trivial (variation (g := g) (.tag hk) h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
