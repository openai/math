module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tempo
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.QuietSolutionOnTimeSlabs
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.AxisymmetricTransport.Forge

open Analysis.AsymptoticField Packet Memory
open scoped FastPack

variable [Scale]

def thin := Real.exp (-0.410)
def fastMass := ‖S‖ / ‖P‖ ^ 2
def theta : 𝓡 := cpowN (-0.01)

namespace Clock

variable (c : Clock)

/-! Trial allowances on inner height displacement, inner flux,
velocity deviation, axial label deviation. -/
def height := ‖S‖ ^ 3 * c.k ^ 2
def flux := ‖S‖ ^ 2 * c.k * c.σ
def vel := ‖S‖ ^ 4 * c.μ * c.σ
def offset := ‖S‖ ^ 5 * c.μ

def vz := c.μ * c.σ ^ 2 / ‖P‖
def slip := Real.exp (-10) * c.σ / c.k
def disperse := min 1 (‖L0‖ ^ 2 / c.r)
def depth := thin * c.disperse
def jump := ‖B‖ * ‖S‖ * c.σ
def pressure := ‖S‖ ^ 2 * c.k * c.σ ^ 2

end Clock

variable [Challenge]

def Rises (g : Clock → ℝ) : Prop :=
  ∀ c c', ‖c.scale‖ ≤ ‖c'.scale‖ → g c' ≤ g c

/-! ## Contracts -/

/-- A transport solver: evolution from initial data in standalone emission,
retarded solver cutting off before the slabs of interest in the nominal case. -/
structure Retard {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] [Fabric X]
    {a : Tile X} (L : Packet a → Packet a) where
  go : Packet a → Packet a → Packet a
  eqn (y f) : Sync live (L (go y f)) f
  start : Challenge.goal = .narrow → ∀ y f, Sync {Time.start} (go y f) y
  price {y f g} : Price y g → Price f (fun c => g c / c.r) → Rises g → Price (go y f) g
  disc {y f} : Disc y → Disc f → Disc (fun t => go (y t) (f t))

variable {w : Span} [CellCap w.slab]

abbrev Each (m : w.slab.Vol) (p : Clock → ℝ) : Prop :=
  ∀ b i, Price (m b i) p

structure Load (m : w.slab.Vol) (p : Clock → ℝ) : Prop where
  all : Price (total m) p
  col : Each (column m) p

theorem Load.mono {m : w.slab.Vol} {p q} (hm : Load m p) (h : ∀ c, p c ≤ q c) :
    Load m q :=
  ⟨hm.all.mono h, fun b i => (hm.col b i).mono h⟩

def loadFee (p q : Clock → ℝ) (c : Clock) :=
  c.disperse * max (thin * p c) (fastMass * q c)

/-- Moment estimate: after integration against lane tests at plain rates
(with a smaller size on compact banks), plain rates are recovered. Also
use a weak dispersion gain only relevant near the early seam. -/
def Moment (m : w.slab.Vol) : Prop :=
  ∀ (p q : Clock → ℝ), (∀ c, 0 ≤ p c) → (∀ c, 0 ≤ q c) →
    ∀ (f : w.slab.Vol), (∀ b i, banked b i → Price (f b i) p) → Each f q →
      Load (m * f) (loadFee p q)

variable [Layout]

variable (w) in
/-- Fixed data: reference velocity and clock. -/
structure Basis where
  v : w.slab.Vol
  age : w.slab.Qpkt
  speed : Each v (fun _ => ‖P‖)
  slow (b i) : banked b i → Price (v b i) (fun _ => 1)
  dt_v (b i) : dt (v b i) = 0
  slope (b i) : Price (dz (v b i)) Clock.vz
  v_apply (b i) {x} : x ∈ w.slab.qSlab.dom → v b i 0 x = rest b i (Frame.z x) x.2
  cost : Price age Clock.r
  dt_age : dt age = 1
  dz_age : dz age = 0
  age_apply {x} : x ∈ w.slab.qSlab.dom → age 0 x = (Frame.t x - origin : 𝓡)

def Basis.slide (a : Basis w) (d : w.slab.Vol) : w.slab.Vol :=
  fun b i => -(a.age * a.v b i) + d b i

namespace Basis

variable (a : Basis w)

theorem price_slide {d} (hd : Each d Clock.offset) :
    Each (a.slide d) (fun c => c.r * ‖P‖) :=
  fun b i => ((a.cost.mul (a.speed b i)).neg.add (hd b i)).mono fun _ => by cost_le

theorem slide_apply (d b i) {x} (hx : x ∈ w.slab.qSlab.dom) {k} :
    a.slide d b i k x = (origin - Frame.t x : 𝓡) * a.v b i k x + d b i k x := by
  simp only [slide, Pack.add_apply, Pack.neg_apply, a.cost.single.sole.mul_apply]
  change -(a.age 0 x * _) + _ = _
  rw [a.age_apply hx, ← neg_mul, ← map_neg, neg_sub]

theorem slide_start (hn : Challenge.goal = .narrow) (d b i) :
    Sync {Time.start} (a.slide d b i) (d b i) := by
  intro k x hx _ ht
  rw [a.slide_apply _ _ _ hx, show Frame.t x = Time.start from ht]
  simp [origin, hn]

theorem dt_slide (d b i) :
    dt (a.slide d b i) = -a.v b i + dt (d b i) := by
  simp only [slide, map_add, map_neg, pd_mul, a.dt_age, a.dt_v, one_mul, mul_zero, add_zero]

theorem dz_slide (d b i) :
    dz (a.slide d b i) = -(a.age * dz (a.v b i)) + dz (d b i) := by
  simp only [slide, map_add, map_neg, pd_mul, a.dz_age, zero_mul, zero_add]

theorem price_dz_slide {d} (hd : Each d Clock.offset) (b i) :
    Price (dz (a.slide d b i)) (fun _ => ‖P‖⁻¹ ^ 2) := by
  rw [dz_slide]
  exact ((a.cost.mul (a.slope b i)).neg.add (hd b i).dz).mono fun _ => by cost_le

end Basis

/-- Choice of lane retarded speeds, sufficiently close to reference. -/
structure Fleet (a : Basis w) where
  vc : w.slab.Vol
  wall : Retard (fun f : Packet w.slab => dt f + (U : 𝓒) • dz f)
  lane (b i) : Retard (fun f => dt f + vc b i * dz f)
  slip (b i) : Price (a.v b i - vc b i) Clock.slip

variable [KPop] [DPop] [PadPop]

structure Dyed (shift mask m : w.slab.Vol) : Prop where
  single_mask (b i) : Single (mask b i)
  single_m (b i) : Single (m b i)
  mask_apply (b i) {x} : x ∈ w.slab.qSlab.dom →
    mask b i 0 x =
      window b i x.2 (Frame.z x + cre (shift b i 0 x)) *
        (1 + dz (shift b i) 0 x)
  m_apply (b i) {x} : x ∈ w.slab.qSlab.dom →
    m b i 0 x = amplitude b i x.1.2 x.2 * mask b i 0 x

/-- Axial window loading on a trial. -/
structure Dye (a : Basis w) where
  mask : w.slab.Vol → w.slab.Vol
  m : w.slab.Vol → w.slab.Vol
  spec {d} : Each d Clock.offset → Dyed (a.slide d) (mask d) (m d)
  disc {d} : Disc d → (∀ t, ‖t‖ < 1 → Each (d t) Clock.offset) →
    Disc (fun t => m (d t))
  moment {d} : Each d Clock.offset → Moment (m d)

/-! ## Output -/

variable [Vacuum]

/-- Core of a trial sheet (rest data, label shift, fields made with the windows,
and the four bounds specifying membership in the trial box). -/
structure Primed (a : Basis w) (d : Sheet w.tile) : Prop where
  height : Price (d.iY - ExteriorPotential.half) Clock.height
  flux : Price d.iF Clock.flux
  vel (b i) : Price (d.u b i - d.v0 b i) Clock.vel
  offset : Each d.del Clock.offset
  v0_eq : d.v0 = a.v
  shift_eq : d.shift = a.slide d.del
  dye : Dyed d.shift d.masked d.m

structure Prices (a : Basis w) (d : Sheet w.tile) : Prop extends Primed a d where
  depth : Price (d.oY - ExteriorPotential.half) Clock.depth
  level (b i) : Price (d.Y b i - (2⁻¹ : 𝓒) • 1) Clock.depth
  outer : Price d.oF Clock.depth
  ip : Price d.ip Clock.pressure
  op : Price d.op Clock.pressure
  pressure : Each d.p Clock.pressure
  jump : Price d.jump Clock.jump

/-- Result on the solver slab. -/
structure Forged (a : Basis w) (d : Sheet w.tile) : Prop extends Prices a d, d.Geometry where
  kin : Sync live (dt d.iY + (U : 𝓒) • dz d.iY) (red d.iF)
  gap : Sync live (dt d.jump + (U : 𝓒) • dz d.jump)
    (ExteriorPotential.bern .outer d.oY d.oF - ExteriorPotential.bern .inner d.iY d.iF - d.G)
  axial (b i) : Sync live (d.D b i (d.u b i) + d.p b i + d.rr b i * dz (d.Y b i))
    (0 : w.slab.Qpkt)
  label (b i) : Sync live (d.D b i (d.shift b i)) (-d.u b i)
  start : Challenge.goal = .narrow → d.Start Time.start

section Helpers

omit [Layout] [KPop] [DPop] [PadPop] [Vacuum]

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Frame X] [Fabric X] {b : Tile X} {f : Packet b} {p : Clock → ℝ}

theorem Price.center (h : Price (f - (2⁻¹ : 𝓒) • 1) p) (hp : ∀ c, p c ≤ 1) :
    Price f (fun _ => 1) := by
  simpa only [sub_add_cancel] using (h.mono hp).add_same Price.one.half

theorem Price.double (h : Price (f - (2⁻¹ : 𝓒) • 1) p) : Price (2 * f - 1) p := by
  have ho : (1 : Packet b) = 2 * ((2⁻¹ : 𝓒) • 1) := by
    rw [← map_ofNat (algebraMap 𝓒 (Packet b)) 2, Algebra.smul_def, mul_one, ← map_mul,
      mul_inv_cancel₀ (by norm_num), map_one]
  rw [ho, ← mul_sub]
  exact (Price.two.mul h).mono fun _ => le_of_eq (one_mul _)

theorem Price.small (h : Price (f - (2⁻¹ : 𝓒) • 1) Clock.depth) :
    ‖2 * f - 1‖ < 1 :=
  lt_of_le_of_lt (h.double.norm (m := thin) fun _ _ => by cost_le) (by tfast)

theorem Price.valid {τ} {y : ExteriorPotential.Sheet τ}
    (h : Price (y - ExteriorPotential.half) p) (hp : ∀ c, p c ≤ thin) :
    ExteriorPotential.Valid y :=
  (h.norm fun _ _ => hp _).trans (by tfast)

end Helpers

variable {a : Basis w} {d : Sheet w.tile}

namespace Primed

omit [Vacuum]

variable (h : Primed a d)

include h

theorem v0 (b i) : Price (d.v0 b i) (fun _ => ‖P‖) :=
  h.v0_eq.symm ▸ a.speed b i

theorem shift (b i) : Price (d.shift b i) (fun c => c.r * ‖P‖) :=
  h.shift_eq.symm ▸ a.price_slide h.offset b i

theorem dz_shift (b i) : Price (dz (d.shift b i)) (fun _ => ‖P‖⁻¹ ^ 2) :=
  h.shift_eq.symm ▸ a.price_dz_slide h.offset b i

theorem dz_v0 (b i) : Price (dz (d.v0 b i)) Clock.vz :=
  h.v0_eq.symm ▸ a.slope b i

theorem dt_v0 (b i) : dt (d.v0 b i) = 0 :=
  h.v0_eq.symm ▸ a.dt_v b i

theorem u (b i) : Price (d.u b i) (fun _ => ‖P‖) := by
  rw [← sub_add_cancel (d.u b i) (d.v0 b i)]
  exact ((h.vel b i).add (h.v0 b i)).mono fun _ => by cost_le

theorem slow (b i) (hb : banked b i) : Price (d.u b i) (fun _ => 1) := by
  rw [← sub_add_cancel (d.u b i) (d.v0 b i)]
  exact ((h.vel b i).add (h.v0_eq.symm ▸ a.slow b i hb)).mono fun _ => by cost_le

theorem iY : Price d.iY (fun _ => 1) := h.height.center fun _ => by cost_le
theorem valid_i : ExteriorPotential.Valid d.iY := h.height.valid fun _ => by cost_le

theorem spec : d.Spec where
  v0_apply b i _ hx := by rw [h.v0_eq]; exact a.v_apply b i hx
  shift_apply b i _ hx := by rw [h.shift_eq, h.v0_eq]; exact a.slide_apply _ b i hx
  masked_apply := h.dye.mask_apply
  m_apply := h.dye.m_apply

end Primed

namespace Prices

omit [Vacuum]

theorem Y (h : Prices a d) (b i) : Price (d.Y b i) (fun _ => 1) :=
  (h.level b i).center fun _ => by cost_le

theorem oY (h : Prices a d) : Price d.oY (fun _ => 1) :=
  h.depth.center fun _ => by cost_le

theorem good (h : Prices a d) : d.Good where
  single_iY := h.iY.single
  single_oY := h.oY.single
  single_iF := h.flux.single
  single_oF := h.outer.single
  single_ip := h.ip.single
  single_op := h.op.single
  single_jump := h.jump.single
  single_Y b i := (h.Y b i).single
  single_p b i := (h.pressure b i).single
  single_u b i := (h.u b i).single
  single_m := h.dye.single_m
  single_del b i := (h.offset b i).single
  single_shift b i := (h.shift b i).single
  single_v0 b i := (h.v0 b i).single
  single_masked := h.dye.single_mask
  valid_iY := h.valid_i
  valid_oY := h.depth.valid fun _ => by cost_le
  norm_Y b i := (h.level b i).small

end Prices

/-! ## Trial and update -/

def gapSource (d : Sheet w.tile) :=
  ExteriorPotential.bern .outer d.oY d.oF - ExteriorPotential.bern .inner d.iY d.iF - d.G

variable (r : Fleet a)

def buildJump (d : Sheet w.tile) :=
  r.wall.go (total (d.m * d.W)) (gapSource d)

/-- All sheet ingredients: layer geometry and initial choices filled in from
the four trial fields per the chosen contracts, including construction of
pressure and jump. No evolution equations or vacuum jump equation yet. -/
structure Trial (d : Sheet w.tile) : Prop extends Primed a d where
  moment : Moment d.m
  oY_eq : d.oY = d.iY + d.N
  Y_eq : d.Y = liftV d.iY + column d.m
  oF_eq : d.oF = d.iF - (d.J - (U : 𝓒) • d.N)
  ip_eq : d.ip = ExteriorPotential.pressure .inner d.iY d.iF
  op_eq : d.op = ExteriorPotential.pressure .outer d.oY d.oF
  p_eq (b i) : d.p b i = liftV d.ip b i + red (column d.g b i)
  jump_eq : d.jump = buildJump r d

variable (w) in
abbrev State := Packet w.slab × Packet w.slab × w.slab.Vol × w.slab.Vol

variable (w) in
def trialBox : Set (State w) :=
  {x | Price x.1 Clock.height ∧ Price x.2.1 Clock.flux ∧
    Each x.2.2.1 Clock.vel ∧ Each x.2.2.2 Clock.offset}

def input (d : Sheet w.tile) : State w :=
  (d.iY - ExteriorPotential.half, d.iF, d.u - d.v0, d.del)

def impulse (d : Sheet w.tile) (b i) :=
  (liftV (ExteriorPotential.pot .inner d.iY d.iF) b i +
    dz (column (d.m * d.W) b i) - d.W b i * dz (d.Y b i))

def velocitySource (d : Sheet w.tile) (b i) :=
  -d.p b i - d.rr b i * dz (d.Y b i) -
    (d.u b i - r.vc b i) * dz (d.u b i - d.v0 b i) -
    d.u b i * dz (d.v0 b i)

def labelSource (d : Sheet w.tile) (b i) :=
  -(d.u b i - d.v0 b i) - (d.u b i - r.vc b i) * dz (d.del b i) +
    a.age * d.u b i * dz (d.v0 b i)

def fluxUpdate (d : Sheet w.tile) :=
  (2⁻¹ : 𝓒) •
    (red d.jump + (ExteriorPotential.pot .inner d.iY d.iF + 2 * d.iF) -
      ExteriorPotential.pot .outer d.oY d.oF)

/-- Fixed point iteration; the second component is the (instantaneous)
inner flux update used to enforce the jump relation. -/
def update (d : Sheet w.tile) : State w :=
  (r.wall.go 0 (red d.iF),
   fluxUpdate d,
   fun b i => (r.lane b i).go (impulse d b i) (velocitySource r d b i),
   fun b i => (r.lane b i).go 0 (labelSource r d b i))

variable (k : Dye a)

/-- Trial inputs → sheet, before updating. -/
def assemble (x : State w) : Sheet w.tile :=
  let iY := x.1 + ExteriorPotential.half
  let m := k.m x.2.2.2
  let u := x.2.2.1 + a.v
  let oY := iY + total m
  let iF := x.2.1
  let oF := iF - (total (m * u) - (U : 𝓒) • total m)
  -- Set up the geometry with placeholders for pressure and jump,
  -- then use it to compute those last two fields.
  let core : Sheet w.tile :=
    { iY, m, u, oY, iF, oF
      v0 := a.v
      del := x.2.2.2
      shift := a.slide x.2.2.2
      masked := k.mask x.2.2.2
      Y := liftV iY + column m
      ip := ExteriorPotential.pressure .inner iY iF
      op := ExteriorPotential.pressure .outer oY oF
      p := 0
      jump := 0 }
  { core with
    p := fun b i => liftV core.ip b i + red (column core.g b i)
    jump := buildJump r core }

theorem input_assemble (x : State w) : input (assemble r k x) = x := by
  change (x.1 + ExteriorPotential.half - ExteriorPotential.half,
    x.2.1, x.2.2.1 + a.v - a.v, x.2.2.2) = x
  rw [add_sub_cancel_right, add_sub_cancel_right]

theorem assemble_trial {x} (hx : x ∈ trialBox w) : Trial r (assemble r k x) := by
  have hi : input (assemble r k x) ∈ trialBox w := by rw [input_assemble]; exact hx
  exact
    { height := hi.1
      flux := hi.2.1
      vel := hi.2.2.1
      offset := hi.2.2.2
      v0_eq := rfl
      shift_eq := rfl
      dye := k.spec hx.2.2.2
      moment := k.moment hx.2.2.2
      oY_eq := rfl
      Y_eq := rfl
      oF_eq := rfl
      ip_eq := rfl
      op_eq := rfl
      p_eq _ _ := rfl
      jump_eq := rfl }

/-! ## Equations at a fixed point -/

omit [Challenge] [Layout] [KPop] [DPop] [PadPop] [Vacuum] in
private theorem changeResidual {s} {f g f' g' : w.slab.Qpkt}
    (h : Sync s f g) (e : f' - g' = f - g) : Sync s f' g' := by
  rw [sub_eq_iff_eq_add.mp e]
  simpa only [sub_self, zero_add] using (h.sub (.refl (f := g))).add (.refl (f := g'))

namespace Trial

variable {r} (hd : Trial r d) (fix : update r d = input d)

include fix

section
omit [KPop] [DPop] [PadPop]

private theorem vel_eq (b i) :
    (r.lane b i).go (impulse d b i) (velocitySource r d b i) = d.u b i - d.v0 b i :=
  congrArg (fun x => x.2.2.1 b i) fix

private theorem offset_eq (b i) :
    (r.lane b i).go 0 (labelSource r d b i) = d.del b i :=
  congrArg (fun x => x.2.2.2 b i) fix

private theorem red_jump :
    red d.jump = ExteriorPotential.pot .outer d.oY d.oF - ExteriorPotential.pot .inner d.iY d.iF := by
  have hf : fluxUpdate d = d.iF := congrArg (fun x => x.2.1) fix
  have hf' := congrArg (fun x => (2 : 𝓒) • x) hf
  dsimp only [fluxUpdate] at hf'
  rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul,
    Algebra.smul_def, map_ofNat] at hf'
  linear_combination (norm := abel) hf'

end

include hd

private theorem axial (b i) :
    Sync live (d.D b i (d.u b i) + d.p b i + d.rr b i * dz (d.Y b i)) (0 : w.slab.Qpkt) := by
  have h := (r.lane b i).eqn (impulse d b i) (velocitySource r d b i)
  rw [vel_eq fix] at h
  refine changeResidual h ?_
  simp only [Sheet.D, velocitySource, map_sub, hd.dt_v0]
  ring

private theorem label (b i) :
    Sync live (d.D b i (d.shift b i)) (-d.u b i) := by
  have h := (r.lane b i).eqn 0 (labelSource r d b i)
  rw [offset_eq fix] at h
  refine changeResidual h ?_
  simp only [Sheet.D, hd.shift_eq, a.dt_slide, a.dz_slide, labelSource, hd.v0_eq]
  ring

theorem forged (hp : Prices a d) : Forged a d := { hp, hd with
  red_jump := red_jump fix
  axial := hd.axial fix
  label := hd.label fix
  kin := by
    have e : r.wall.go 0 (red d.iF) = d.iY - ExteriorPotential.half := congrArg Prod.fst fix
    have h := r.wall.eqn 0 (red d.iF)
    have pd_half (v) : pd v (ExteriorPotential.half (τ := w.tile)) = 0 := by
      rw [ExteriorPotential.half, map_smul, pd_one, smul_zero]
    rwa [e, map_sub, map_sub, pd_half, pd_half, sub_zero, sub_zero] at h
  gap := by rw [hd.jump_eq]; exact r.wall.eqn _ _
  start hn := {
    shift b i := by
      rw [hd.shift_eq]
      refine (a.slide_start hn _ _ _).left ?_
      rw [← offset_eq fix]
      exact (r.lane b i).start hn _ _
    jump := by
      rw [hd.jump_eq]
      exact r.wall.start hn _ _
    impulse b i := by
      rw [← vel_eq fix]
      exact (r.lane b i).start hn _ _
  }
}

end Trial
end HarmonicTransfer.AxisymmetricTransport.Forge

end

end OAI.MathematicalPhysics.NavierStokes
