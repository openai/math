module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Moored
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClearDynamics
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Beam
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Bureau


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.StressInverse
open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Repinning.Fast StressInverse.Fast FastMatrix Matrix Matrix.Norms.Elementwise

/-!
## Trading modulo sold receipts

Sold = realizable with pose increments, ordinary commands and tiny
refunds. They form an additive subgroup. In assembling a transaction,
we can therefore do accounting directly modulo sold receipts. We say
a receipt is sold also when its image is zero in this quotient,
or after another additive map killing sold receipts (`Broker`).

Beacon waves are not part of this relation; we always allocate them
all at once, after the early reductions.
-/

namespace ProbeBudget
variable [Scale] [Params]

lemma Slow.sub {d : ProbeBudget} (c : d.Climate) {S T}
    (h : d.Slow S) (g : d.Slow T) : d.Slow (S - T) := by
  have deriv (p) (hp : p ∈ d.D) (v) :
      dirDerivWithin univ v (S - T) p = dirDerivWithin univ v S p - dirDerivWithin univ v T p :=
    have n := c.op.isOpen.mem_nhds hp
    ((h.loan.reg c.sheet).regAt n).cdr.dirDerivWithin_sub ((g.loan.reg c.sheet).regAt n).cdr v
  exact {
    loan := h.loan.sub_same g.loan
    paid := h.paid.sub_same g.paid
    dot := (h.dot.sub_same g.dot).congr fun _ hp => deriv _ hp.1 _
    inside := h.inside.sub g.inside
    symm p hp := (h.symm p hp).sub (g.symm p hp)
    trace p hp := by rw [Pi.sub_apply, Matrix.trace_sub, h.trace p hp, g.trace p hp, sub_zero]
    anchor e i := ((h.anchor e i).sub_same (g.anchor e i)).congr
      fun _ hp => deriv _ hp.1 _
  }

variable [HarmonicTransfer.Return.Baseline]

/-- An account in which sold receipts are invisible. -/
structure Broker (d : ProbeBudget) (G : Type) [AddCommGroup G] where
  world : d.World
  office : d.Office
  bonus : d.Bonus
  get : Receipt →+ G
  pose {x} : d.Money x 1 → get (d.ρ x) = 0
  refund {e} : d.Cost e d.tier.gain⁻¹ → get (d.σ e) = 0
  order {S} : d.Slow S → get (d.stress S) = 0

variable {d : ProbeBudget}

lemma Office.money0 (o : d.Office) : d.Money 0 1 := o.pose.mono o.pose.zero zero_le_one

lemma Office.tiny0 (o : d.Office) : d.Cost 0 d.tier.gain⁻¹ :=
  o.defect.mono o.defect.zero (inv_nonneg.mpr (Real.exp_pos _).le)

lemma World.sale_of_broker (w : d.World) (o : d.Office) (bonus : d.Bonus)
    (trade : ∀ {G : Type} [AddCommGroup G] (b : d.Broker G)
        {m}, d.Masked m → ∀ {i}, d.Cost i 1 →
      ∃ a, d.Fast a ∧ b.get (d.σ i) + b.get (d.stress (broadcast m a)) = 0) :
    d.Sale := by
  let c := w.toClimate
  let sold : Set Receipt := {r | ∃ x e S, d.Money x 1 ∧ d.Cost e d.tier.gain⁻¹ ∧
    d.Slow S ∧ d.ρ x = r + d.stress S - d.σ e}
  have pose {x} (hx : d.Money x 1) : d.ρ x ∈ sold :=
    ⟨_, _, _, hx, o.tiny0, d.slow_zero, by rw [o.stress_zero, o.σ_zero, add_zero, sub_zero]⟩
  let group := AddSubgroup.ofSub sold ⟨_, pose o.money0⟩ (by
    rintro r ⟨x, e, S, hx, he, hs, h⟩ u ⟨y, f, T, hy, hf, ht, g⟩
    refine ⟨_, _, _, o.pose.sub hx hy, o.defect.sub he hf, hs.sub c ht, ?_⟩
    rw [o.ρ_sub hx.valid hy.valid, o.σ_sub (o.spec he) (o.spec hf),
      o.stress_sub (hs.loan.reg c.sheet) (ht.loan.reg c.sheet), h, g]
    abel)
  let b : d.Broker (Receipt ⧸ group) := {
    world := w
    office := o
    bonus := bonus
    get := QuotientAddGroup.mk' group
    pose hx := (QuotientAddGroup.eq_zero_iff _).mpr (pose hx)
    refund he := (QuotientAddGroup.eq_zero_iff _).mpr
      ⟨_, _, _, o.money0, he, d.slow_zero, by rw [o.stress_zero, o.ρ_zero, add_zero, sub_self]⟩
    order hs := (QuotientAddGroup.eq_zero_iff _).mpr (group.neg_mem_iff.mp
      ⟨_, _, _, o.money0, o.tiny0, hs, by rw [o.ρ_zero, o.σ_zero, neg_add_cancel, sub_zero]⟩)
  }
  intro m hm i hi
  obtain ⟨a, ha, h⟩ := trade b hm hi
  rw [← map_add] at h
  obtain ⟨x, e, S, hx, he, hs, g⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
  exact ⟨x, e, S, a, hx, he, hs, ha, by rw [g, add_right_comm]⟩

namespace Broker

open AddMonoidHom

variable {G : Type} [AddCommGroup G] (b : d.Broker G)

/-! ## Columns of the account

Functionals on forces (via physical curl), circle coefficients,
and each port component separately. This keeps transactions simple
to write and combine: first sell whole columns where possible. -/

def raw (f : Vec) := b.get (d.raw f)

def rest := b.get.comp (inr _ _)
def pack := b.rest.comp (inr _ _)
def bill := b.pack.comp (inr _ _)
def duo := b.bill.comp (inr _ _)

def coeff := b.rest.comp (inl _ _)
def repin := b.pack.comp (inl _ _)
def inward := b.bill.comp (inl _ _)
def outward := b.duo.comp (inl _ _)
def clip := b.duo.comp (inr _ _)

/-- Circle receipt: coefficient and prestress. -/
def circle (X : 𝓡) := b.coeff X + b.get (d.stress (X • d.circleS))

omit [Scale] [Params] [HarmonicTransfer.Return.Baseline] in
private lemma get_pair {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M × N →+ G) (p) :
    f p = f.comp (inl _ _) p.1 + f.comp (inr _ _) p.2 := by
  change f p = f (p.1, 0) + f (0, p.2)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

lemma read (f X a) : b.get (d.read f X a) =
    b.raw f + (b.coeff X + (b.repin a.r + b.bill a.2)) := by
  refine (get_pair _ _).trans (congrArg (_ + ·) ?_)
  refine (get_pair _ _).trans (congrArg (_ + ·) ?_)
  exact get_pair _ _

lemma split (q) :
    b.bill q = b.inward q.1 + (b.outward q.2.1 + b.clip q.2.2) := by
  refine (get_pair _ _).trans (congrArg (_ + ·) ?_)
  exact get_pair _ _

lemma circle_zero : b.circle 0 = 0 := by
  rw [circle, map_zero, zero_smul, b.office.stress_zero, map_zero, add_zero]

lemma raw_zero : b.raw 0 = 0 := by rw [raw, b.office.raw_zero, map_zero]

variable {f g : Vec}

lemma raw_congr (h : EqOn f g d.D) : b.raw f = b.raw g :=
  congrArg b.get (b.office.raw_congr h)

lemma raw_curl (h : EqOn (MovingDomain.curlY d.Y f) (MovingDomain.curlY d.Y g) d.D) :
    b.raw f = b.raw g :=
  congrArg b.get (Prod.ext (indicator_congr h) rfl)

lemma raw_add (hf : RegularOn f d.D) (hg : RegularOn g d.D) :
    b.raw (f + g) = b.raw f + b.raw g := by
  unfold raw; rw [b.office.raw_add hf hg, map_add]

lemma raw_sub (hf : RegularOn f d.D) (hg : RegularOn g d.D) :
    b.raw (f - g) = b.raw f - b.raw g := by
  unfold raw; rw [b.office.raw_sub hf hg, map_sub]

lemma rough {E} (h : d.Rough E 0 d.tier.gain⁻¹) :
    b.get (d.stress E) = 0 := by
  have z := b.office.tiny0
  have k := b.refund (e := (0, E, 0, 0, 0)) ⟨z.raw, h, z.body, z.fee⟩
  change b.get (d.raw 0 + d.stress (E + (0 : 𝓡) • d.circleS) + d.stress 0) = 0 at k
  rwa [b.office.raw_zero, zero_add, zero_smul, add_zero, b.office.stress_zero, add_zero] at k

end Broker
end ProbeBudget

/-!
## Knock/readout tariffs

Negative price implies an exposure reservoir (Piola); physical flux
is cheap. Apply both on the cavity collar (commutator estimate) and
with taper on the actual reader slot.
-/

namespace ProbeBudget

variable [Scale] [Params] {d : ProbeBudget}

open Repinning

lemma screen_L (d : ProbeBudget) : (screen d.clock d.D).Sub d.L :=
  ⟨Subset.rfl, fun {_} _ _ hv => Or.inl hv⟩

variable [HarmonicTransfer.FarApart] {δ : Prop} {J : Set ST} {C : ℝ} {m : Vec}

lemma Negative.reserve (h : d.Negative δ J C m) (c : d.Climate) :
    Source d.D d.K m ∧ ∃ n r,
      Reservoir d.clock d.D d.K d.Y m n r (d.tier.G ^ 2 * C) ∧
      (δ → Reserve d.clock d.D d.K d.Y m n r (d.tier.G ^ 2 * C)) := by
  obtain ⟨n, Q, hn, hQ, _, hi, he⟩ := h.physical c
  let r := fun p => Q p * (MovingDomain.frame d.Y p)⁻¹ᵀ
  have hr := hQ.loan.reg c.sheet
  have hf : Sent δ d.L (flux d.Y r) (d.tier.G ^ 2 * C) := hQ.congr c.op.isOpen fun p hp => by
    rw [flux]
    dsimp only [r]
    rw [mul_assoc, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (c.move.det _ hp)), Matrix.transpose_one,
      mul_one]
  have res : Reservoir d.clock d.D d.K d.Y m n r (d.tier.G ^ 2 * C) := {
    reg := hr.matMul c.move.reg_inv.transpose
    inside := fun p hp he => by_contra fun hK => he (by
      dsimp only [r]
      rw [hi.eq_zero hp (fun hk => hK hk.1), zero_mul])
    eqn := fun p hp => by
      rw [he p hp, Pi.add_apply]
      congr 1
      exact (funext fun i => (c.move.place p.1).sdiv_pull
        (hr.regAt (c.op.isOpen.mem_nhds hp)).freeze hp i).symm
    low := hn.loan.restrict d.screen_L
    flux := hf.loan.restrict d.screen_L
  }
  have hs := h.ship c
  exact ⟨⟨hs.reg c, hs.inside⟩, n, r, res, fun g =>
    ⟨res, (hn.post g).one_dot.restrict d.screen_L, (hf.post g).one_dot.restrict d.screen_L⟩⟩

section

open Ports

/-- Readback times with empty cavity. -/
abbrev lens (d : ProbeBudget) := d.clock.restrict exposure

lemma Timing.exposed_done (h : d.Timing) {t} (ht : t ∈ exposure) : d.done ≤ t :=
  h.done_le.trans ((by norm_num : (0.5 : 𝓡) ≤ 0.99).trans (ExposureLaw.later ht).le)

lemma Timing.exposed_late (h : d.Timing) : exposure ⊆ d.late :=
  fun _ ht => late_upper (h.exposed_done ht) done_late

lemma Timing.exposed (h : d.Timing) : exposure ⊆ d.days :=
  fun _ ht => ⟨h.final _ h.done_mem _ ht.1 (h.exposed_done ht), late_active (h.exposed_late ht)⟩

lemma Climate.lens_ok (c : d.Climate) : d.lens.OK := c.clock.restrict ExposureLaw.region
  (fun _ ht => (c.timing.exposed ht).1) fun {t} _ ht hs =>
    ExposureLaw.nearby ht (hs.trans_lt (by rw [mul_comm]; exact c.timing.dial.span_sharp t))

end

section
omit [HarmonicTransfer.FarApart]

lemma Climate.beam (c : d.Climate) (m t) :
    beam .leray d.D d.Y m t =
      NearlyInternal.cLeray (MovingDomain.put (MovingDomain.fibre d.D t)
        (MovingDomain.freeze d.Y t) (MovingDomain.freeze m t)) :=
  congrArg NearlyInternal.cLeray ((c.move.place t).denPush_eq (f := MovingDomain.freeze m t))

lemma Climate.knock (c : d.Climate) (m) : knock d.D d.Y m = d.ping m :=
  funext fun t => congrArg (receive t) (c.beam m t)

lemma Climate.brisk (c : d.Climate) (I) :
    Brisk (d.clock.restrict I) (d.D ∩ Prod.fst ⁻¹' I) d.Y d.tier.G := by
  have h : (screen (d.clock.restrict I) (d.D ∩ Prod.fst ⁻¹' I)).Sub d.L :=
    ⟨inter_subset_left, fun {_} _ _ hv => Or.inl hv⟩
  exact ⟨c.belt.accel.restrict h, c.belt.grad.restrict h, c.belt.dotGrad.restrict h⟩

end

variable [HarmonicTransfer.Return.Baseline]

namespace World

variable (w : d.World)
include w

lemma spot : Spot d.clock d.D d.K d.Y d.tier.G where
  travel := w.move.toTravel
  inlage := w.layout.inlage
  clock := w.clock
  dom := w.timing.hours
  same h hs := w.ok.mem h (w.ok.same_time h hs)
  geo := by ratify d.tier []
  width _ ht := by ratify d.tier [w.span ht]
  labels _ hp := (w.look.label _ hp).trans (by ratify d.tier [])
  speed := w.belt.velocity.restrict d.screen_L

omit [HarmonicTransfer.FarApart] in
lemma shutter : Shutter d.dial d.U d.fade d.tier.G where
  hist := w.look.hist
  active _ ht ne := w.timing.final _ w.timing.start _ ht
    (le_of_not_gt fun h => ne (w.look.mute _ ht h))
  mute := fun _ ht he => w.look.mute _ ht (he.trans_lt
    ((by norm_num [Ports.startup] : Ports.startup < 0.2).trans_le
      (w.timing.lateStart _ w.timing.start)))

omit [HarmonicTransfer.FarApart] in
lemma hollow : Hollow d.D d.Y Ports.exposure := by
  rintro ⟨t, x⟩ h ht
  have k := w.look.clear t ht x (w.label h)
  rw [Moments.position, norm_smul, norm_inv] at k
  rcases (norm_nonneg (HarmonicTransfer.Slot.rStar)).eq_or_lt with he | he
  · exact he.symm.le.trans (norm_nonneg _)
  · simpa only [mul_one] using (le_inv_mul_iff₀ he).mp k

lemma rates [Exposures] :
    ExposureRates d.clock d.D d.K d.Y d.tier.G d.dial .leray d.fade d.tier.G :=
  Exposures.rates w.timing.dial w.spot w.look.safe _ w.shutter

lemma cavity [Exposures] :
    CavityRates d.clock d.D d.K d.Y d.tier.G Ports.exposure :=
  Exposures.cavity w.spot (fun _ ht => (w.timing.exposed ht).1) w.lens_ok w.hollow

end World

/-- Full emission of momentum m. -/
def exportWind (d : ProbeBudget) (m : Vec) := expose .leray d.D d.Y m d.fade

/-- Bridge emission of an impulse (two histories + diagnostic clip). -/
def charge (d : ProbeBudget) (m : Vec) := emit (d.exportWind m)

omit [HarmonicTransfer.FarApart] in
lemma World.export_zero [NearlyInternal.ColKernelTheory] (w : d.World) {t}
    (he : ∀ x ∈ MovingDomain.fibre d.D t, m (t, x) = 0) : d.exportWind m t = 0 := by
  rw [exportWind, expose, beam_zero_at w.move.toTravel he, smul_zero]

lemma World.charge_in (w : d.World) (m) :
    (d.charge m).1 =
      Ports.hours.indicator (fun t => d.ping m (HarmonicTransfer.Slot.phi t)) := by
  refine indicator_congr fun t ht => ?_
  have hs := w.timing.exposed (Ports.ExposureLaw.phi ⟨_, ht, rfl⟩)
  dsimp only [exportWind, expose]
  rw [w.look.full _ hs, one_smul, w.beam]
  rfl

variable [Exposures]

lemma Negative.exposed (w : d.World) (h : d.Negative True J C m) :
    Exposed d.dial (d.exportWind m)
      (tariff d.tier.G * d.tier.G * (d.tier.G ^ 2 * C)) := by
  obtain ⟨src, _, _, _, r⟩ := h.reserve w.toClimate
  exact w.rates.reserve src (r trivial)

lemma Negative.ping (w : d.World) (h : d.Negative δ J C m) :
    MovingDomain.LineExtensionBound d.lens (d.ping m) (tariff d.tier.G * (d.tier.G ^ 2 * C)) := by
  obtain ⟨src, _, _, r, _⟩ := h.reserve w.toClimate
  rw [← w.knock]
  exact w.cavity.weak src r

lemma Negative.ping_pathExtensionBound (w : d.World) (h : d.Negative True J C m) :
    MovingDomain.PathExtensionBound d.lens (d.ping m) (tariff d.tier.G * (d.tier.G ^ 2 * C)) := by
  obtain ⟨src, _, _, _, r⟩ := h.reserve w.toClimate
  rw [← w.knock]
  exact w.cavity.history src (r trivial)

lemma Negative.ping_comm (w : d.World) (h : d.Negative True J C m) :
    MovingDomain.PathExtensionBound d.lens (deriv (d.ping m) - d.ping (MovingDomain.dot m))
      (tariff d.tier.G * (d.tier.G ^ 2 * C)) := by
  obtain ⟨src, _, _, _, r⟩ := h.reserve w.toClimate
  rw [← w.knock, ← w.knock]
  exact w.cavity.comm src (r trivial) (w.brisk _)

end ProbeBudget

/-!
## One pose's accounting

We use poses of two types separately: pack-only with pure incident
velocity (so the raw force is minus skew times the incidence), and
a compact momentum change, possibly bundled with circle velocity.
In either case the momentum law gives a Delta. Then it is just a
matter of computing receipts.
-/

namespace ProbeBudget

open Repinning

variable [Scale]

/-- Vorticity coupling Bv. -/
def turn (d : ProbeBudget) (v : Vec) (p : ST) := d.B p *ᵥ v p

/-- Delivered force of a compact momentum m. -/
def gives (d : ProbeBudget) (m : Vec) := MovingDomain.haul d.Y m - d.turn (d.light m)

variable {d : ProbeBudget}

lemma turn_swirl (v p) : MovingDomain.swirlDrive d.Y v p = d.turn v p :=
  d.swirl_B v p

variable [Params] {v m : Vec}

section
variable [NearlyInternal.ColKernelTheory]

lemma Climate.momentum (c : d.Climate) (h : Source d.D d.K m) :
    VorticityClearance.Generates d.D d.K d.Y (d.light m) 0 (d.gives m) m :=
  VorticityClearance.Dynamics.generate c.move c.layout.inlage c.layout.complement h.reg h.inside
    (fun _ _ => by rw [Pi.add_apply, turn_swirl, gives, Pi.sub_apply, sub_add_cancel])
    (by rw [add_zero, c.pull_light]; exact eqOn_refl _ _)
    ⟨.const _, fun _ _ => MovingDomain.divY_const 0, fun _ _ => MovingDomain.curlY_const 0⟩

lemma Climate.passive (c : d.Climate) (h : VorticityClearance.Allowed d.D d.Y v) :
    VorticityClearance.Generates d.D d.K d.Y v v (-d.turn v) 0 :=
  VorticityClearance.Dynamics.generate c.move c.layout.inlage c.layout.complement (.const _) .zero
    (fun _ _ => by
      rw [Pi.add_apply, turn_swirl, Pi.neg_apply, neg_add_cancel, MovingDomain.haul, Pi.zero_apply,
        Matrix.mulVec_zero, add_zero]
      exact dirDerivWithin_const _ _)
    (by rw [Repinning.light_zero c.move, zero_add]; exact eqOn_refl _ _) h

end

variable [HarmonicTransfer.Return.Baseline] {X : 𝓡}

/-- Pack-only expense. -/
abbrev dues (d : ProbeBudget) (a : Pack) :=
  Fee d.dial a d.tier.repin d.tier.issue d.tier.diagnose

lemma Money.dues {x} (h : d.Money x 1) : d.dues x.b := by simpa only [mul_one] using h.fee

namespace Broker

variable {G : Type} [AddCommGroup G] (b : d.Broker G)
include b

lemma circle_speed [HarmonicTransfer.FarApart] (h : d.Alpha X 1) : d.Speed (X • d.circleV) 1 := by
  by_cases e : d.tier = .E
  · obtain ⟨_, _, _, _, c⟩ := b.world.circle e
    exact ⟨((LineExtensionBound.const _ X).smul c.loan).mono (by ratify e [h.size]),
      b.world.starry (by rw [e]; decide)⟩
  · rw [h.zero e, zero_smul]
    exact b.office.money0.speed

variable [NearlyInternal.ColKernelTheory] [HarmonicTransfer.FarApart]

/-- Accounting for a generating impulse + incidence + circle pose. -/
lemma transport {a u f}
    (gen : VorticityClearance.Generates d.D d.K d.Y v (d.incident a) f m)
    (starts : MovingDomain.Starts d.D d.Y (v + X • d.circleV) d.launch (vertical u))
    (pin : Pin d.dial a)
    (speed : d.Speed v 1) (height : d.Height u 1) (alpha : d.Alpha X 1)
    (dues : d.dues a) :
    b.raw f + b.circle X + (b.repin a.r + b.bill (request a)) = b.bill (d.charge m) := by
  -- Valid pose: add circle motion and prestress.
  have cir := (Bureau.spin b.world).2
  have delta : MovingDomain.Delta d.D d.K d.Y (v + X • d.circleV) (d.incident a + X • (0 : Vec))
      (f + X • (-MovingDomain.sdivY d.Y d.circleS)) := gen.delta.add (cir.smul X)
  rw [smul_zero, add_zero] at delta
  have money : d.Money (v + X • d.circleV, u, X, a) 1 :=
    ⟨⟨delta.toCurrent, starts, pin⟩, b.office.speed.add speed (b.circle_speed alpha),
      height, alpha, by simpa only [mul_one]⟩

  -- Emission sees neither circle nor incidence.
  have light : emit (d.selfField (v + X • d.circleV, u, X, a)) = d.charge m := by
    refine congrArg emit (show d.selfField _ = d.exportWind m from ?_)
    funext t y
    change d.fade t • MovingDomain.glow _ _ (v + X • d.circleV - X • d.circleV) _ = _
    rw [add_sub_cancel_right, gen.glow]
    rfl

  -- Receipt is sold; identify recoil in it by the Delta equation.
  have h := b.pose money
  rw [ρ, light, b.read] at h
  change b.raw (MovingDomain.recoil _ (v + X • d.circleV)) +
    (b.coeff X + (b.repin a.r + b.bill (request a - _))) = 0 at h
  have e : b.raw (X • (-MovingDomain.sdivY d.Y d.circleS)) = b.get (d.stress (X • d.circleS)) := by
    rw [raw, b.office.raw_smul X cir.reg_force, b.office.stress_smul X b.office.circle]; rfl
  have cr : RegularOn (X • (-MovingDomain.sdivY d.Y d.circleS)) d.D := (cir.smul X).reg_force
  rw [b.raw_curl (fun _ hp => delta.eqn _ hp),
    b.raw_add gen.delta.reg_force cr, e, map_sub] at h
  rw [circle, ← sub_eq_zero, ← h]
  abel

lemma incident_pose [HarmFrame] {a}
    (cost : d.dues a) (pin : Pin d.dial a)
    (speed : d.Speed (d.incident a) 1)
    (allowed : VorticityClearance.Allowed d.D d.Y (d.incident a)) :
    b.raw (-d.turn (d.incident a)) + (b.repin a.r + b.bill (request a)) = 0 := by
  have gen := b.world.passive allowed
  have starts : MovingDomain.Starts d.D d.Y
    (d.incident a + (0 : 𝓡) • d.circleV) d.launch (vertical 0) := by
    have he : vertical 0 = MovingDomain.freeze (MovingDomain.oneForm d.Y 0) d.launch := by
      rw [vertical_zero]
      exact funext fun x => (Matrix.mulVec_zero (MovingDomain.frame d.Y (d.launch, x))ᵀ).symm
    rw [zero_smul, add_zero, he]
    exact gen.start _
  have z : d.charge 0 = 0 := by
    rw [charge, exportWind, expose_zero b.world.move.toTravel (eqOn_refl _ _), emit_zero]
  have h := b.office.money0
  have k := b.transport gen starts pin speed h.height h.alpha cost
  rwa [b.circle_zero, add_zero, z, map_zero] at k

lemma impulse_pose [VJet.ColFunctions]
    (alpha : d.Alpha X 1) (starts : d.Floats X m) (hm : Source d.D d.K m)
    (speed : d.Speed (d.light m) 1) :
    b.raw (d.gives m) + b.circle X = b.bill (d.charge m) := by
  obtain ⟨u, height, start⟩ := starts
  have gen : VorticityClearance.Generates d.D d.K d.Y (d.light m) (d.incident 0) (d.gives m) m := by
    unfold incident
    rw [Pack.incident_zero]
    exact b.world.momentum hm
  have h := b.transport gen start Pin.zero speed height alpha b.office.money0.dues
  rwa [Pack.r_zero, request_zero, map_zero, map_zero, add_zero, add_zero] at h

end Broker
end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
