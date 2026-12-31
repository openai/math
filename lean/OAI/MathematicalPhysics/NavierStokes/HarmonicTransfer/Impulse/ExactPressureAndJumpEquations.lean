module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.AlgebraOfSheetMotion

/-! # Exact pressure and jump equations -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
open Analysis.AsymptoticField FiberEquations

/-!
## Exact equations

Verify equivalence in fixed layer coordinates of

* the full Chronicle with actual velocity given by the ansatz;
* our solver's rate equations `Rates`, accompanied by certain
  constraints `Constraints` (kinematic and algebraic), and the
  prescription of the pressure.

The vacuum identities used are separated out in `Desk`.

Both directions matter. In order to form *changes* in the dynamics
we need the baseline rates themselves to satisfy our update equations.
The baseline merely provides a Chronicle in its raw form with the full
pressure.
-/

section

variable [Scale] {s : Setup}

namespace Scene

variable (z : Scene s)

def chi := s.c.evalL s.p z.h (s.c.dt z.inc.φ)

/-- Same, evaluated on the rims. -/
def chiEdge (i : Side) := s.c.eval (z.height i) (s.c.dt z.inc.φ)

/-- Gradient of that derivative in physical space. -/
def grad := z.inc.v.via (fun f => s.c.evalL s.p z.h (s.c.dt f))

/-- Normal flux per R at zero height, for the induced vacuum fields. -/
def N (i : Side) := s.ri * s.c.N s.w (z.air i).v

/-- The two flux identities *after* cancelling incident. -/
structure Flux : Prop where
  layer : s.layer.perp z.b = z.aim
  jump : z.N .outer - z.N .inner = s.base.div z.lx z.la

/-- Vacuum identities required for a scene. -/
structure Desk : Prop where
  dt_inc (f) : s.p.dtL (s.c.evalL s.p z.h f) =
    s.c.evalL s.p z.h (s.c.dt f) + s.p.dtL z.h * s.c.evalL s.p z.h (s.c.dh f)
  chi_join : z.Vol → s.p.Joins s.p.dom (z.chiEdge .inner) z.chi (z.chiEdge .outer)
  chi_pressure : s.p.Pressure s.p.dom s.w z.h z.grad (-z.chi)
  bern (i) : z.pEdge i = s.p.bern s.w (z.height i)
    (s.c.eval (z.height i) (z.full i).φ) (z.edge i)
  leadX : s.p.dx (s.p.dt (z.ref .inner)) = s.base.tan z.lead
  leadA : s.base.da' (s.p.dt (z.ref .inner)) = z.lead.a
  flux : z.Vol → (z.Balanced ↔ z.Flux)

/-- Transport of thread direction coordinates. -/
structure Carried : Prop where
  wx : s.p.dtL z.wx = z.rateWx
  wa : s.p.dtL z.wa = z.rateWa
  wq : s.p.dtL z.wq = z.rateWq

/-- The rate equations exact, including for j but not mentioning
derivatives of L. -/
structure Rates : Prop extends z.Moves, z.Carried where
  k : s.p.dtL z.k = z.rateK
  b : z.b.via s.p.dtL = z.rateB
  j : s.p.dt z.j = z.rateJ

/-- Additional constraints to recover after updating on time derivatives. -/
structure Constraints : Prop extends z.Volume, z.Flux where
  length : z.tangent.square * z.k ^ 2 = 1

/-- Tangential law in reduced pressure. -/
structure Tangential : Prop where
  tan : s.layer.tan (z.b.via s.p.dtL) = z.rateTan
  ang : s.p.dtL z.b.a = z.rateAng

/-- Rim pressures determined by Bernoulli; layer pressure by primitive. -/
structure Pressures (f : s.L) (i o : s.B) : Prop where
  layer : f = z.pressure
  inner : i = z.pEdge .inner
  outer : o = z.pEdge .outer

/-- Candidate story with pressures to be recovered. -/
def draft (f : s.L) (i o : s.B) : Story s.B s.L :=
  .mk (.mk z.vx z.spin z.drift z.film.m z.h f) z.thread (.mk z.hi i) (.mk z.ho o)

/-- Chronicle equations and velocity identification. -/
structure Chronicles (q : Story s.B s.L) : Prop where
  laws : s.p.Laws s.p.dom s.w z.weight q
  vel : s.p.velocity s.w q.film = z.u
  traces (i : Side) : s.c.Traces s.p s.p.dom s.w (q.rim i) (z.full i)

structure Back (f : s.L) (i o : s.B) : Prop where
  press : s.p.Pressure s.p.dom s.w z.h (z.acc + z.grad) f
  join : s.p.Joins s.p.dom i f o
  inner : i = z.pEdge .inner
  outer : o = z.pEdge .outer

variable [s.Rail]

lemma velocity_rate (h : z.Flux) :
    z.b.via s.p.dtL = z.rateB ↔ z.Tangential := by
  unfold rateB
  rw [s.layer_right.frame]
  refine ⟨fun ⟨x, a, _⟩ => ⟨x, a⟩, fun ht => ⟨ht.tan, ht.ang, ?_⟩⟩
  exact (s.layer_right.perp_dt _).symm.trans (congrArg _ h.layer)

def debt := z.tangent.square * z.k ^ 2 - 1

omit [s.Rail] in
lemma twice_rateK : 2 * z.rateK = -(z.k * z.kCoeff) := by
  rw [rateK, neg_smul, mul_neg, two_mul, ← add_smul,
    show (2⁻¹ : 𝓒) + 2⁻¹ = 1 from by rw [← two_mul, mul_inv_cancel₀]; norm_num, one_smul]

lemma dt_debt (hk : s.p.dtL z.k = z.rateK) :
    s.p.dtL z.debt = -(z.debt * z.kCoeff) := by
  have he := z.twice_rateK
  rw [debt, map_sub, Page.dtL_one, Page.dtL_mul, sq, Page.dtL_mul, hk]
  unfold kCoeff at *
  linear_combination z.tangent.square * z.k * he

lemma k_rate (hn : z.tangent.square * z.k ^ 2 = 1) :
    s.p.dtL z.k = z.rateK := by
  have hd := congrArg (fun f => s.p.dtL f) hn
  change s.p.dtL _ = s.p.dtL _ at hd
  rw [Page.dtL_one, Page.dtL_mul, sq, Page.dtL_mul] at hd
  have he : 2 * s.p.dtL z.k = 2 * z.rateK := by
    rw [z.twice_rateK]
    unfold kCoeff
    linear_combination z.k * hd - 2 * s.p.dtL z.k * hn
  have hu : IsUnit (2 : s.L) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : 𝓒) ≠ 0)).map (algebraMap 𝓒 s.L)
  exact hu.mul_right_inj.mp he

lemma tangent_eq :
    z.tangent = (s.p.tangent s.w z.h z.thread).via (s.layer.ri * ·) := by
  have comp {f e n} (dx : s.p.dxL f = e + s.p.dxL z.h * n)
      (da : s.p.daL f = s.p.daL z.h * n)
      (dq : s.p.dq f = s.p.dq z.h * n) :
      s.layer.ri * (z.wx * e + n * z.along z.h) = s.layer.ri * z.along f := by
    rw [along, along, dx, da, dq]
    ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact comp (s.layer_right.dx_r z.h) (s.layer_right.da_r z.h) (s.p.dq_r s.w z.h)
  · exact comp (s.layer_right.dx_z z.h) (s.layer_right.da_z z.h) (s.p.dq_z s.w z.h)
  · change s.layer.c z.h * z.wa = s.layer.ri * (s.layer.w.r z.h * z.wa)
    rw [s.layer_right.c_eq, mul_assoc]

lemma direction_eq : z.direction = s.p.direction s.w z.h z.thread := by
  rw [direction, tangent_eq, Page.direction]
  have h (f) : z.k * (s.layer.ri * f) = z.thread.k * f := by
    change _ = s.layer.ri * z.k * _
    ring
  exact Prod.ext (h _) (Prod.ext (h _) (h _))

lemma force_eq : z.force = s.p.tension s.w z.weight z.h z.thread := by
  rw [force, z.direction_eq]
  rfl

omit [s.Rail] in
lemma D_eq (f) : s.p.D z.film f = s.p.dtL f + z.adv f := by
  rw [Page.D, add_assoc, add_assoc, adv, add_assoc (_ * _)]; rfl

lemma strung_iff :
    s.p.Strung s.p.dom s.w z.film z.thread ↔ z.Carried ∧ z.tangent.square * z.k ^ 2 = 1 := by
  have iff' (f g) :
      s.p.Layer s.p.dom (s.p.D z.film f) g ↔ s.p.dtL f = g - z.adv f := by
    rw [eq_sub_iff_add_eq, D_eq]
    exact ⟨s.p.extL, fun h => .of_eq h⟩
  have e : z.tangent.square * z.k ^ 2 =
      (s.p.tangent s.w z.h z.thread).square * (s.layer.ri * z.k) ^ 2 := by
    rw [tangent_eq]
    simp only [Trip.square, Trip.r, Trip.z, Trip.a]
    ring
  rw [e]
  exact ⟨fun h => ⟨⟨(iff' ..).mp h.wx, (iff' ..).mp h.wa, (iff' ..).mp h.wq⟩,
      s.p.extL h.norm⟩,
    fun ⟨c, h⟩ => ⟨(iff' ..).mpr c.wx, (iff' ..).mpr c.wa, (iff' ..).mpr c.wq, .of_eq h⟩⟩

lemma acc_eq (d : z.Desk) (hv : s.p.velocity s.w z.film = z.u) :
    s.p.accel s.w z.film - s.p.tension s.w z.weight z.h z.thread = z.acc + z.grad := by
  rw [← force_eq, Page.accel, hv]
  have E : z.u.via s.p.dtL = z.b.via s.p.dtL + (z.grad + z.change) := by
    simp only [u, Trip.via, Trip.r, Trip.z, Trip.a, Prod.fst_add, Prod.snd_add, map_add,
      d.dt_inc]
    rfl
  let l : Trip s.L := (z.adv z.u.r - z.u.a * z.spin, z.adv z.u.z,
    z.adv z.u.a + z.u.r * z.spin)
  rw [z.D_eq, z.D_eq, z.D_eq, add_sub_assoc, add_assoc (s.p.dtL _)]
  change z.u.via s.p.dtL + l - z.force =
    z.b.via s.p.dtL + (z.change + l - z.force) + z.grad
  rw [E]
  abel

lemma draft_acc (d : z.Desk) (f i o)
    (hv : s.p.velocity s.w z.film = z.u) :
    s.p.accel s.w (z.draft f i o).film -
      s.p.tension s.w z.weight (z.draft f i o).film.h (z.draft f i o).thread =
      z.acc + z.grad :=
  z.acc_eq d hv

lemma chronicles_iff (d : z.Desk) (f i o) :
    z.Chronicles (z.draft f i o) ↔
      z.Kin ∧ s.p.Strung s.p.dom s.w z.film z.thread ∧ z.Back f i o := by
  constructor
  · intro h
    let m := h.laws.mech
    have hp := m.momentum
    rw [z.draft_acc d f i o h.vel] at hp
    exact ⟨⟨⟨m.height, m.vol⟩, m.mass, h.vel, (h.traces .inner).kin, (h.traces .outer).kin⟩,
      -- Strung depends on film in an index
      ⟨h.laws.strung.wx, h.laws.strung.wa, h.laws.strung.wq, h.laws.strung.norm⟩,
      hp, m.pressure,
      (s.p.extB (h.traces .inner).pressure).trans (d.bern .inner).symm,
      (s.p.extB (h.traces .outer).pressure).trans (d.bern .outer).symm⟩
  · rintro ⟨k, t, b⟩
    refine ⟨⟨⟨s.round, k.height, b.join, k.vol, k.mass, ?_⟩,
      ⟨t.wx, t.wa, t.wq, t.norm⟩⟩,
      k.vel, ?_⟩
    · rw [z.draft_acc d f i o k.vel]
      exact b.press
    · rintro (_ | _)
      · exact ⟨.of_eq (b.inner.trans (d.bern .inner)), k.inner⟩
      · exact ⟨.of_eq (b.outer.trans (d.bern .outer)), k.outer⟩

/-- Three residuals in the pressure gradient. -/
def xRes (a : Trip s.L) (f : s.L) :=
  s.p.dxL f + s.p.dxL (s.p.r s.w z.h) * a.r + s.p.dxL (s.p.z s.w z.h) * a.z

def aRes (a : Trip s.L) (f : s.L) :=
  s.p.daL f + s.p.daL (s.p.r s.w z.h) * a.r + s.p.daL (s.p.z s.w z.h) * a.z +
    s.p.r s.w z.h * a.a

def qRes (a : Trip s.L) (f : s.L) :=
  s.p.dq f + s.p.dq (s.p.r s.w z.h) * a.r + s.p.dq (s.p.z s.w z.h) * a.z

lemma residuals (a f) :
    s.p.Pressure s.p.dom s.w z.h a f ↔
      z.xRes a f = 0 ∧ z.aRes a f = 0 ∧ z.qRes a f = 0 :=
  ⟨fun h => ⟨s.p.extL h.axial, s.p.extL h.angular, s.p.extL h.strip⟩,
    fun ⟨x, a, q⟩ => ⟨.of_eq x, .of_eq a, .of_eq q⟩⟩

lemma press_iff (d : z.Desk) (f) :
    s.p.Pressure s.p.dom s.w z.h (z.acc + z.grad) f ↔
      z.xRes z.acc (f + z.chi) = 0 ∧
      z.aRes z.acc (f + z.chi) = 0 ∧
      z.qRes z.acc (f + z.chi) = 0 := by
  obtain ⟨h1, h2, h3⟩ := (z.residuals ..).mp d.chi_pressure
  rw [z.residuals]
  -- Entrywise: by linearity the chi identity says the
  -- residual is unchanged.
  have same {x y : s.L} : x = y → (x = 0 ↔ y = 0) := by rintro rfl; rfl
  simp only [xRes, aRes, qRes, map_add, map_neg, Trip.r, Trip.z, Trip.a, Prod.fst_add,
    Prod.snd_add] at h1 h2 h3 ⊢
  refine and_congr (same ?_) (and_congr (same ?_) (same ?_))
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3

/-- Vertical pressure law: integrate the residual in the stack.
Both boundary pressures are prescribed by Bernoulli; matching
at the outside gives the rate equation for j. -/
lemma vertical (d : z.Desk) (hz : z.Small) (hv : z.Vol) (f) :
    (s.p.Joins s.p.dom (z.pEdge .inner) f (z.pEdge .outer) ∧
      z.qRes z.acc (f + z.chi) = 0) ↔
    (f = z.pressure ∧ s.p.dt z.j = z.rateJ) := by
  have join :
      s.p.Joins s.p.dom (z.pEdge .inner) f (z.pEdge .outer) ↔
      s.p.Joins s.p.dom (z.pEdge .inner + z.chiEdge .inner) (f + z.chi)
        (z.pEdge .outer + z.chiEdge .outer) :=
    ⟨fun h => h.add (d.chi_join hv), fun h => by
      simpa only [add_sub_cancel_right] using h.sub (d.chi_join hv)⟩
  have el : ∀ f g, s.p.Layer s.p.dom f g ↔ f = g := fun _ _ => ⟨s.p.extL, .of_eq⟩
  have eb : ∀ f g, s.p.Base s.p.dom f g ↔ f = g := fun _ _ => ⟨s.p.extB, .of_eq⟩
  have hg : s.p.Layer s.p.dom
      ((s.p.wall s.w).jac s.p.dxL z.h * (-z.pMass))
      (-z.film.m * (s.p.wall s.w).normal z.acc) := by
    rw [el]
    change s.layer.w.jac s.layer.dx z.h * (-z.pMass) =
      -(s.layer.w.R * z.m) * s.layer.w.normal z.acc
    rw [s.layer_right.jac_eq, pMass]
    linear_combination -s.layer.w.R * z.m * s.layer.w.normal z.acc * hz.uh.sig_inv
  have e (i) : z.pEdge i + z.chiEdge i = z.slip i - s.p.dt (z.ref i) := sub_add_cancel _ _
  rw [join, qRes, ← el, Page.pressure Set.Subset.rfl Setup.Rail.shape
      (fun x _ b i y _ q _ => (s.p.norm_lev_le x b i y q z.h).trans_lt
        (hz.h.trans Column.reach_lt_one)) hv.vol hg,
    Page.Rises, e, e, el, eb, map_sub, map_neg, map_neg]
  apply and_congr
  · rw [pressure, P, ← eq_sub_iff_add_eq, chi]
    have hh {x y : s.L} : x = y → (f = x ↔ f = y) := by rintro rfl; rfl
    apply hh
    abel
  · rw [j, rateJ, pOut, map_sub]
    constructor <;> intro h <;> linear_combination -h

lemma horizontal (d : z.Desk) :
    (z.xRes z.acc (z.pressure + z.chi) = 0 ∧
      z.aRes z.acc (z.pressure + z.chi) = 0) ↔ z.Tangential := by
  have ht : z.xRes z.acc (z.pressure + z.chi) =
      s.layer.tan (z.b.via s.p.dtL) - z.rateTan := by
    rw [xRes, pressure, chi, sub_add_cancel, map_sub, Page.dxL_lift, d.leadX, rateTan]
    have ht := s.layer_right.tiltX z.h z.acc
    have ha : s.layer.tan z.acc =
        s.layer.tan (z.b.via s.p.dtL) + s.layer.tan z.lower := by
      simp only [Sheet.tan, acc, Trip.r, Trip.z, Prod.fst_add, Prod.snd_add]
      ring
    change s.layer.tan z.acc + s.layer.slopeX z.h z.acc =
      s.p.dxL (s.p.r s.w z.h) * z.acc.r + s.p.dxL (s.p.z s.w z.h) * z.acc.z at ht
    linear_combination ha - ht
  have ha : s.layer.ri * z.aRes z.acc (z.pressure + z.chi) =
      s.p.dtL z.b.a - z.rateAng := by
    have h1 : s.layer.ri * s.p.lift (s.p.da (s.p.dt (z.ref .inner))) = s.p.lift z.lead.a := by
      rw [← d.leadA, Sheet.da', Page.lift_mul]
    have h2 := s.layer_right.tiltA z.h z.acc
    change z.acc.a + s.layer.slopeA z.h z.acc = s.layer.ri * (
      s.p.daL (s.p.r s.w z.h) * z.acc.r + s.p.daL (s.p.z s.w z.h) * z.acc.z +
      s.p.r s.w z.h * z.acc.a) at h2
    have h3 : z.acc.a = s.p.dtL z.b.a + z.lower.a := rfl
    have h4 : s.layer.da' z.P = s.layer.ri * s.p.daL z.P := rfl
    rw [aRes, pressure, chi, sub_add_cancel, map_sub, Page.daL_lift, rateAng, h4]
    linear_combination h3 - h2 - h1
  have ha' : z.aRes z.acc (z.pressure + z.chi) = 0 ↔ s.p.dtL z.b.a = z.rateAng := by
    symm; rw [← sub_eq_zero, ← ha, s.layer_right.unit_ri.mul_right_eq_zero]
  rw [ht, sub_eq_zero, ha']
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.tan, h.ang⟩⟩

lemma back_iff (d : z.Desk) (hz : z.Small) (hv : z.Vol) (f i o) :
    z.Back f i o ↔ z.Tangential ∧ s.p.dt z.j = z.rateJ ∧ z.Pressures f i o := by
  constructor
  · rintro ⟨p, h, rfl, rfl⟩
    obtain ⟨x, a, q⟩ := (z.press_iff d _).mp p
    obtain ⟨rfl, j⟩ := (z.vertical d hz hv _).mp ⟨h, q⟩
    exact ⟨(z.horizontal d).mp ⟨x, a⟩, j, rfl, rfl, rfl⟩
  · rintro ⟨t, j, rfl, rfl, rfl⟩
    obtain ⟨h, q⟩ := (z.vertical d hz hv z.pressure).mpr ⟨rfl, j⟩
    obtain ⟨x, a⟩ := (z.horizontal d).mpr t
    exact ⟨(z.press_iff d _).mpr ⟨x, a, q⟩, h, rfl, rfl⟩

/-- Equivalence of reduced system and Chronicle. -/
theorem exact_iff (d : z.Desk) (hz : z.Small) (hq : s.p.Quiet s.p.dom z.drift) (f i o) :
    z.Chronicles (z.draft f i o) ↔ z.Rates ∧ z.Constraints ∧ z.Pressures f i o := by
  rw [z.chronicles_iff d, z.strung_iff]
  constructor
  · rintro ⟨k, ⟨c, h⟩, b⟩
    obtain ⟨v, m, u⟩ := (z.kin_iff hz hq).mp k
    have g := (d.flux k.toVol).mp u
    obtain ⟨t, j, p⟩ := (z.back_iff d hz k.toVol ..).mp b
    exact ⟨⟨m, c, z.k_rate h, (z.velocity_rate g).mpr t, j⟩, ⟨v, g, h⟩, p⟩
  · rintro ⟨r, g, p⟩
    have hv := (z.vol_iff hz).mpr g.toVolume
    exact ⟨(z.kin_iff hz hq).mpr ⟨g.toVolume, r.toMoves, (d.flux hv).mpr g.toFlux⟩,
      ⟨r.toCarried, g.length⟩,
      (z.back_iff d hz hv ..).mpr ⟨(z.velocity_rate g.toFlux).mp r.b, r.j, p⟩⟩

theorem chronicles (d : z.Desk) (hz : z.Small) (hq : s.p.Quiet s.p.dom z.drift)
    (h : z.Rates) (g : z.Constraints) : z.Chronicles z.story :=
  (z.exact_iff d hz hq z.pressure (z.pEdge .inner) (z.pEdge .outer)).mpr ⟨h, g, rfl, rfl, rfl⟩

end Scene

namespace baseline

variable (q : Story s.B s.L) (w : s.L) (a : Side → Air s.C)
local notation "raw" => baseline (s := s) q w a

lemma u : (raw).u = s.p.velocity s.w q.film := by
  have h : ((raw).inc).v.via (s.c.evalL s.p (raw).h) = 0 :=
    Prod.ext (map_zero _) (Prod.ext (map_zero _) (map_zero _))
  rw [Scene.u, h, add_zero]
  rfl

lemma full (i) : (raw).full i = a i := add_zero _

variable [s.Rail]

lemma draft (hz : (raw).Small) : (raw).draft q.film.p q.inner.p q.outer.p = q := by
  have h : s.layer.Upright q.film.h := hz.uh
  have x : (raw).vx = q.film.u := by
    rw [Scene.vx, u, s.velocity_motion]
    exact s.layer_right.vx_motion h ..
  have b : (raw).spin = q.film.v := by
    rw [Scene.spin, Scene.va, u, s.velocity_motion]
    change s.layer.ri * s.layer.va q.film.h _ = _
    rw [s.layer_right.va_motion h, s.layer_right.ri_R]
  have m : (raw).film.m = q.film.m := s.layer_right.R_ri _
  have t : (raw).thread = q.thread :=
    Prod.ext rfl (Prod.ext rfl (s.layer_right.ri_R _))
  rw [Scene.draft, x, b, m, t]
  rfl

/-- Recover rates and constraints on a genuine baseline. -/
theorem exact_rates (d : (raw).Desk) (hz : (raw).Small)
    (hq : s.p.Quiet s.p.dom q.film.w) (h : s.p.Laws s.p.dom s.w w q)
    (ha : ∀ i, s.c.Traces s.p s.p.dom s.w (q.rim i) (a i)) :
    (raw).Rates ∧ (raw).Constraints ∧ (raw).story = q := by
  have hc : (raw).Chronicles q :=
    ⟨h, (u q w a).symm, fun i => by rw [full]; exact ha i⟩
  have he := (raw).exact_iff d hz hq q.film.p q.inner.p q.outer.p
  rw [draft q w a hz] at he
  obtain ⟨hr, hg, hp⟩ := he.mp hc
  refine ⟨hr, hg, ?_⟩
  have he' := draft q w a hz
  rw [hp.layer, hp.inner, hp.outer] at he'
  exact he'

end baseline

end

/-!
## Recovering constraints from rates

If we have solved for the time derivative changes, with the genuine jump
operator, we get not only the rate system but its constraints. This uses
the time-integration constants: we ask that displayed expressions agree
with the baseline initially.
-/

section

variable [Scale]

namespace Setup

variable (s : Setup)

structure Calculus : Prop where
  dt (f) : s.p.dt (s.ret f) = f
  dtL (f) : s.p.dtL (s.retL f) = f

/-- Change zero initially: the field is a time primitive. -/
def Fresh (f : s.B) : Prop :=
  s.ret (s.p.dt f) = f

def FreshL (f : s.L) : Prop :=
  s.retL (s.p.dtL f) = f

end Setup

variable {s : Setup}

namespace Scene

def areaDebt (z : Scene s) :=
  s.layer.area z.h - (s.p.lift (s.base.area z.hi) + s.p.mount z.m)

def areaDebtO (z : Scene s) :=
  s.base.area z.ho - (s.base.area z.hi + s.p.total z.m)

def fluxDebt (z : Scene s) := s.layer.perp z.b - z.aim

structure Initial (z y : Scene s) : Prop where
  lx : s.Fresh (y.lx - z.lx)
  la : s.Fresh (y.la - z.la)
  area : s.FreshL (y.areaDebt - z.areaDebt)
  areaO : s.Fresh (y.areaDebtO - z.areaDebtO)
  flux : s.FreshL (y.fluxDebt - z.fluxDebt)
  length : s.FreshL (y.debt - z.debt)

/-- Jump relations for going from z to y with derivative increments a. -/
structure Jumped (z y : Scene s) (a : State s) : Prop where
  potential : y.j = z.j + s.ret (a .j)
  flux : y.N .outer - y.N .inner = z.N .outer - z.N .inner +
    s.base.div (s.ret (a .lx)) (s.ret (a .la))

lemma rates_step (c : s.Calculus) {z : Scene s} (hz : z.Rates)
    {inc a} (h : update z inc a = a) (g : z.Jumped (z.adjust inc a) a) :
    (z.adjust inc a).Rates := by
  have hr (r) : (z.adjust inc a).rates r = z.rates r + a r := by
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact congrFun h r
  have b (r f x y) (hz : s.p.dt f = x) (e : y = x + r) :
      s.p.dt (f + s.ret r) = y := by rw [map_add, hz, c.dt, e]
  have l (r f x y) (hz : s.p.dtL f = x) (e : y = x + r) :
      s.p.dtL (f + s.retL r) = y := by rw [map_add, hz, c.dtL, e]
  have br : s.p.dtL z.b.r = z.rateB.r := congrArg Trip.r hz.b
  have bz : s.p.dtL z.b.z = z.rateB.z := congrArg Trip.z hz.b
  have ba : s.p.dtL z.b.a = z.rateB.a := congrArg Trip.a hz.b
  refine
    { mass := l (a .m) _ _ _ hz.mass (hr .m)
      dtHi := b (a .hi) _ _ _ hz.dtHi (hr .hi)
      dtH := l (a .h) _ _ _ hz.dtH (hr .h)
      dtHo := b (a .ho) _ _ _ hz.dtHo (hr .ho)
      wx := l (a .wx) _ _ _ hz.wx (hr .wx)
      wa := l (a .wa) _ _ _ hz.wa (hr .wa)
      wq := l (a .wq) _ _ _ hz.wq (hr .wq)
      k := l (a .k) _ _ _ hz.k (hr .k)
      b := Prod.ext (l (a .br) _ _ _ br (hr .br))
        (Prod.ext (l (a .bz) _ _ _ bz (hr .bz)) (l (a .ba) _ _ _ ba (hr .ba)))
      j := ?_ }
  rw [g.potential]
  exact b (a .j) _ _ _ hz.j (hr .j)

variable [s.Rail]

lemma constraints_step {z y : Scene s}
    (hz : z.Constraints) (hy : y.Rates) (hi : z.Initial y) (hs : y.Small) (a : State s)
    (h : y.rates - z.rates = a) (g : z.Jumped y a)
    (hc : ‖s.retL‖ * ‖y.kCoeff‖ < 1) :
    y.Constraints := by
  have hx : y.lx - z.lx = s.ret (a .lx) := by
    rw [← hi.lx, map_sub]
    exact congrArg _ (congrFun h .lx)
  have ha : y.la - z.la = s.ret (a .la) := by
    rw [← hi.la, map_sub]
    exact congrArg _ (congrFun h .la)
  -- A debt with zero derivative, initially zero, stays zero.
  have inherit_eq {A : Space} {x y a b : A} {dt : A →L[𝓒] A} (ret : A →L[𝓒] A)
      (base : a = b) (same : dt x = dt y)
      (init : ret (dt (x - y - (a - b))) = x - y - (a - b)) : x = y := by
    rw [base, sub_self, sub_zero, map_sub, same, sub_self, map_zero] at init
    exact sub_eq_zero.mp init.symm
  obtain ⟨l, r⟩ := (y.evolve_iff hs hy.mass hy.dtHi).mp hy.toMoves
  refine { volume := ?_, volumeO := ?_, layer := ?_, jump := ?_, length := ?_ }
  · exact inherit_eq s.retL hz.volume l hi.area
  · exact inherit_eq s.ret hz.volumeO r hi.areaO
  · have e : s.p.dtL (s.layer.perp y.b) = s.p.dtL y.aim :=
      (s.layer_right.perp_dt _).trans
        (((s.layer_right.frame _ y.rateTan y.rateAng _).mp hy.b).2.2)
    exact inherit_eq s.retL hz.layer e hi.flux
  · rw [g.flux, hz.jump, ← hx, ← ha]
    unfold Sheet.div Sheet.da'
    rw [map_sub, map_sub, mul_sub, mul_sub]
    abel
  · -- The length debt satisfies a homogeneous ODE with small coefficient
    -- against the integration duration.
    have hf := hi.length
    rw [show z.debt = 0 from sub_eq_zero.mpr hz.length, sub_zero, Setup.FreshL,
      y.dt_debt hy.k] at hf
    suffices y.debt = 0 from sub_eq_zero.mp this
    by_contra hh
    apply lt_irrefl ‖y.debt‖
    calc
      ‖y.debt‖ = ‖s.retL (-(y.debt * y.kCoeff))‖ := congrArg _ hf.symm
      _ ≤ ‖s.retL‖ * (‖y.debt‖ * ‖y.kCoeff‖) := by
        rw [map_neg, norm_neg]
        exact (s.retL.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg _))
      _ < ‖y.debt‖ := by
        rw [mul_comm ‖y.debt‖, ← mul_assoc]
        exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hh) hc

end Scene

end

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
