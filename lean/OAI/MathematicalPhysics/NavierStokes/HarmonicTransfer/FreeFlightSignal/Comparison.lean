module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.Pricing.ReceptionOfMomentSignal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.TurningReserveProgramming
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Geometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic
import OAI.Analysis.AsymptoticField.MatrixJet

/-!
# Quiet signal comparison

The reserve influence estimate for A6.7. At fixed front loading and
trial inner trace, we compare the moment signals of the two plays and
isolate the free-flight contribution.

* Boundary comparison (bank readouts).
* Tail volume comparison (reserve programming).
* Phase slip in this contribution.
* Collecting and stepping SignalLaw.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set LayerCharging
open scoped FastPack

-- Work in common ambient play contexts throughout the signal proof.

namespace Pricing

open MovingLoop Function Topology Filter

section

abbrev splice : ℝ := scalePowerNorm (-10000.1)

variable [Scale]

/-- Comparisons at the final budget. -/
def Near (x y : 𝓡) := ‖x - y‖ ≤ splice

namespace Near

variable {x y z x' y' : 𝓡}

lemma trans (h : Near x y) (g : Near y z) : Near x z := um_via _ h g

lemma sub (h : Near x y) (g : Near x' y') : Near (x - x') (y - y') := by
  rw [Near, sub_sub_sub_comm]
  exact um_sub h g

lemma add (h : Near x y) (g : Near x' y') : Near (x + x') (y + y') := by
  rw [Near, add_sub_add_comm]
  exact um_add h g

lemma refl (x : 𝓡) : Near x x := by
  rw [Near, sub_self, norm_zero]
  exact Real.exp_nonneg _

lemma scale (h : Near x y) (hz : ‖z‖ ≤ 1) : Near (z * x) (z * y) := by
  rw [Near, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans h

lemma integral {f g : 𝓡 → 𝓡} {c e : 𝓡} (hlen : ‖e - c‖ ≤ 1)
    (hf : NearlyInternalOn f (uIcc c e)) (hg : NearlyInternalOn g (uIcc c e))
    (h : ∀ z ∈ uIcc c e, Near (f z) (g z)) :
    Near (intervalIntegral c e f) (intervalIntegral c e g) := by
  rw [Near, ← intervalIntegral_sub hf hg]
  exact (norm_intervalIntegral_le (hf.sub hg) h).trans
    (mul_le_of_le_one_left (Real.exp_nonneg _) hlen)

end Near

def sample (f : Seed) (X : 𝓡 → 𝓡) (q : 𝓡) := cre (f (q, X q))

lemma sample_ni {f : Seed} {X} {s} (hx : NearlyInternalOn X s) : NearlyInternalOn (sample f X) s :=
  (regular_seed f).cre.ni.comp (NearlyInternalOn.id.prod hx) (mapsTo_univ ..)

/-!
## Boundary comparison

In isolating the reserve effect (Paper II A6.7), the outer-edge
term of the moment signal may also change. Here we price it at fixed
trial inner trace. To simplify the arithmetic, allowing a loss of
`scalePowerNorm 1.01` in addition to inverse radius is affordable: we'll gain
back the radius from area density, and still have a net gain over
`scalePowerNorm 1.01` from two velocity factors.
-/

variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol] [Meter]

variable [MovingLoop.Room] [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw]
variable [Engine] [EngineSpec]
variable {s : Bool} {l : Load} {u : Trace} {d : LayerCharging.Log} {b : Block} {i : Strip} {k : ℕ}
variable {a : FreeFlightSignal.Site} {δ : ℝ} {p : SkinPt}

/-- Common horizontal point, vertical mismatch small. -/
structure Along (δ : ℝ) (p : SkinPt) (z z' : Off) : Prop where
  base : z.1 = p
  base' : z'.1 = p
  here : z ∈ offTube
  there : z' ∈ offTube
  gap : ‖z.2 - z'.2‖ ≤ δ

omit [Params] [FarApart] [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room]
  [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma pair {x y : 𝓡 × 𝓡} {A}
    (h : Tight δ x.1 y.1 A) (g : Tight δ x.2 y.2 A) : Tight δ x y A :=
  ⟨h.frac, max_le h.left g.left, max_le h.right g.right, max_le h.gap g.gap⟩

omit [Choir] [Protocol] [Meter] [MeterLaw] [Play]
  [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma r_low (p) : scalePowerNorm (-1.01) ≤ ‖r p‖ := by trop [Room.r_lower p]

namespace Along

variable {z z' : Off} (h : Along δ p z z')
include h

omit [Params] [FarApart] [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room]
  [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma frac : 0 ≤ δ := (norm_nonneg _).trans h.gap

omit [Params] [FarApart] [Wind] [Choir] [Protocol] [Meter] [Room]
  [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma read {f} (hf : Symbol f) : Tight δ (f z) (f z') 1 := by
  refine ⟨h.frac, (hf.jet h.here).norm, (hf.jet h.there).norm, ?_⟩
  obtain ⟨r, v⟩ := z
  obtain ⟨s, w⟩ := z'
  have : r = s := h.base.trans h.base'.symm
  subst s
  rw [mul_one]
  exact (Drive.symbol_sub hf h.here h.there).trans h.gap

section

omit [FarApart] [Choir] [Protocol] [Meter] [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec]

lemma pos : Tight δ (chartY (offY z)) (chartY (offY z')) 1 :=
  pair (h.read symbol_chartY.1) (h.read symbol_chartY.2)

lemma radial : Tight δ (chartY (offY z)).1 (chartY (offY z')).1 ‖r p‖ := by
  have h' := (h.read symbol_rHat).mul (Tight.refl h.frac (le_refl ‖r p‖))
  rwa [rHat, rHat, h.base, h.base', div_mul_cancel₀ _ (Room.r_pos _).ne',
    div_mul_cancel₀ _ (Room.r_pos _).ne', one_mul] at h'

lemma vector : Tight δ (lHat z) (lHat z') 1 :=
  pair (h.read symbol_lHat.1) (h.read symbol_lHat.2)

lemma vert : Tight δ (vectHat z) (vectHat z') 1 :=
  pair (h.read symbol_vectHat.1) (h.read symbol_vectHat.2)

lemma area :
    Tight δ (1 + r p ^ 2 * aHat z) (1 + r p ^ 2 * aHat z') 1 :=
  (Tight.refl h.frac (norm_one (α := 𝓡)).le).add
    (((Tight.refl h.frac (norm_pow (r p) 2).le).mul
      (h.read symbol_aHat)).mono (by trop [Room.r_upper p]))

lemma field {v v' w w' : 𝓡} {A}
    (hv : Tight δ v v' A) (hw : Tight δ w w' A) :
    Tight δ (v • lHat z + w • vectHat z) (v' • lHat z' + w' • vectHat z') A :=
  ((hv.smul h.vector).add (hw.smul h.vert)).mono (mul_one _).le

end

end Along

abbrev jetV (a : FreeFlightSignal.Site) := a.read a.reel.v
abbrev transfer (a : FreeFlightSignal.Site) := a.read a.reel.g
def impulse (a : FreeFlightSignal.Site) := a.read a.reel.note.u + a.read a.reel.c

omit [MeterLaw] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma Receives.transfer_cost (h : Receives s l u d a) :
    ‖transfer a‖ ≤ ‖r a.p‖ * edgeSpeed := by
  have radiusCost : max (‖r a.p‖ ^ 2 * scalePowerNorm (-0.85)) slip ≤ ‖r a.p‖ * edgeSpeed := by
    trop [r_low a.p, Room.r_upper a.p]
  exact (h.read_cost ((h.work.costs _ h.mem).g.at_small sticker_small)).trans radiusCost

omit [MeterLaw] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma Receives.transv_cost (h : Receives s l u d a) : ‖transv a‖ ≤ edgeSpeed := by
  show ‖(r a.p)⁻¹ * transfer a‖ ≤ _
  trop [r_low a.p, h.transfer_cost]

omit [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
/-- In a stationary chart read the tangential speed from
covariant velocity and flux. These are what we control
at the last bank. -/
lemma Receives.v_eq (h : Receives s l u d a) (hc : Paused a.p.1 a.p.1) :
    jetV a = (1 + r a.p ^ 2 * aHat (target a)) *
      (impulse a - mHat (target a) * transfer a) := by
  have alg : a.reel.v = a.reel.drift + (1 + a.reel.co.a) *
      (a.reel.note.u + a.reel.c - a.reel.read mHat * a.reel.g) := by
    rw [Reel.v, Co.vel, h.work.b_eq, add_sub_assoc, mul_add, add_left_comm]
  have zero : vHat (target a) = 0 := by
    rw [vHat, area]
    exact (congrArg (· / _) (pause_vstar hc ..)).trans (zero_div _)
  have radius_eval : hear a (sing radius) = (r a.p : 𝓒) := by
    rw [hear_sing a h.mem, radius_apply h.mem.1.1]
    rfl
  have drift : hear a a.reel.drift = 0 := by
    rw [Reel.drift, map_mul, h.geometry symbol_vHat, zero, map_zero, mul_zero]
  rw [jetV, h.read]
  refine (congrArg cre ?_).trans (cre_ofReal _)
  rw [alg, map_add, drift, zero_add, h.work.a_eq]
  simp only [impulse, transfer, map_mul, map_add, map_sub, map_one, map_pow,
    radius_eval, h.geometry symbol_aHat, h.geometry symbol_mHat, h.value h.work.g,
    h.value h.work.price.u, h.value h.work.c]

/-! ### The readouts at last bank -/

abbrev outer (d : LayerCharging.Log) (p : SkinPt) : FreeFlightSignal.Site := edgeSite d p .last

omit [Room] [MeterLaw] [PlayPrice] [RiffLaw] in
lemma receivesOuter (hd : Lit s false l u d) (hp : p ∈ skin.dom) :
    Receives s l u d (outer d p) := edgeReceives hd (.inr rfl) hp

structure OuterRead (u : Trace) (d : LayerCharging.Log) (p : SkinPt) : Prop where
  y : (outer d p).read (outer d p).reel.y = cre (d.yo p)
  z : (outer d p).read (outer d p).reel.z = cre (stride d.yo p)
  g : transfer (outer d p) = cre ((u.2 + d.offer.2.2) p)
  c : impulse (outer d p) = cre ((u.1 + stride d.offer.2.1) p)

omit [MeterLaw] [RiffLaw] in
lemma outerRead (hd : Lit s false l u d) (hp : p ∈ skin.dom) : OuterRead u d p := by
  have h := receivesOuter hd hp
  have eq {f x} (hf : Voice s (dialOf (outer d p)) f) (hx : Face.last.At f x) :
      (outer d p).read f = cre (x p) := by
    rw [h.read, hear_off _ hf.toClearEcho h.mem (edgeOff .last)]
    exact congrArg _ (hx p hp)
  have bank := hd.coda.last
  refine ⟨eq h.work.spot.y_ok bank.y_at, eq h.work.spot.z_ok bank.z_at,
    eq h.work.g bank.g_at, ?_⟩
  rw [impulse, eq h.work.price.u bank.u_at,
    eq h.work.c bank.c_at, ← map_add, ← TrigonometricField.add_apply,
    map_sub, hd.coda.phi_eq, ← add_sub_assoc, add_sub_cancel]

section

omit [Params] [FarApart] [Wind] [Choir] [Protocol] [Meter] [Room] [MeterLaw] [Play] [Riff]
    [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma unweight (p) {M} (h : 0 ≤ M) : weight p * M ≤ M :=
  mul_le_of_le_one_left h (weight_le p)

variable [BankJump] [EngineLaw]

omit [MeterLaw] [RiffLaw] in
lemma impulse_cost (hd : Lit s false l u d) (hp : p ∈ skin.dom) :
    ‖impulse (outer d p)‖ ≤ edgeSpeed := by
  rw [(outerRead hd hp).c, TrigonometricField.add_apply]
  refine (norm_cre_le _).trans (um_add ?_ ?_)
  · exact (TrigonometricField.norm_apply_le ..).trans (hd.trial.small.tan.trans (by trop []))
  exact (hd.offer_valid.jump.tan p hp).trans
    ((unweight p (Real.exp_nonneg _)).trans (by trop []))

/-! Two budgets. `spare` is the *absolute* discrepancy in
outer data from playing the two films at common inner trial trace;
`slack` relaxes this to pass as a *fractional* discrepancy in
geometry and velocity (in units `1` and `edgeSpeed`). The loss fits
even when dividing by $r^2$; it will be recovered. -/

abbrev spare : ℝ := scalePowerNorm 0.005 * scalePowerNorm (-10000)
abbrev slack (p : SkinPt) : ℝ := spare * scalePowerNorm 1.01 / ‖r p‖

omit [Scale] [Params] [FarApart] [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room]
  [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] [BankJump] [EngineLaw] in
lemma spare_nonneg : 0 ≤ spare := by trop []
omit [Params] [FarApart] [Wind] [Choir] [Protocol] [Meter] [Room] [MeterLaw] [Play]
  [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] [BankJump] [EngineLaw] in
lemma slack_nonneg (p) : 0 ≤ slack p :=
  div_nonneg (mul_nonneg spare_nonneg (Real.exp_pos _).le) (norm_nonneg _)

omit [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room] [MeterLaw] [Play]
  [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] [BankJump] [EngineLaw] in
lemma gapCheck {a b : Skin} (h : ‖(a - b) p‖ ≤ spare) :
    ‖cre (a p) - cre (b p)‖ ≤ spare := by
  rw [← map_sub, ← TrigonometricField.sub_apply]
  exact (norm_cre_le _).trans h

section

variable {l' : Load} {d' : LayerCharging.Log} (hp : p ∈ skin.dom)
variable (hd : Lit s false l u d) (hd' : Lit s false l' u d')
variable (common : Shared d d' spare)
include hp hd hd' common

omit [BankJump] [EngineLaw] [MeterLaw] [RiffLaw] in
lemma transfer_close : Tight (slack p) (transfer (outer d p)) (transfer (outer d' p))
    (‖r p‖ * edgeSpeed) := by
  refine ⟨slack_nonneg p, (receivesOuter hd hp).transfer_cost,
    (receivesOuter hd' hp).transfer_cost, ?_⟩
  rw [(outerRead hd hp).g, (outerRead hd' hp).g]
  refine (gapCheck ?_).trans (by trop [r_low p])
  rw [add_sub_add_left_eq_sub]
  exact (common.jump.flux p hp).trans (unweight p spare_nonneg)

omit [MeterLaw] [RiffLaw] in
lemma impulse_close : Tight (slack p) (impulse (outer d p)) (impulse (outer d' p)) edgeSpeed := by
  refine ⟨slack_nonneg p, impulse_cost hd hp, impulse_cost hd' hp, ?_⟩
  rw [(outerRead hd hp).c, (outerRead hd' hp).c]
  refine (gapCheck ?_).trans (by trop [r_low p, Room.r_upper p])
  rw [add_sub_add_left_eq_sub, ← map_sub]
  exact (common.jump.tan p hp).trans (unweight p spare_nonneg)

section

omit [RiffLaw]

lemma parallel : Along (slack p) p (target (outer d p)) (target (outer d' p)) := by
  refine ⟨rfl, rfl, (receivesOuter hd hp).tube, (receivesOuter hd' hp).tube, ?_⟩
  have divide {a b : Skin} (h : ‖a - b‖ ≤ spare) :
      ‖cre (a p) / r p ^ 2 - cre (b p) / r p ^ 2‖ ≤ slack p := by
    rw [← sub_div]
    trop [gapCheck (p := p) ((TrigonometricField.norm_apply_le ..).trans h), r_low p]
  have e : d.yo - d'.yo = d.offer.1.2 - d'.offer.1.2 := by
    rw [Log.yo, Log.yo, show d.yi = d'.yi from common.yi, add_sub_add_left_eq_sub]
  have hdif : ‖d.offer.1.2 - d'.offer.1.2‖ ≤ spare := by
    refine TrigonometricField.norm_le_iff.mpr fun q hq => ?_
    rw [TrigonometricField.sub_apply]
    exact (common.width q hq).trans (unweight q spare_nonneg)
  rw [target, target, (outerRead hd hp).y, (outerRead hd' hp).y,
    (outerRead hd hp).z, (outerRead hd' hp).z]
  rw [Prod.norm_def, aim, aim]
  refine max_le (divide (e.symm ▸ hdif)) (divide ?_)
  rw [← map_sub, e]
  exact ((hd.offer_valid.width.sub hd'.offer_valid.width).toSilk.norm_stride).trans hdif

lemma field_close (hc : Paused p.1 p.1) :
    Tight (slack p) (outer d p).vel (outer d' p).vel edgeSpeed := by
  rw [vel_eq, vel_eq]
  have hg := parallel hp hd hd' common
  have ht := transfer_close hp hd hd' common
  refine hg.field ?_ ?_
  · change Tight (slack p) (jetV _) (jetV _) _
    rw [(receivesOuter hd hp).v_eq hc, (receivesOuter hd' hp).v_eq hc]
    exact (hg.area.mul ((impulse_close hp hd hd' common).sub
      (((hg.read symbol_mHat).mul ht).mono (by trop [Room.r_upper p])))).mono (one_mul _).le
  · exact ((Tight.refl hg.frac (le_refl ‖(r p)⁻¹‖)).mul ht).mono (by trop [r_low p])

theorem rim_compare (hc : Paused p.1 p.1) :
    ‖rimAt d k p .last - rimAt d' k p .last‖ ≤ splice := by
  rw [rim_eq hd (.inr rfl) hp, rim_eq hd' (.inr rfl) hp, rind, rind, ← chart, ← chart]
  have hg := parallel hp hd hd' common
  exact (hg.pos.edge_cost hg.radial (field_close hp hd hd' common hc) hg.vector k).gap.trans
    (by trop [r_low p])

end

end

end

/-! ## Volume comparison

Looking at a late point on any strip in the tail, we ask:

* How would the volume signal density here look if we replaced the
  position by centerline, velocity by lab speed times tangent,
  material density by load population (still sampled via actual
  phase), and dropped stress?
* How does this change under the reserve seed? (Explicit answer in
  terms of seed samples; stress was the same both times.)

The replacements are all tight at relative cost `imperfect`, using
`max 1 ‖pace‖` for velocity and a reserve budget divided by the square
of this for density.
-/

variable [Layout]

abbrev imperfect : ℝ := scalePowerNorm (-0.8)

abbrev pace (a : FreeFlightSignal.Site) := lab a.block a.strip a.x.2
abbrev paceCost (a) := max 1 ‖pace a‖
abbrev portion (a) := scalePowerNorm (-10000) / (paceCost a) ^ 2
abbrev gift (l : Load) (a : FreeFlightSignal.Site) := l.2 a.block a.strip
abbrev phrase (a : FreeFlightSignal.Site) := (dialOf a).phase a.reel.note.phase a.x

omit [Params] [FarApart] [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room] [MeterLaw]
    [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] [Layout] in
lemma forgiven {x y : 𝓡} {c} (h : ‖y‖ ≤ c) (g : ‖x - y‖ ≤ imperfect * c) :
    Tight imperfect x y c := by
  refine ⟨Real.exp_nonneg _, ?_, h, g⟩
  rw [← sub_add_cancel x y]
  exact um_add (g.trans (mul_le_of_le_one_left ((norm_nonneg _).trans h) (by trop []))) h

omit [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room] [MeterLaw] [Play] [Riff]
    [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma pace_one (a) : 1 ≤ paceCost a := le_max_left ..

omit [FarApart] [Choir] [Protocol] [Meter] [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw]
    [Engine] [EngineSpec] [Layout] in
lemma chart_center (p) : chartY (offY (p, 0)) = MovingLoop.Y p := by
  simp [offY, chartY, MovingLoop.chart, height_zero]

variable [Skyline] [ChargingGeometry.Selected] [SkylineLaw] [Choir.Law] [Mallet]
    [ChargingGeometry.Ray] [Finale] [ProtocolLaw]

structure Late (l : Load) (u : Trace) (d : LayerCharging.Log) (a : FreeFlightSignal.Site) : Prop
    extends Receives false l u d a where
  tail : .reserve ≤ a.block
  grace : 2 / 3 ≤ a.p.1
  valid : Valid false false l
  report : Report false a.block a.strip (gift l a) d.cal a.reel.co a.reel.note

namespace Late
variable (h : Late l u d a)
include h

omit [SkylineLaw] [Choir.Law] [Finale] [ProtocolLaw] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma near : Along imperfect a.p (target a) (a.p, 0) := by
  refine ⟨rfl, rfl, h.tube, show ‖(0 : 𝓡 × 𝓡)‖ < 1 by simp, ?_⟩
  rw [sub_zero, Prod.norm_def]
  have divide {f : Echo}
      (hf : Token (dialOf a) a.x f sticker (‖r a.p‖ ^ 2 * scalePowerNorm (-0.85))) :
      ‖a.read f / r a.p ^ 2‖ ≤ imperfect := by
    trop [h.read_cost (hf.at_small sticker_small), r_low a.p]
  exact max_le (divide (h.work.costs _ h.mem).y) (divide (h.work.costs _ h.mem).z)

omit [SkylineLaw] [Choir.Law] [Finale] [ProtocolLaw] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma vel : Tight imperfect a.vel (pace a • tangent a.p) (paceCost a) := by
  rw [vel_eq, ← lHat_zero]
  have along : Tight imperfect (jetV a) (pace a) (paceCost a) := by
    refine forgiven (le_max_right ..) ?_
    have gap := h.read_cost (h.report.vel_quiet h.mem h.grace)
    rw [h.read, map_sub, map_smul, map_one, Algebra.smul_def, mul_one, map_sub, cre_ofReal,
      ← h.read] at gap
    exact gap.trans (by trop [pace_one a])
  have across : Tight imperfect (transv a) 0 (paceCost a) := by
    refine forgiven (by rw [norm_zero]; exact zero_le_one.trans (pace_one _)) ?_
    rw [sub_zero]
    trop [h.transv_cost, pace_one a]
  have field := h.near.field along across
  rw [zero_smul, add_zero] at field
  exact field

omit [Finale] [Room] [MeterLaw] [PlayPrice] [RiffLaw]
  [Engine] [EngineSpec] [SkylineLaw] [Choir.Law] in
lemma stress : Tight imperfect (l.1 * a.threadSq) 0 (paceCost a ^ 2) := by
  refine forgiven (by rw [norm_zero]; exact sq_nonneg _) ?_
  have cost : ‖a.threadSq‖ ≤ 1 :=
    (norm_cre_le _).trans ((TrigonometricField.norm_apply_le ..).trans (thread_norm ..))
  rw [sub_zero]
  trop [cost, h.valid.ready.stress, pace_one a]

omit [Room] [MeterLaw] [PlayPrice] [RiffLaw] [Engine]
  [EngineSpec] [Choir.Law] [Finale] [ProtocolLaw] in
lemma pace_le : paceCost a ≤ scalePowerNorm 2 :=
  max_le (by trop []) ((SkylineLaw.lab_norm_le _ _ h.mem.2).trans (by trop []))

omit [Room] [MeterLaw] [PlayPrice] [RiffLaw] [Engine]
  [EngineSpec] [SkylineLaw] [Choir.Law] [Finale] in
lemma gift_cost : (dialOf a).At (gift l a) a.x (portion a) :=
  (h.valid.ready.profile _ _).tail_cap h.tail h.mem

omit [Room] [MeterLaw] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] [Choir.Law] [Finale] in
lemma material : Tight imperfect (a.read a.reel.note.D) (a.read (gift l a)) (portion a) := by
  refine forgiven (h.read_cost h.gift_cost) ?_
  have gap := h.read_cost (h.report.D_quiet h.grace h.gift_cost)
  rw [h.read, map_sub, map_sub, ← h.read, ← h.read] at gap
  exact gap.trans (by trop [pace_one a, h.pace_le])

omit [Choir.Law] [Finale] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] in
lemma impression (k) :
    Near (crumb a l.1 k) (charm a.p k * (a.read (gift l a) * pace a ^ 2)) := by
  have pos := h.near.pos
  rw [chart, chart_center] at pos
  have gap := (h.material.mul (pos.bulk_cost h.vel h.stress k)).gap
  rw [mul_comm (charm a.p k), mul_assoc]
  rw [show pace a ^ 2 * charm a.p k =
    bulk k (MovingLoop.Y a.p) (pace a • tangent a.p) 0 by
      rw [bulk, hess_diag_smul, zero_mul, sub_zero, charm]]
  exact gap.trans (by trop [pace_one a])

omit [Room] [MeterLaw] [PlayPrice] [RiffLaw] [Engine]
  [EngineSpec] [SkylineLaw] [Finale] [ProtocolLaw] in
lemma focus : here a = (a.x, phrase a) := by
  have e := (dialOf a).chi_angle a.reel.note.phase h.mem
  rw [Dial.chi, dialOf, ((pitch _ _).tail h.tail).identity, Pi.zero_apply, add_zero] at e
  exact Prod.ext rfl e

end Late

open Pack

variable {front : Chorus} {σ : 𝓡} {f : Seed}

def tune (d : LayerCharging.Log) (p : SkinPt) (y q : 𝓡) := phrase (site d p .reserve .ld y q)

variable {y q : 𝓡}

omit [Room] [MeterLaw] [PlayPrice] [RiffLaw] [SkylineLaw] [Choir.Law] [ProtocolLaw] in
lemma late (hd : Lit false false l u d) (hb : .reserve ≤ b)
    (hp : p ∈ skin.dom) (ht : 2 / 3 ≤ p.1) (hy : y ∈ yBand.dom) (hq : q ∈ qI) :
    Late l u d (site d p b i y q) where
  work := hd.work b i
  mem := ⟨⟨hp, hy⟩, qBand.uIcc_dom hq⟩
  tail := hb
  grace := ht
  valid := hd.valid
  report := hd.report ..

omit [PlayPrice] [RiffLaw] in
lemma crumb_tail (hd : Lit false false (blend front σ f) u d) (hb : .reserve ≤ b)
    (hp : p ∈ skin.dom) (ht : 2 / 3 ≤ p.1) (hy : y ∈ yBand.dom) (hq : q ∈ qI) :
    Near (crumb (site d p b i y q) σ k)
      (Pile.spot (charm p k) b i y * extra f q (tune d p y q)) := by
  have h := late (i := i) hd hb hp ht hy hq
  have e : gift (blend front σ f) (site d p b i y q) = stock f b i := by
    simp only [gift, site, blend, ite_eq_right (not_lt.mpr hb)]
  refine Eq.mp (congrArg (Near _) ?_) (h.impression k)
  rw [e, h.read, hear_ev, h.focus, Stock.value _ _ _ ⟨h.mem, trivial⟩, Pile.spot]
  split
  · next r =>
    rcases r with ⟨rfl, rfl⟩
    rw [sector_embed, cre_ofReal]
    exact congrArg (charm p k * ·) (div_mul_cancel₀ _
      (pow_ne_zero _ (SkylineLaw.reserve_pos _).ne'))
  rw [map_zero, map_zero, zero_mul, mul_zero, zero_mul]

variable {d' : LayerCharging.Log}

/-- Comparing band with the same band at zero seed. The booster
in both models is the very same; by cancellation we have just the
seed contribution on one strip. -/
lemma band_tail (hf : Usable f seedCost)
    (hd : Lit false false (blend front σ f) u d)
    (hd' : Lit false false (blend front σ 0) u d')
    (hb : .reserve ≤ b)
    (hp : p ∈ skin.dom) (ht : 2 / 3 ≤ p.1) (hy : y ∈ yBand.dom)
    (hx : NearlyInternalOn (tune d p y) qI) :
    Near (band d σ k p b i y - band d' σ k p b i y)
      (Pile.spot (charm p k) b i y * qci (sample f (tune d p y))) := by
  have ni := crumb_ni (z := (p, y)) (hd.work b i) k ⟨hp, hy⟩
  have ni' := crumb_ni (z := (p, y)) (hd'.work b i) k ⟨hp, hy⟩
  change Near (band d (blend front σ f).1 _ _ _ _ _ - band d' (blend front σ 0).1 _ _ _ _ _) _
  rw [band_eq hd hp hy, band_eq hd' hp hy, qci, ← smul_eq_mul, ← intervalIntegral_smul (sample_ni hx)]
  unfold site
  rw [← intervalIntegral_sub ni ni']
  refine Near.integral qBand.norm_len (ni.sub ni') ((NearlyInternalOn.const _).smul (sample_ni hx))
    (fun q hq => ?_)
  have gap := (crumb_tail (i := i) (k := k) hd hb hp ht hy hq).sub
    (crumb_tail (i := i) (k := k) hd' hb hp ht hy hq)
  rw [← mul_sub, hf.diff] at gap
  exact gap

end

/-!
## Phase slip

The actual phase `played` is close to `ideal` *relative to shear*, not
absolutely. To compare sampled integrals, try changing strip variable,
so the ideal phase becomes close even absolutely. We will afford the
quadratic error, using also an upper bound on the shear. We use
substitution with fixed ends; no inverse needed.
-/

variable [Scale] [Params] [FarApart] [MovingLoop] [MovingLoop.Wind]
variable [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw]

def ideal (p : SkinPt) (q : 𝓡) := arc p + speed q * (1 - p.1)

abbrev mask := Skyline.gate .reserve .ld
abbrev skidCost (p : SkinPt) (q : 𝓡) := max 1 (‖speed q‖ * ‖1 - p.1‖)
abbrev ball : Set 𝓡 := {v | ‖v‖ ≤ 1}

/-- Relative phase slip estimate on the gate (a safe-speed cutoff). -/
structure Slides (p : SkinPt) (played : 𝓡 → 𝓡) : Prop where
  domain : p ∈ skin.dom
  reg : RegularOn played qBand.dom
  slip {q} : mask q ≠ 0 →
    JetBound ball (fun q => played q - ideal p q) q (imperfect * skidCost p q)

namespace Slides

variable {p : SkinPt} {q : 𝓡} {played : 𝓡 → 𝓡}

omit [FarApart] [Wind] in
lemma ideal_regular : Regular (ideal p) := (RegularOn.const _).add
    ((SkylineLaw.lab_regular _ _).mul (.const _))

abbrev shear (p : SkinPt) := dirDerivWithin univ 1 (ideal p)

omit [FarApart] [Wind] in
lemma shear_eq (p q) : shear p q = dirDerivWithin univ 1 speed q * (1 - p.1) := by
  rw [shear, ← deriv_as_dirDerivWithin]
  unfold ideal
  rw [deriv_const_add, deriv_mul_const, deriv_as_dirDerivWithin]
  exact (SkylineLaw.lab_regular _ _).atPoint.diff

omit [FarApart] [Wind] in
lemma shear_jet (p) (hq : q ∈ qBand.dom) :
    JetBound ball (shear p) q (skidCost p q) :=
  ((((SkylineLaw.lab_cjet _ _ hq).cd norm_one.le).mul (JetBound.const _)).mono
    (le_max_right ..)).congr
    (Eventually.of_forall (shear_eq p))

omit [FarApart] [MovingLoop] [Wind] in
lemma plate : SkyMask mask := SkylineLaw.gate_mask ..

/-- Project (0, phase error) onto the graph of the slope `d` of
the ideal phase. Geometrically natural; the resulting rational
formula works at all shear strengths. -/
def push (e d : 𝓡) := e * d / (1 + d * d)

def err (p) (played : 𝓡 → 𝓡) (q) := mask q * (played q - ideal p q)
def shift (p played q) := push (err p played q) (shear p q)

omit [Params] [FarApart] [MovingLoop] [Wind] [Layout]
  [Skyline] [ChargingGeometry.Selected] [SkylineLaw] in
lemma safe (d : 𝓡) : 1 + d * d ≠ 0 :=
  (add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg d)).ne'

omit [FarApart] [Wind] [ChargingGeometry.Selected] [SkylineLaw] in
lemma cold (hq : mask q = 0) : shift p played q = 0 := by simp [shift, push, err, hq]

variable (h : Slides p played)
include h

omit [Wind] in
lemma reg_shift : RegularOn (shift p played) qBand.dom := by
  have d : RegularOn (shear p) qBand.dom :=
    (ideal_regular.cd uniqueDiffOn_univ 1).mono (subset_univ _)
  have e : RegularOn (err p played) qBand.dom :=
    (plate.reg.mono (subset_univ _)).mul (h.reg.sub (ideal_regular.mono (subset_univ _)))
  exact (e.mul d).div ((RegularOn.const 1).add (d.mul d)) (fun _ _ => safe _)

omit [Wind] in
/-- This small horizontal shift (also negligible effect on Jacobian)
achieves alignment to first order. -/
lemma linear (hq : mask q ≠ 0) :
    JetBound ball (shift p played) q imperfect ∧
    ‖err p played q - shift p played q * shear p q‖ ≤ imperfect := by
  have e : JetBound ball (err p played) q (imperfect * skidCost p q) :=
    ((plate.cjet q).mul (h.slip hq)).mono (by trop [plate.norm_le q])
  have d := shear_jet p (SkylineLaw.gate_dom hq)
  have bound : skidCost p q * skidCost p q ≤ ‖1 + shear p q * shear p q‖ := by
    rw [um_add_nonneg zero_le_one (mul_self_nonneg _), shear_eq, ← deriv_as_dirDerivWithin]
    trop [(SkylineLaw.gate_rise hq).2]
  refine ⟨((e.mul d).div (((JetBound.const 1).add (d.mul d)).mono
    (by trop [])) (safe _) bound).mono (by trop []), ?_⟩
  have id (e d) : e - push e d * d = e / (1 + d * d) := by
    unfold push
    field_simp [safe d]
    ring
  rw [shift, id]
  trop [bound, e.norm]

abbrev coarse : ℝ := scalePowerNorm (-0.4)

omit [Wind] in
/-- The ideal phase after shifting. -/
lemma aligned :
    JetBound ball (shift p played) q imperfect ∧
    ‖ideal p q + err p played q - ideal p (q + shift p played q)‖ ≤ coarse := by
  by_cases coldQ : mask q = 0
  · refine ⟨((JetBound.const 0).mono (by trop [])).congr ?_, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds q one_pos] with z hz
      exact cold ((plate.zero_iff (mem_ball_iff_norm.mp hz)).mpr coldQ)
    rw [cold coldQ, add_zero, add_sub_cancel_left, err, coldQ, zero_mul, norm_zero]
    exact Real.exp_nonneg _
  -- On the gate. Charge additionally for Taylor error: shift² × shear.
  obtain ⟨j, r⟩ := h.linear coldQ
  refine ⟨j, um_via (ideal p q + shift p played q * shear p q) ?_ (um_symm ?_)⟩
  · rw [add_sub_add_left_eq_sub]
    exact r.trans (by trop [])
  have bound (s) (hs : s ∈ uIcc 0 (shift p played q)) :
      ‖dirDerivWithin univ 1 (shear p) (q + s • 1)‖ ≤ scalePowerNorm 1.1 := by
    have t : ‖q + s • 1 - q‖ < 1 := by
      rw [add_sub_cancel_left, smul_eq_mul, mul_one]
      trop [dc_norm_step hs, j.norm]
    have m := SkylineLaw.gate_dom ((plate.zero_iff t).not.mpr coldQ)
    exact ((shear_jet p m).cd norm_one.le).norm.trans
      (by trop [SkylineLaw.lab_norm_le .reserve .ld m, hours.norm_le h.domain.1])
  have rem := ideal_regular.quadratic_open isOpen_univ (fun _ _ => trivial) bound
  rw [smul_eq_mul, mul_one] at rem
  rw [← sub_sub]
  exact rem.trans (by trop [j.norm])

variable {f : Seed}

omit h [FarApart] [Wind] in
/-- The phase correction may be tapered (important to keep substitution
identical near endpoints): this does not affect the actual sample
because programming is localized where the gate is one. -/
lemma gated (hf : Usable f seedCost) :
    sample f played q = cre (f (q, ideal p q + err p played q)) := by
  by_cases m : mask q = 1
  · rw [err, m, one_mul, add_sub_cancel]
    rfl
  have off (x) : f (q, x) = 0 := by
    by_contra hh
    have boost := SkylineLaw.booster_window (hf.window _ _ hh)
    exact m (SkylineLaw.gate_of_ang (SkylineLaw.booster_ang (boost.symm ▸ one_ne_zero)))
  rw [sample, off, off]

abbrev ride (p played q) := q + shift p played q
abbrev jac (p played q) := 1 + dirDerivWithin univ 1 (shift p played) q

omit [Wind] in
lemma pointwise (hf : Usable f seedCost) : Near (sample f played q)
    (jac p played q • sample f (ideal p) (ride p played q)) := by
  obtain ⟨j, err⟩ := h.aligned (q := q)
  have reg := (regular_seed f).cre
  have jet x := ((jet_seed f x).mono hf.norm).cre
  refine um_via (sample f (ideal p) (ride p played q)) ?_ (um_symm ?_)
  · rw [gated (p := p) hf]
    refine (reg.lip_unit isOpen_univ (fun _ _ => trivial) (fun x _ => jet x)).trans ?_
    simp only [ride, Prod.mk_sub_mk, Prod.norm_def, sub_add_eq_sub_sub, sub_self]
    trop [j.norm, err]
  · rw [jac, add_smul, one_smul, add_sub_cancel_left, sample]
    exact (norm_smul_le_of_le (j.cd norm_one.le).norm (jet _).norm).trans (by trop [])

omit [Wind] in
theorem compare (hf : Usable f seedCost) :
    Near (qci (sample f played)) (qci (sample f (ideal p))) := by
  have dm := qBand.uIcc_dom
  have ix : NearlyInternal (sample f (ideal p)) :=
    sample_ni ideal_regular.ni
  have ir : NearlyInternalOn (ride p played) qI := NearlyInternalOn.id.add (h.reg_shift.ni.mono dm)
  have d : RegularOn (dirDerivWithin univ 1 (shift p played)) qBand.dom := by
    simpa only [cds_singleton] using h.reg_shift.cds_univ qBand.isOpen_dom [1]
  have ij : NearlyInternalOn (jac p played) qI := (NearlyInternalOn.const _).add (d.ni.mono dm)
  have der q : HasDerivAt (ride p played) (jac p played q) q := by
    rw [jac, ← deriv_as_dirDerivWithin]
    exact (hasDerivAt_id' q).add h.aligned.1.reg.diff.hasDerivAt
  have sub := intervalIntegral_substitution ordConnected_univ ix ir (mapsTo_univ ..)
    (fun q _ => (der q).hasDerivWithinAt)
  have fix {q} (m : mask q = 0) : ride p played q = q := by rw [ride, cold m, add_zero]
  have lo : mask qBand.lo = 0 := SkylineLaw.gate_edge .reserve .ld (.inl (by
    show ‖(1 : 𝓡) / 2 - 1 / 2‖ < 1
    simp))
  have hi : mask qBand.hi = 0 := SkylineLaw.gate_edge .reserve .ld (.inr (by
    show ‖(4 : 𝓡) - 4‖ < 1
    simp))
  rw [fix lo, fix hi] at sub
  rw [qci, ← sub]
  exact Near.integral qBand.norm_len (sample_ni (h.reg.ni.mono dm))
    (ij.smul (ix.comp ir (mapsTo_univ ..))) (fun _ _ => h.pointwise hf)

end Slides

/-! ### Phase estimate -/

variable [Choir] [Protocol] [Meter]
variable [MovingLoop.Room] [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw]
variable [Engine] [EngineSpec] [Choir.Law]
variable [Mallet] [ChargingGeometry.Ray] [Finale] [ProtocolLaw]

variable {l : Load} {u : Trace} {d : LayerCharging.Log} {b : Block} {i : Strip} {k : ℕ}
variable {p : SkinPt} {y : 𝓡}

omit [Wind] [Meter] [Room] [MeterLaw] [Play] [Riff]
  [PlayPrice] [RiffLaw] [EngineSpec] [ProtocolLaw] in
lemma slides (hd : Lit false false l u d)
    (hp : p ∈ skin.dom) (ht : 2 / 3 ≤ p.1) (hy : y ∈ yBand.dom) :
    Slides p (tune d p y) where
  domain := hp
  reg := ((dial .reserve .ld).reg_phase (d.reel .reserve .ld).note.phase).comp
    ((RegularOn.const (p, y)).prod .id) (fun _ hq => ⟨⟨hp, hy⟩, hq⟩)
  slip {q} hq := by
    have hx : ((p, y), q) ∈ plain.dom := ⟨⟨hp, hy⟩, SkylineLaw.gate_dom hq⟩
    have j := (hd.report .reserve .ld).sync.quiet hx hq ht
    rw [((pitch .reserve .ld).tail le_rfl).qRate_one, inv_one] at j
    exact j

/-! ### The free contribution in section-averaged coordinates -/

def forecast (f : Seed) (k : ℕ) (p : SkinPt) :=
  charm p k * qci (sample f (ideal p))

def clocked (t z : 𝓡) : SkinPt := (t, label (ChargingGeometry.calm, z))

omit [FarApart] [Skyline] [ChargingGeometry.Selected] [SkylineLaw] [Choir]
  [Protocol] [Meter] [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine]
  [EngineSpec] [Choir.Law] [Mallet] [ChargingGeometry.Ray] [Finale] [ProtocolLaw] in
lemma free {t} (ht : ChargingGeometry.calm ≤ t) (f : Seed) (k z) :
    forecast f (k + 1) (clocked t z) = part f k (t - 1) z := by
  have h := paused ht
  have hs := Paused.rest h
  have v : tangent (clocked t z) = tangent (clocked ChargingGeometry.calm z) := by
    rw [← lHat_zero, ← lHat_zero]
    exact Prod.ext (symbol_lHat.1.pause h _ _) (symbol_lHat.2.pause h _ _)
  have m : charm (clocked t z) (k + 1) = test curve k z := by
    rw [test_eq, charm, v, clocked, hs.Y, charm]
    rfl
  have e : arc (clocked t z) = z := by
    apply Eq.trans _ (arc_label ChargingGeometry.calm z)
    exact intervalIntegral_congr (fun _ _ => hs.g _)
  rw [part, forecast, m]
  refine congrArg _ (intervalIntegral_congr fun q _ => ?_)
  rw [samplePoint, sample, ideal, e, show (clocked t z).1 = t from rfl,
    ← neg_sub t 1, mul_neg, sub_eq_add_neg z]

/-! ### Collecting comparisons -/

variable [BankJump] [EngineLaw] {d' : LayerCharging.Log}

variable {front : Chorus} {σ : 𝓡} {f : Seed}

section

variable (hf : Usable f seedCost)
variable (hd : Lit false false (blend front σ f) u d)
variable (hd' : Lit false false (blend front σ 0) u d')
variable (hp : p ∈ skin.dom) (ht : 2 / 3 ≤ p.1)

include hd hd'

omit [Wind] [ChargingGeometry.Selected] [SkylineLaw] [Choir] [Meter]
  [Room] [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [EngineSpec]
  [Choir.Law] [Mallet] [ChargingGeometry.Ray] [Finale] [ProtocolLaw] in
lemma synchronized : Shared d d' spare :=
  hd.shared hd' rfl (fun _ hb _ => by simp only [blend, ite_eq_left hb])

omit [ChargingGeometry.Selected] [SkylineLaw] [Choir] [Room] [MeterLaw] [Play] [PlayPrice]
  [RiffLaw] [EngineSpec] [Choir.Law] [Mallet] [ChargingGeometry.Ray] [Finale] [ProtocolLaw] in
lemma band_front (hb : b < .reserve) :
    band d σ k p b i y = band d' σ k p b i y := by
  unfold band track
  rw [(synchronized hd hd').front _ hb]

omit [ChargingGeometry.Selected] [SkylineLaw] [Room] [MeterLaw] [Play] [Riff] [PlayPrice]
  [RiffLaw] [EngineSpec] [Choir.Law] [Mallet] [ChargingGeometry.Ray] [Finale] [ProtocolLaw] in
lemma rim_front : rimAt d k p .first = rimAt d' k p .first := by
  unfold rimAt rimEnd Log.atFace
  have h : Face.first.block < .reserve := by show Block.inner < .reserve; decide
  rw [(synchronized hd hd').front _ h]

include hp ht hf

lemma band_compare (hy : y ∈ yBand.dom) :
    Near (band d σ k p b i y - band d' σ k p b i y)
      (Pile.spot (forecast f k p) b i y) := by
  rcases lt_or_ge b .reserve with hb | hb
  · rw [band_front hd hd' hb, sub_self, Pile.spot, ite_eq_right (fun h => hb.ne h.1)]
    exact Near.refl _
  have flight := slides hd hp ht hy
  refine (band_tail hf hd hd' hb hp ht hy
    (flight.reg.ni.mono qBand.uIcc_dom)).trans ?_
  rw [Pile.spot, Pile.spot]
  split
  · exact (flight.compare hf).scale (charm_cost p k)
  rw [zero_mul]
  exact Near.refl _

omit hd hd' hp hf [Params] [FarApart] [MovingLoop] [Wind] [Layout] [Skyline]
  [ChargingGeometry.Selected] [SkylineLaw] [Choir] [Protocol] [Meter] [Room]
  [MeterLaw] [Play] [Riff] [PlayPrice] [RiffLaw] [Engine] [EngineSpec] [Choir.Law]
  [Mallet] [ChargingGeometry.Ray] [Finale] [ProtocolLaw] [BankJump] [EngineLaw] in
lemma stationary : Paused p.1 p.1 :=
  have a := ChargingGeometry.after_calm
    (le_trans (by norm_num [ChargingGeometry.calm]) ht)
  .inr (.inr ⟨a, a⟩)

lemma bar_compare :
    Near (bar d σ k p - bar d' σ k p) (forecast f k p) := by
  have vol :=
    (((volume_pay (d := d) (σ := σ) (k := k) hp).sub
      (volume_pay (d := d') (σ := σ) hp)).sub (Pile.pays_spot (forecast f k p))).bound
      (show 0 ≤ splice from Real.exp_nonneg _)
      (fun _ _ _ => band_compare hf hd hd' hp ht)
  rw [bar_eq, bar_eq, rim_front hd hd', sub_sub_sub_cancel_right, add_sub_add_comm]
  have rim : Near (rimAt d k p .last - rimAt d' k p .last) 0 := by
    rw [Near, sub_zero]
    exact rim_compare hp hd hd' (synchronized hd hd') (stationary ht)
  simpa only [add_zero] using Near.add vol rim

omit hp ht

theorem signal_compare (k) (t) (ht : t ∈ hours.dom) (hc : 2 / 3 ≤ t) :
    Near (signal d σ (k + 1) t - signal d' σ (k + 1) t) (sweep f k (t - 1)) := by
  have cal : ChargingGeometry.calm ≤ t := le_trans (by norm_num [ChargingGeometry.calm]) hc
  change Near (signal d (blend front σ f).1 _ _ - signal d' (blend front σ 0).1 _ _) _
  rw [signal_arc hd ht cal, signal_arc hd' ht cal, ← intervalIntegral_sub
    ((hook_ni ht).mono (subset_univ _)) ((hook_ni ht).mono (subset_univ _))]
  refine Near.integral (by rw [sub_zero, Room.len_neck ChargingGeometry.join_lt_calm.le])
    (((hook_ni ht).sub (hook_ni ht)).mono (subset_univ _))
    ((ni_part _ _ _).mono (subset_univ _)) (fun z _ => ?_)
  rw [← free cal]
  exact bar_compare hf hd hd' (point ht _) hc

end

lemma results : SignalLaw where
  reg h _ := reg_signal h
  disc := signal_disc
  jet := signal_jet
  close := signal_compare

end Pricing

public theorem signalStep :
    WStep (EngineLaw EngineSpec MeterLaw RiffLaw Finale PlayPrice MovingLoop.Room
      Choir.Law ProtocolLaw SkylineLaw)
      (: SignalLaw) := by
  filter_upwards with _
  intros
  exact Pricing.results

end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
