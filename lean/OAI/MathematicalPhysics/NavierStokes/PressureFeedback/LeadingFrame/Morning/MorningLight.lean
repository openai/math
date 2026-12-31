module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Morning.Call
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.WeightedContraction
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.GaugeEstimate
import OAI.Analysis.AsymptoticField.Regular
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ActiveTimeNeighborhoods
import OAI.Analysis.AsymptoticField.RawContraction


open OAI.Analysis.AsymptoticField
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LeadingFrame.Morning

open Analysis.AsymptoticField MovingDomain HarmonicTransfer Cadence ApertureScript Orr
open ClockAgreement NonlinearStack Stamp Tickets Set
open RP (world)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

open Matrix

/-! ## Short stroke -/

section

open Filter Topology

variable [Scale]

abbrev Stream := 𝓡 × AsymptoticVector3 → AsymptoticVector3

section

wvariable Foyer FarApart

variable (U : Stream)

/-- Fix a label. -/
abbrev atX (x : AsymptoticVector3) : 𝓡 → AsymptoticVector3 := fun t => U (t, x)

abbrev prim : Stream := fun z => intervalIntegral ferry.a z.1 (atX U z.2)

lemma integrate {U : Stream} (hf : MovingDomain.HasLineExtensionBound joint U) :
    MovingDomain.HasLineExtensionBound joint (prim U) :=
  (short.prim ferry_ok.start hf.loan).filed

/-! ### Picard for a contraction in column prices -/

def Fee (r : ℝ) : Prop :=
  ∀ x ∈ landO, ∀ t ∈ ferry.D, Priced ferry.river (atX U x) t r

variable {U} {r : ℝ}

lemma some_fee (file : MovingDomain.HasLineExtensionBound joint U) : ∃ r, 0 ≤ r ∧ Fee U r := by
  obtain ⟨r, h⟩ := file
  obtain ⟨a, ha, low⟩ := ferry_ok.uniform
  exact ⟨_, div_nonneg h.nonneg ha.le, fun x hx t ht i =>
    ((norm_le_pi_norm (U (t, x)) i).trans (h.bound ⟨ht, hx⟩)).trans
      ((div_mul_cancel₀ r ha.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (low t ht i) (div_nonneg h.nonneg ha.le)))⟩

lemma ceiling (h : Fee U r) (hr : 0 ≤ r) (z) (hz : z ∈ joint.dom) : ‖U z‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).mpr fun i =>
    have one : 1 ≤ ferry.river.Y z.1 :=
      (one_le_pow₀ ferry_ok.one_lt.le).trans (le_max_right ..)
    (h _ hz.2 _ hz.1 i).trans (mul_le_of_le_one_right hr
      (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
        (ferry_ok.one_le _ hz.1) (liftCost_range one i).1)))

lemma picard (f : Stream → Stream)
    (hf : ∀ U, MovingDomain.HasLineExtensionBound joint U →
      MovingDomain.HasLineExtensionBound joint (f U))
    (contract : ∀ {U V r}, MovingDomain.HasLineExtensionBound joint U →
      MovingDomain.HasLineExtensionBound joint V → Fee (U - V) r → 0 ≤ r →
      Fee (f U - f V) (r / ferry.river.b)) :
    ∃ U, MovingDomain.HasLineExtensionBound joint U ∧ EqOn U (f U) joint.dom := by
  have z : MovingDomain.HasLineExtensionBound joint
    (0 : Stream) := (LineExtensionBound.zero _).filed
  obtain ⟨r, nn, h⟩ := some_fee (hf _ z)
  have bp := zero_lt_one.trans ferry_ok.one_lt
  suffices ∃ U : Stream, MovingDomain.HasLineExtensionBound joint U ∧
    Fee U r ∧ EqOn (f U) U joint.dom from
    this.imp fun _ d => ⟨d.1, d.2.2.symm⟩
  refine raw_contraction ?_ (C := 1) (D := joint.dom)
    (fun _ _ hr h z hz => (ceiling h hr z hz).trans_eq (one_mul _).symm) ?_
    z hf ?_ nn h (inv_nonneg.mpr bp.le) (inv_lt_one_of_one_lt₀ ferry_ok.one_lt)
    (fun _ _ _ u v hr d => by rw [← div_eq_mul_inv]; exact contract u v d hr)
  · exact fun _ _ _ _ u v e x hx t ht i =>
      um_sub (u _ hx _ ht i) ((v _ hx _ ht i).trans
        (mul_le_mul_of_nonneg_right e (ferry_ok.bare_pos ht i).le))
  · exact fun _ _ _ u l x hx t ht i =>
      le_of_tendsto' (tendsto_pi_nhds.mp (l.tendsto_at (show (t, x) ∈ _ from ⟨ht, hx⟩)) i).norm
        (fun n => u n _ hx _ ht i)
  · exact fun _ u b _ l =>
      (LineExtensionBound.close
        (.of_forall fun n => reprice_joint (u n) nn (ceiling (b n) nn)) l
        tendsto_const_nhds).filed

end

wvariable RP.Calendar RP.Harp RP.BannerID BufferedCylinder.Day BufferedCylinder.Hall Material.Farm

/-- A call before replay. -/
structure Entry (c : Call) (m : ℕ) (P : AsymptoticVector3 → Path) : Prop where
  call : Called c
  state : State (before c.cue) c.slot.castSucc (m + 1) c.spin P

/-- Matching a short-sheet velocity to the clearance stroke. -/
def Match (c : Call) : Prop :=
  ∃ U : Stream, MovingDomain.HasLineExtensionBound joint U ∧
    ∀ x ∈ landO, EqOn (c.stroke x).n (atX U x) cmp.S ∧
      EqOn ((c.stroke x).l world.start) (atX (prim U) x) cmp.S

lemma Called.long_turn {c} (h : Called c) {x} (hx : x ∈ landO) :
    ClockAgreement.Turn world.U world.start (c.spin x) (fun t => (c.parent x t).1)
      (c.k x) (c.g x) (c.stroke x).n := by
  have t := h.clean x hx
  have tang := t.tangent
  rw [t.self] at tang
  exact (turn_iff ⟨fun _ ht v => by rw [t.spin _ ht, crossHat_mulVec]⟩).mpr tang

namespace Entry
variable {m : ℕ} (c : Call) (P : AsymptoticVector3 → Path)

/-! ### Short-stroke equation -/

abbrev pusher (z : 𝓡 × AsymptoticVector3) := (c.flag z.2).push (P z.2 z.1).1

abbrev ink (x : AsymptoticVector3) := (c.shot x).stroke (P x)

/-- The L matrix. -/
abbrev Kinetic (z : 𝓡 × AsymptoticVector3) := react (P z.2) (c.k z.2) z.1

def rhs (x : AsymptoticVector3) (t : 𝓡) (l : AsymptoticVector3) :=
  Kinetic c P (t, x) *ᵥ (c.g x - c.B x *ᵥ l)

/-- RHS of short retarded equation on one label. -/
def move (x) (u : 𝓡 → AsymptoticVector3) (t : 𝓡) :=
  rhs c P x t (intervalIntegral ferry.a t u)

/-- RHS on stream space. -/
def apply (U : Stream) : Stream :=
  fun z => move c P z.2 (atX U z.2) z.1

def child (U : Stream) (x : AsymptoticVector3) : Path :=
  let s := ink c P x (atX U x)
  fun t => (s.child ferry.a t, s.rate ferry.a (fun t => (P x t).2) t)

variable {c P} (h : Entry c m P)
variable {U : Stream} {x : AsymptoticVector3}

include h

lemma leak (hx : x ∈ landO) : Leakage (c.B x) ferry.m.e :=
  ⟨h.call.tiny.bound hx, fun _ _ => crossHat_block (h.call.flat _ hx)⟩

lemma valid {z} (hz : z ∈ joint.dom) : (pusher c P z).Valid :=
  (h.call.axis hz.2).valid.push ((h.state.short _ hz.2).det _ hz.1)

wvariable Foyer FarApart

section

/-! ### Filing L on the short sheet -/

lemma kinetic [MeterLaw] : MovingDomain.HasLineExtensionBound joint (Kinetic c P) := by
  have f := h.state.filed.loan.fst
  have r := (flag_fee c.lane).comp dawn.place
  have y : MovingDomain.LineExtensionBound joint (pusher c P) _ :=
    ((f.mulVec r.fst.fst).prod (f.mulVec r.fst.snd)).prod (f.mulVec r.snd)

  -- Denominators: meter on the short pose bundled jointly.
  have day := (MeterLaw.get Foyer.timed).day (Foyer.players c.lane) h.state.visits
  have nn := (day _ ferry_ok.start).1.nonneg
  have d := joint_fee nn
    ((GramTriple.reg_D.inv (fun _ hf => (GramTriple.Valid.D_pos hf).ne')).ni.comp y.ni
      (fun _ => h.valid))
    (fun t ht => (day t ht).1)
  have q := joint_fee nn
    ((GramTriple.reg_q.inv (fun _ hf => (GramTriple.Valid.q_pos hf).ne')).ni.comp y.ni
      (fun _ => h.valid))
    (fun t ht => (day t ht).2)
  have D := d.mul d
  have Q : MovingDomain.LineExtensionBound joint (fun z => (pusher c P z).shape.Q) _ :=
    (q.mul q).congr fun _ _ => Wire.readQ _

  have w : MovingDomain.LineExtensionBound joint (fun z => spanRow (c.flag z.2) (pusher c P z)) _ :=
    (r.fst.fst.sub (((y.snd.dot y.fst.fst).mul D).smul r.snd)).congr
      fun _ _ => by rw [spanRow, GramTriple.axial,
        div_eq_mul_inv, ← GramTriple.D_sq, ← inv_pow, sq]; rfl
  exact ((D.smul (r.snd.vecMulVec r.snd)).add (Q.smul (w.vecMulVec w))).filed.congr
    fun z hz => L_factors (s := ink c P z.2 0) (h.call.axis hz.2)
      ((h.state.short _ hz.2).det _ hz.1)

lemma preserves [MeterLaw] (hf : MovingDomain.HasLineExtensionBound joint U) :
    MovingDomain.HasLineExtensionBound joint (apply c P U) := by
  have g : MovingDomain.HasLineExtensionBound lotO c.g :=
    ((h.call.fee.mul (LineExtensionBound.const _ PolarPhase.P.α⁻¹)).smul
      (LineExtensionBound.const _ (asymptoticUnitVec 2))).filed.congr
      fun x _ => by
        change (c.signal x / PolarPhase.P.α) • asymptoticUnitVec 2 = _
        rw [div_eq_mul_inv]
  exact (h.kinetic.loan.mulVec ((g.loan.comp dawn.place).sub
    ((h.call.tiny.comp dawn.place).mulVec (integrate hf).loan))).filed

end

/-! ### Picard -/

section

variable {u v : 𝓡 → AsymptoticVector3}

omit h [RP.Harp] [RP.BannerID] in
lemma difference {t} (hu : NearlyInternalOn u ferry.D)
    (hv : NearlyInternalOn v ferry.D) (ht : t ∈ ferry.D) :
    move c P x u t - move c P x v t =
      -(Kinetic c P (t, x) *ᵥ (c.B x *ᵥ intervalIntegral ferry.a t (fun s => u s - v s))) := by
  have sub := ferry_ok.uIcc ht
  rw [move, move, rhs, rhs, ← mulVec_sub, ← mulVec_neg,
    intervalIntegral_sub (hu.mono sub) (hv.mono sub), mulVec_sub (c.B x), neg_sub,
    sub_sub_sub_cancel_left]

variable [Geo.SectorTheory]

lemma contract {V : Stream} {r : ℝ} (hu : MovingDomain.HasLineExtensionBound joint U)
    (hv : MovingDomain.HasLineExtensionBound joint V)
    (f : Fee (U - V) r) (hr : 0 ≤ r) :
    Fee (apply c P U - apply c P V) (r / ferry.river.b) := by
  intro x hx t ht i
  have a := (hu.comp (dawn.row hx)).ni
  have b := (hv.comp (dawn.row hx)).ni
  change ‖(move c P x (atX U x) t - move c P x (atX V x) t) i‖ ≤ _
  rw [difference a b ht]
  exact (h.state.short x hx).shrink (Budget.P.c_le _) ferry_ok _ (h.leak hx) Budget.P.tiny.2
    (a.sub b) ht (fun _ hs => f x hx _ (ferry_ok.uIcc ht hs)) hr i

lemma solve [MeterLaw] :
    ∃ U, MovingDomain.HasLineExtensionBound joint U ∧ EqOn U (apply c P U) joint.dom :=
  picard _ (fun _ => h.preserves) h.contract

lemma unique (hx : x ∈ landO) (hu : NearlyInternalOn u ferry.D) (hv : NearlyInternalOn v ferry.D)
    (fu : EqOn u (move c P x u) ferry.D) (fv : EqOn v (move c P x v) ferry.D) :
    EqOn u v ferry.D :=
  fun _ ht => sub_eq_zero.mp <|
    (h.state.short x hx).no_feedback (k := c.k x) (Budget.P.c_le _) (h.leak hx)
      Budget.P.tiny.2 (hu.sub hv) ferry_ok (fun _ hs => by
        rw [fu hs, fv hs]
        exact difference hu hv hs) _ ht

end

/-! ### Certification for Agreement and short tilt step -/

lemma child_file (hf : MovingDomain.HasLineExtensionBound joint U) :
    MovingDomain.HasLineExtensionBound joint (fun z => child c P U z.2 z.1) := by
  have k := (dual_fee c.lane).2.1.comp dawn.place
  have s := h.state.filed.loan
  have H := (LineExtensionBound.const _ 1).add ((integrate hf).loan.vecMulVec k)
  have N := s.fst.mulVec hf.loan
  exact ((s.fst.matMul H).prod ((s.snd.matMul H).add (N.vecMulVec k))).filed

wvariable RP.Anchored Geo.SectorTheory

lemma certify [StepAPI] (hf : MovingDomain.HasLineExtensionBound joint U)
    (eq : EqOn U (apply c P U) joint.dom)
    (hx : x ∈ landO) :
    ferry.Pass c.cue (P x) (child c P U x) (c.shot x) (atX U x) ∧
    (EqOn (c.stroke x).n (atX U x) cmp.S ∧
      EqOn ((c.stroke x).l world.start) (atX (prim U) x) cmp.S) ∧
    Agreement cmp m (c.after x) (fun t => (route c.slot.succ x t).1)
      (fun t => (child c P U x t).1) := by

  -- The velocity is regular in time, and is the unique turn.
  have proxy : (ink c P x 0).Good ferry.D :=
    { unique := ferry_ok.raw.uniqueDiffOn
      ord := ferry_ok.convex
      reg := (h.state.short x hx).reg.fst
      det := (h.state.short x hx).det
      nreg := RegularOn.const _
      tan := fun _ _ => dotProduct_zero _ }
  have fixed : EqOn (atX U x) (move c P x (atX U x)) ferry.D :=
    fun t ht => @eq (t, x) ⟨ht, hx⟩
  let l := atX (prim U) x
  let f := fun p : 𝓡 × AsymptoticVector3 => rhs c P x p.1 p.2
  have hf' : RegularOn f (ferry.D ×ˢ univ) :=
    (proxy.L_reg.comp RegularOn.id.fst (fun _ hp => hp.1)).mulVec
      ((RegularOn.const _).sub ((RegularOn.const _).mulVec RegularOn.id.snd))
  have hl : RegularOn l ferry.D := by
    have ni : NearlyInternalOn l ferry.D :=
      (short.prim_ni ferry_ok.start hf.ni).comp (dawn.row hx).ni (dawn.row hx).maps
    refine ni.regularOn_ode hf' fun t ht => ?_
    change HasDerivWithinAt _ (move c P x (atX U x) t) _ _
    rw [← fixed ht]
    exact (short.prim_deriv ferry_ok.start hf.ni (p := (t, x)) ⟨ht, hx⟩).hasDerivWithinAt
  have reg : RegularOn (atX U x) ferry.D :=
    (hf'.comp (RegularOn.id.prod hl) (fun _ ht => ⟨ht, trivial⟩)).congr fixed

  have normal {n} := (h.call.represents hx).turn (g := c.g x) (n := n) proxy ferry_ok.start
  have turn := (normal reg).mpr (fun _ ht => fixed ht)

  -- Agreement synchronizes velocity and primitive, and propagates.
  have net := h.call.long_turn hx
  rw [long_domain, long_start] at net
  obtain ⟨e, e', ag⟩ := (h.state.agreement x hx).step (h.call.licensed hx) net turn fun _ t =>
    h.unique hx t.reg.ni reg.ni (fun _ ht => (normal t.reg).mp t _ ht) fixed
  have ticket := (h.call.clean x hx).pass
  suffices ferry.Pass c.cue (P x) (child c P U x) (c.shot x) (atX U x) by
    rw [long_start, ← h.call.step x hx]
    refine ⟨this, ⟨e, fun _ ht => e' _ ht⟩, ag.congr (fun t ht => ?_) (fun _ _ => rfl)⟩
    rw [← long_start]
    exact congrArg Prod.fst (ticket.cast.step t (long_domain.ge ht)).symm

  -- Transfer the static hypotheses from the long ticket,
  -- then invoke tilt step. Temporal hypotheses trivial (no time rays).
  refine PaidRoute.step ferry_ok {
    toWear := h.state.short x hx
    toAimed := ticket.cast.toAimed
    gap := ticket.cast.gap
    en := ticket.cast.en
    tiny := ticket.cast.tiny
    room := ticket.cast.room
    good := { proxy with nreg := reg, tan := turn.tan }
    equation := ⟨_, (h.leak hx).size, (h.leak hx).block, fun _ ht => fixed ht⟩
    filed t _ w hw := by
      rw [show w = 0 from hw]
      simp only [mul_zero, add_zero]
      exact (LineExtensionBound.const ..).filed
    step _ _ := rfl
  } ticket.strength ?_
  intro _ _ _ _ w hw
  rw [show w = 0 from hw]
  simp only [zero_mul, abs_zero, norm_zero]
  exact ⟨fun _ hc => by simpa using fixed_le.mpr (zero_lt_one.trans hc).le,
    fun _ => (inv_nonneg.mpr Budget.P.b_pos.le).trans Budget.P.eta.1⟩

/-- Through the call, with velocity match on the suffix. -/
theorem replay [MeterLaw] [StepAPI] :
    Match c ∧ ∃ P', State (afterCue c.cue) c.slot.succ m c.after P' := by
  obtain ⟨U, hf, eq⟩ := h.solve
  have ctf {x} (hx : x ∈ landO) := h.certify hf eq hx
  exact ⟨⟨U, hf, fun _ hx => (ctf hx).2.1⟩, child c P U, {
    flex := h.call.flex
    long _ hx := (h.call.clean _ hx).pass.next
    short _ hx := (ctf hx).1.next
    filed := h.child_file hf
    agreement _ hx := (ctf hx).2.2
    close _ hx _ hy dir _ ht :=
      let p := h.state.close _ hx _ hy dir
      ((ctf hx).1.pair ferry_ok (ctf hy).1 (h.call.near _ hx _ hy dir)
        (fun v hv _ => p v hv) ht (p _ ht)).1
  }⟩

end Entry

end

/-! ## Cheap transmission -/

section

wvariable Foyer

abbrev ST := 𝓡 × AsymptoticVector3
lemma runs : foyer.Good := (Foyer.players 0).good

/-- Active fee plus one time derivative. -/
abbrev Charge {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {Y₀ : ℕ → Type} [Model Y Y₀] (f : ST → Y) (a : ℝ) :=
  MovingDomain.Duty runs.ok {fun _ => (1, 0)} f a

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {Y₀ : ℕ → Type} [Model Y Y₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] {A : ℝ}

lemma cost {f g : ST → Y} (hf : MovingDomain.LineExtensionBound foyer.sheet f A)
    (hg : MovingDomain.LineExtensionBound foyer.sheet g A)
    (d : ∀ p ∈ foyer.sheet.dom, HasDerivAt (fun t => f (t, p.2)) (g p) p.1) :
    Charge f A :=
  (timed_of_hasDerivAt runs hf le_rfl d hg).bridge _

lemma pin {f : AsymptoticVector3 → Y}
    (h : MovingDomain.LineExtensionBound lotO f A) : Charge (fun p => f p.2) A :=
  cost (h.comp foyer.place)
    ((LineExtensionBound.zero _).mono h.nonneg) fun p _ => hasDerivAt_const p.1 (f p.2)

/-- Active fee from day fee if also matched to something short-filed. -/
lemma lift {f g : ST → Y} (hf : MovingDomain.HasLineExtensionBound joint f) (ha : 0 ≤ A)
    (eq : EqOn g f foyer.sheet.dom)
    (day : ∀ x ∈ landO, ∀ t ∈ foyer.time.dom, ∀ w ∈ foyer.time.dir t,
      Fare (fun z => g (t + z * w, x)) A) :
    MovingDomain.LineExtensionBound foyer.sheet g A := by
  have sub : foyer.time.dom ⊆ ferry.D := fun _ ht => Foyer.timed.era.sub' (short_mem ht)
  have ni : NearlyInternalOn g foyer.sheet.dom := (hf.ni.mono (prod_mono sub Subset.rfl)).congr eq
  have row x (hx : x ∈ landO) : MovingDomain.LineExtensionBound foyer.time (fun t => g (t, x)) A :=
    LineExtensionBound.mk' ha (ni.comp (foyer.row hx).ni (foyer.row hx).maps)
      fun t w hr => day x hx t hr.mem w (hr.mem_dir runs.time)
  exact Run.both ha ni row fun _ ht =>
    reprice ((hf.comp (dawn.atTime (sub ht))).congr fun _ hx => eq ⟨ht, hx⟩) ha
      fun x hx => (row x hx).bound ht

end

wvariable RP.Anchored

lemma in_main {t} (ht : t ∈ foyer.time.dom) : t ∈ world.U :=
  long_domain.ge (Foyer.timed.era.sub (short_mem ht))

wvariable RP.Harp RP.BannerID

section
variable {c : Call} (h : Called c) {x : AsymptoticVector3}
include h

abbrev coarse := price 360 ^ 4

/-! ### Long velocity and primitive: coarse -/

lemma Called.day (hx : x ∈ landO) (t) (ht : t ∈ foyer.time.dom)
    (w) (hw : w ∈ foyer.time.dir t) :
    Fare (fun z => (c.stroke x).l world.start (t + z * w)) coarse ∧
    Fare (fun z => (c.stroke x).n (t + z * w)) coarse := by
  have col (f : 𝓡 → AsymptoticVector3) (hf : Fare (fun z => vecMulVec (f z) (c.k x)) coarse) :
      Fare f coarse :=
    (hf.col 2).congr fun z _ => funext fun i => by
      change f z i = f z i * c.k x 2
      rw [h.top hx, mul_one]
  have p := ((h.clean x hx).pass.kick.day t (in_main ht) w hw).2
  exact ⟨col _ p.2.1, col _ p.1⟩

wvariable Rinsed

lemma Called.primitive [FarApart] (m : Match c) :
    Charge (fun p => (c.stroke p.2).l world.start p.1) coarse := by
  have hn : 0 ≤ coarse := by unfold coarse; tfast
  obtain ⟨U, file, eq⟩ := m
  refine cost (lift (integrate file) hn
      (fun _ hp => (eq _ hp.2).2 (short_mem hp.1))
      (fun _ hx t ht w hw => (h.day hx t ht w hw).1))
    (lift file hn
      (fun _ hp => (eq _ hp.2).1 (short_mem hp.1))
      (fun _ hx t ht w hw => (h.day hx t ht w hw).2)) (fun p hp => ?_)
  have ht := in_main hp.1
  have g := (h.clean _ hp.2).good
  exact (hasDerivWithinAt_intervalIntegral g.ord g.nreg.ni Rinsed.ok.start ht).hasDerivAt
    (Rinsed.ok.raw.mem_nhds ht)

end

variable [FarApart]

/-! ### Projector -/

omit [RP.Anchored] in
lemma Called.proj {c : Call} (h : Called c) :
    Charge (fun p => Stroke.projector (c.k p.2)) (price 334) := by
  have k : MovingDomain.LineExtensionBound lotO c.k (price 333) := (dual_fee c.lane).2.1
  -- k is close to vertical, even in arc fee.
  have e : MovingDomain.LineExtensionBound lotO
    (fun x => c.k x - asymptoticUnitVec 2) (‖PolarPhase.P.α‖ * price 333) := by
    refine ((LineExtensionBound.const _ _).smul
      (dual_fee c.lane).1).neg.congr fun x hx => ?_
    have f := h.garb x hx
    change (c.flag x).ky - _ = _
    rw [← f.toTilt.hook, hook, f.tilt, sub_right_comm, sub_self, zero_sub]
  have i : MovingDomain.LineExtensionBound lotO (fun x => (c.k x ⬝ᵥ c.k x)⁻¹) 1 := by
    refine LineExtensionBound.mk' zero_le_one ((k.dot k).ni.inv fun x hx =>
      (asymptoticVector_dot_self_pos (h.axis hx).nonzero).ne') fun x v r => ?_
    have f := h.garb x r.mem
    have lt : ‖PolarPhase.P.α‖ * price 333 < ‖(asymptoticUnitVec 2 : AsymptoticVector3)‖ := by
      rw [← f.tilt, f.x, norm_asymptoticUnitVec]
      tfast
    refine ((Keel.const _).perturb (e.fare r) lt).dot_inv.mono ?_
    simpa using inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) (by
      simpa [h.top r.mem] using norm_le_pi_norm (c.k x) 2))
  exact pin (((LineExtensionBound.const _ 1).sub
    (i.smul (k.vecMulVec k))).mono (by rw [norm_one]; tfast))

/-! ### Timed legs -/

variable [MeterLaw]

wvariable Rinsed

namespace Entry

variable (c : Call)

abbrev R (p : ST) := c.flag p.2
abbrev Y (p : ST) := (R c p).push (c.parent p.2 p.1).1

abbrev fee := price 336

variable {m : ℕ} {P : AsymptoticVector3 → Path} {c} (h : Entry c m P)
include h

lemma session_cost : registerP.Charges foyer
    (fun x => registerP.sit (c.flag x) (c.parent x)) :=
  (MeterLaw.get Foyer.timed).loans (h.state.session _)

lemma leg (v : AsymptoticVector3 → AsymptoticVector3)
    (hv : MovingDomain.LineExtensionBound foyer.sheet
    (fun p => (c.parent p.2 p.1).1 *ᵥ v p.2) fee) :
    Charge (fun p => (c.parent p.2 p.1).1 *ᵥ v p.2) (fee ^ 2) := by
  have g : MovingDomain.LineExtensionBound foyer.sheet
    (fun p => A (c.parent p.2 p.1)) fee := h.session_cost.grad
  refine cost (hv.mono (by tfast)) ((g.mulVec hv).mono (by rw [sq])) fun p hp => ?_
  have r := h.state.long _ hp.2
  have ht := in_main hp.1
  rw [mulVec_mulVec, A_frame (r.det _ ht)]
  simpa using (hasDerivWithinAt_cmulVec (r.deriv _ ht).hasDerivWithinAt
    (hasDerivWithinAt_const _ univ (v p.2)))

lemma post : Charge (fun p => (Y c p).d) (fee ^ 2) :=
  h.leg (fun x => (c.flag x).d) h.session_cost.d

lemma mast : Charge (fun p => (Y c p).x) (fee ^ 2) :=
  h.leg (fun x => (c.flag x).x) h.session_cost.x

/-! ### L and response -/

/-- Convenient model for the long stroke; equal on land. -/
abbrev s (c : Call) (x : AsymptoticVector3) := (c.shot x).stroke (c.parent x) (c.stroke x).n

omit [MeterLaw] [FarApart] [Rinsed] [CoupledStages.StageGeometry] in
lemma det {p} (hp : p ∈ foyer.sheet.dom) : ((s c p.2).F p.1).det = 1 :=
  (h.state.long _ hp.2).det _ (in_main hp.1)

lemma response :
    Charge (fun p => (s c p.2).L p.1) (price 337) ∧
    Charge (fun p => (s c p.2).L p.1 *ᵥ c.g p.2) (price 337) := by
  obtain ⟨m, a, -, q⟩ := Almanac.body (S := foyer.sheet) (Y c)
    (fun _ hp => (h.call.axis hp.2).valid.push (h.det hp)) (by tfast)
    h.post h.mast h.session_cost.iD h.session_cost.iq
  have f := pin (flag_fee c.lane)
  have d := m.mul m
  have Q : Charge (fun p => (Y c p).shape.Q) _ :=
    (q.mul q).congr fun _ _ => Wire.readQ _
  have w : Charge (fun p => spanRow (R c p) (Y c p)) _ :=
    f.fst.fst.sub (a.smul f.snd)
  constructor
  · exact (((d.smul (f.snd.vecMulVec f.snd)).add (Q.smul (w.vecMulVec w))).mono (by tfast)).congr
      fun p hp => L_factors (s := s c p.2) (h.call.axis hp.2) (h.det hp)
  · refine (((pin h.call.fee).smul (Q.smul w)).mono (by tfast)).congr fun p hp =>
      ((h.call.axis hp.2).instant_g (s := s c p.2) (h.det hp)).trans (congrArg (· • _) ?_)
    change ((c.signal p.2 / PolarPhase.P.α) • asymptoticUnitVec 2) ⬝ᵥ (c.flag p.2).x = _
    rw [smul_dotProduct, asymptoticUnitVec_dotProduct, (h.call.garb _ hp.2).tilt,
      smul_eq_mul, div_mul_cancel₀ _ alpha_ne]

/-- Long velocity: use the tiny B in the equation. -/
lemma velocity (m : Match c) :
    Charge (fun p => (s c p.2).n p.1) (price 337.1) := by
  have v := h.response
  have cost := (pin h.call.tiny).mulVec (h.call.primitive m)
  refine ((v.2.sub (v.1.mulVec cost)).mono (by tfast)).congr fun p hp => ?_
  have clean := h.call.clean _ hp.2
  have g : (s c p.2).Good world.U := clean.pass.cast.good
  have eq := ((h.call.represents hp.2).turn (g := c.g p.2) g Rinsed.ok.start g.nreg).mp
    (h.call.long_turn hp.2) _ (in_main hp.1)
  rw [mulVec_sub] at eq
  exact eq

/-! ### Tangential columns only -/

abbrev total := price 338.5

wvariable RP.Hosted

theorem light (m : Match c) :
    c.clearance.Light foyer pierO.scroll.a RP.desk.U (rateH RP.desk) := by
  rw [← RP.Anchored.U, show rateH RP.desk = total by rw [Foyer.desk]; rfl]
  have same {x} (hx : x ∈ landO) : c.clearance.stroke x = s c x := (h.call.clean _ hx).self

  -- For F itself use a cheaper substitute, exact on the plane.
  obtain ⟨x, -, d⟩ := dual_fee c.lane
  have stand : Charge (fun p => substitute (R c p) (Y c p)) (price 337) :=
    ((h.mast.vecMulVec (pin x)).add (h.post.vecMulVec (pin d))).mono (by tfast)
  have proj := h.call.proj

  exact {
    start := (show world.start ≤ _ by
      rw [RP.Anchored.start]
      exact RP.Hosted.desk_world.timing.before)
    launch := Rinsed.ok.start
    good := fun _ hx => (h.call.clean _ hx).good
    solver := fun _ hx => (h.call.clean _ hx).solver
    area := Duty.timed <| ((stand.matMul proj).mono (by tfast)).congr fun p hp => by
      rw [Clearance.tangents, Clearance.plaque, same hp.2]
      exact (substitute_proj (h.call.axis hp.2) _).symm
    L := Duty.timed <| (h.response.1.mono (by tfast)).congr
      fun _ hp => congrArg (fun s : Stroke => s.L _) (same hp.2)
    K := ((h.post.loan.cross h.mast.loan).neg.mono (by tfast)).congr fun p hp => by
      dsimp only
      rw [same hp.2]
      have axis := h.call.axis hp.2
      refine ((axis.valid.push_ky (h.det hp)).symm.trans (ky_area _ (h.det hp))).trans ?_
      rw [(h.call.garb _ hp.2).angle, neg_one_smul]
      rfl
    N := Duty.timed <| ((stand.mulVec (h.velocity m)).mono (by tfast)).congr fun p hp => by
      dsimp only
      rw [same hp.2]
      exact (substitute_eq (h.call.axis hp.2)
        ((h.call.long_turn hp.2).tan _ (in_main hp.1)) _).symm
    small := Duty.timed <|
      (((proj.matMul (pin h.call.tiny)).matMul proj).mono (by tfast)).congr fun p hp => by
        rw [Clearance.coupling, Clearance.plaque, same hp.2]
        exact ((h.call.represents hp.2).coupling (fun _ =>
          (congrArg (· *ᵥ _) ((h.call.clean _ hp.2).spin _ (in_main hp.1))).trans
            (crossHat_mulVec ..))).symm
  }

end Entry
end

/-! ## Both strokes -/

public theorem guests [PolarPhase.Kit] [StepAPI] [Geo.SectorTheory] :
    WStep (FarApart GridOK ReferenceMotion.Days ReferenceMotion.Plate.Static
      Playbill.Opened Playbill.Playback Geo.Ghost.Premium Forks
      GhostAgreement RP.Anchored RP.Ink RP.Hosted Foyer Rinsed MeterLaw)
      (: Guests) := by
  filter_upwards with p
  intros
  have e : Entry first 127 _ := ⟨calls_first, begin⟩
  obtain ⟨v, _, state⟩ := e.replay
  have d : Entry second 126 _ := ⟨calls_second, state⟩
  obtain ⟨w, _, result⟩ := d.replay
  exact ⟨⟨_, fun i => ⟨result.session i, result.finish i⟩⟩, e.light v, d.light w⟩

end PressureFeedback.LeadingFrame.Morning

end

end OAI.MathematicalPhysics.NavierStokes
