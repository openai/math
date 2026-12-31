module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Debut
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Entry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RunOps
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Comparisons
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Emulsion


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LeadingFrame.Morning

open Analysis.AsymptoticField MovingDomain HarmonicTransfer Cadence ApertureScript Orr
open ClockAgreement NonlinearStack Stamp Tickets Set
open RP (world)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

/-! ## Matrix formulas -/

section
open Matrix Stroke

variable [Scale]
variable {s : Stroke} {R : GramTriple} {g : AsymptoticVector3}

/-- The second Gram-Schmidt vector, in the label frame. -/
def spanRow (R Y : GramTriple) := R.x - Y.axial Y.x • R.d

lemma L_factors {t : 𝓡} (p : Axis R s.k g) (hd : (s.F t).det = 1) :
    let Y := R.push (s.F t)
    let w := spanRow R Y
    s.L t = (Y.D⁻¹ * Y.D⁻¹) • vecMulVec R.d R.d + Y.shape.Q • vecMulVec w w := by
  dsimp only [spanRow]
  refine ext_iff_mulVec.mpr fun v => ?_
  rw [p.L_vec hd, add_mulVec, smul_mulVec, smul_mulVec,
    GramTriple.outer_mulVec, GramTriple.outer_mulVec,
    smul_smul, smul_smul, ← sq, inv_pow]

/-- Matrix agreeing on tangent vectors (when Y is push of R). -/
def substitute (R Y : GramTriple) := vecMulVec Y.x R.kx + vecMulVec Y.d R.kd

lemma substitute_eq {k v : AsymptoticVector3} (p : Axis R k g)
    (hv : k ⬝ᵥ v = 0) (F : AsymptoticMatrix3) :
    substitute R (R.push F) *ᵥ v = F *ᵥ v := by
  rw [substitute, add_mulVec, GramTriple.outer_mulVec,
    GramTriple.outer_mulVec, GramTriple.push_x, GramTriple.push_d,
    ← mulVec_smul, ← mulVec_smul, ← mulVec_add, ← p.expansion hv]

lemma substitute_proj {k : AsymptoticVector3} (p : Axis R k g) (F : AsymptoticMatrix3) :
    substitute R (R.push F) * projector k = F * projector k :=
  ext_iff_mulVec.mpr fun _ => by
    rw [← mulVec_mulVec, substitute_eq p (projector_tan ..), mulVec_mulVec]

end

/-! ## The short run domain -/

section

section
variable [Params] [FarApart]

lemma early {j : Age} (hf : j.flex) :
    Budget.P.c j ≤ price 331 ∧ Budget.P.δ j ≤ piScale (-2.19) := by
  cases j
  all_goals first | exact hf.elim | constructor <;> tfast

end

wvariable BufferedCylinder.Day BufferedCylinder.Hall

abbrev cmp := pairP.comparison

/-- Route on short epoch. -/
def ferry : PaidRoute :=
  ⟨.P, cmp.a', ⟨cmp.U', fun _ => {0}⟩, d₁ shortP⟩

wvariable Material.Farm RP.Calendar

def dawn : Run AsymptoticVector3 := ⟨ferry.S, lotO⟩

/-- Short spatial sheet; no temporal directions needed. -/
abbrev joint := dawn.sheet

section
wvariable Foyer

omit [RP.Calendar] [Foyer] in
lemma tilt_ok [FarApart] : registerP.b ^ 3 * registerP.posted ≤ registerP.c.tilt := by
  change price 360 ^ 3 * price 331 ≤ price 437 ^ 3
  tfast

lemma short_mem {t} (ht : t ∈ foyer.time.dom) : t ∈ cmp.S :=
  Foyer.timed.suffix ((Foyer.players 0).active ht)

lemma ferry_ok [FarApart] : ferry.OK :=
  Seasons.ok _ Foyer.timed.part Foyer.timed.era.mem' Foyer.timed.deepShort (fun _ _ => rfl)
    fun _ ht w hw => by rw [show w = 0 from hw]; simp [ht]

lemma short [FarApart] : dawn.Short :=
  ⟨ferry_ok.raw, ferry_ok.convex, ferry_ok.diameter,
    fun _ ht _ hv => (ferry_ok.day _ ht _ hv).1⟩

end

/-! ## Charging spatial directions -/

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {A : ℝ}
  {f : 𝓡 × AsymptoticVector3 → Y}

/-- Joint filing from uniform fees for time slices. -/
lemma joint_fee (ha : 0 ≤ A) (hn : NearlyInternalOn f joint.dom)
    (h : ∀ t ∈ ferry.D, MovingDomain.LineExtensionBound lotO (fun x => f (t, x)) A) :
    MovingDomain.LineExtensionBound joint f A := by
  refine Run.both ha hn (fun x hx =>
    LineExtensionBound.mk' ha
      (hn.comp (dawn.row hx).ni (dawn.row hx).maps) fun t v hr => ?_) h
  have : v = 0 := hr.dir.elim id id
  rw [this]
  simp only [smul_zero, add_zero]
  exact (LineExtensionBound.const ..).mono ((h _ hr.mem).bound hx)

variable [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
wvariable Foyer

lemma reprice {g : AsymptoticVector3 → Y}
    (hg : MovingDomain.HasLineExtensionBound lotO g) (ha : 0 ≤ A)
    (h : ∀ x ∈ landO, ‖g x‖ ≤ A) :
    MovingDomain.LineExtensionBound lotO g A :=
  hg.improve_plate (Foyer.players 0).good.land
    (MovingDomain.cap_dilates (StressInverse.cap_linear ..)) ha h

lemma reprice_joint (hf : MovingDomain.HasLineExtensionBound joint f) (ha : 0 ≤ A)
    (h : ∀ p ∈ joint.dom, ‖f p‖ ≤ A) :
    MovingDomain.LineExtensionBound joint f A :=
  joint_fee ha hf.ni fun _ ht => reprice (hf.comp (dawn.atTime ht)) ha fun _ hx => h _ ⟨ht, hx⟩

end

/-! ## Tandem state -/

wvariable RP.Harp

abbrev route (i : Node 5) (x) := row x 0 i

/-- State after any initial segment of the two clearance shots.
Budget n for Agreement includes one extra test (integrated clock).
Long pose from the clearance ticket at zero. -/
structure State (j : Age) (i : Node 5) (n : ℕ)
    (b : AsymptoticVector3 → AsymptoticVector3) (P : AsymptoticVector3 → Path) : Prop where
  flex : j.flex
  long (x) (hx : x ∈ landO) : river.Garb j (route i x)
  short (x) (hx : x ∈ landO) : ferry.Garb j (P x)
  filed : MovingDomain.HasLineExtensionBound joint (fun p => P p.2 p.1)
  close (x) (hx : x ∈ landO) (y) (hy : y ∈ landO) (dir : y - x ∈ lotO.dir x) :
    ∀ t ∈ ferry.D, ferry.NearAt j (P x) (P y) t
  agreement (x) (hx : x ∈ landO) :
    Agreement cmp n (b x) (fun t => (route i x t).1) (fun t => (P x t).1)

variable {j : Age} {i : Node 5} {n : ℕ}
  {b : AsymptoticVector3 → AsymptoticVector3} {P : AsymptoticVector3 → Path}

wvariable Foyer

lemma State.visits [FarApart] (h : State j i n b P) : registerP.visits lotO P where
  runs x hx := (h.short x hx).toRuns
  price x hx _ ht := (h.short x hx).point ferry_ok (early h.flex).1 ht
  ni := h.filed.ni
  filed _ ht := h.filed.comp (dawn.atTime ht)
  shift _ hx _ hy d _ ht :=
    ((h.close _ hx _ hy d _ ht).inflate ferry_ok ht (early h.flex).2).frame

wvariable RP.Anchored

omit [RP.Harp] in
lemma long_domain : world.U = cmp.U :=
  RP.Anchored.U.trans ((congrArg _ Foyer.desk).trans Foyer.timed.same)

omit [RP.Harp] in
lemma long_start : world.start = cmp.a :=
  RP.Anchored.start.trans ((congrArg _ Foyer.desk).trans Foyer.timed.launch)

variable [FarApart]
wvariable Rinsed

/-- Poses priced on both routes give the session at every node. -/
lemma State.session (h : State j i n b P) (lane) :
    registerP.Session foyer (frameO lane) (route i) P := by
  have l x (hx : x ∈ landO) :
      Seed ⟨RP.desk.U, RP.desk.clock.width⟩ (d₁ nodeStar) (price 360 ^ 2) (price 331)
        (route i x) := by
    rw [← RP.Anchored.U]
    exact (h.long x hx).seed Rinsed.ok (early h.flex).1
  have init x (hx : x ∈ landO) : registerP.Initial (frameO lane x) (route i x) := by
    rw [Foyer.desk] at l
    exact ⟨(Foyer.players lane).tilt _ hx, (l x hx).toRuns,
      fun _ ht => (l x hx).point ht (Foyer.timed.wide_zero ht)⟩
  exact {
    toPlayers := Foyer.players lane
    initial := init
    air := fun x hx _ ht => (l x hx).day _ ht.1
    short := h.visits
    same := fun x hx =>
      Foyer.timed.matched (init x hx).runs (h.short x hx).toRuns (h.agreement x hx)
  }

/-- Payout at the final node (zero spin). -/
lemma State.finish (h : State .clock 4 (n + 1) 0 P) (lane) :
    registerP.Sync lotO (frameO lane) clearPath P :=
  fun x hx => (Almanac.fellow Foyer.timed tilt_ok ((h.session lane).initial _ hx)
    (h.short x hx).toRuns (h.agreement x hx) (dotProduct_zero _)).2

/-! ## Initial tandem -/

wvariable Playbill.Opened GhostAgreement StepAPI

open Geo.Ghost (path)

lemma begin : State .one 2 128 Tickets.spin (path shortP 0) where
  flex := trivial
  long _ hx := (Rinsed.clean _ hx).first.pass.cast.toWear
  short _ hx := by
    refine PaidRoute.Welcome.begin ferry_ok ?_ (fun _ _ => rfl) _ rfl
    refine PaidRoute.welcome ?_ (Foyer.early.seed _ hx)
    intro _ _ w hw
    rw [show w = 0 from hw, norm_zero]
    change 0 ≤ (price 352)⁻¹
    tfast
  filed := Foyer.early.filed
  close := Foyer.early.shift
  agreement x hx := by
    have hr := (Rinsed.clean x hx).root
    rw [Foyer.line, long_domain] at hr
    have hag := GhostAgreement.law Playbill.Opened.ghost 0 x (Foyer.land hx)
    simp only [Tickets.spin, Playbill.Show.spin, sub_self]
    exact hag.congr (fun _ ht => congrArg Prod.fst (hr ht).symm) (fun _ _ => rfl)

end

/-! ## Call issued to a clearance stroke -/

variable [Scale]

/-- Instruction to replay one of the clearances; spin before and after. -/
structure Call where
  slot : NonlinearStack.Slot 5
  cue : Cue
  lane : Fin 3
  signal : AsymptoticVector3 → 𝓡
  spin : AsymptoticVector3 → AsymptoticVector3
  after : AsymptoticVector3 → AsymptoticVector3

section
wvariable Material.Farm

namespace Call
variable (c : Call)

abbrev flag := frameO c.lane
abbrev shot (x) := Tickets.shot (c.flag x) (c.signal x)
abbrev k (x) := (c.shot x).k
abbrev g (x) := (c.shot x).g
abbrev B (x) := crossHat (c.after x)

wvariable RP.Harp

abbrev parent := route c.slot.castSucc
abbrev stroke (x) := Tickets.stroke x 0 c.slot
abbrev clearance := passO c.slot

end Call

wvariable RP.Calendar RP.Harp RP.BannerID BufferedCylinder.Day BufferedCylinder.Hall

/-- Matches the long ticket; signal and residual prices on the doorway spatial sheet.
The alignment and the pair hypothesis needed to invoke tilt step. -/
structure Called (c : Call) : Prop where
  flex : (afterCue c.cue).flex
  clean : ∀ x ∈ landO, Clean x 0 c.slot c.cue (c.shot x) (c.spin x)
  step : ∀ x ∈ landO, c.spin x + c.k x ⨯₃ c.g x = c.after x
  fee : MovingDomain.LineExtensionBound lotO c.signal (price 331)
  tiny : MovingDomain.LineExtensionBound lotO c.B Budget.P.e
  flat : ∀ x ∈ landO, c.after x 2 = 0
  garb : ∀ x ∈ landO, Carve.garb (c.flag x)
  near : ∀ x ∈ landO, ∀ y ∈ landO, y - x ∈ lotO.dir x →
    (c.shot x).Near (c.shot y) (Budget.P.δ (before c.cue))

namespace Called

variable {c : Call} (h : Called c) {x : AsymptoticVector3} (hx : x ∈ landO)
include h hx

lemma axis : Stroke.Axis (c.flag x) (c.k x) (c.g x) :=
  (h.garb x hx).axis (shot_pitch (h.garb x hx).valid _) one_ne_zero _

lemma top : c.k x 2 = 1 := by
  have hk := (h.garb x hx).valid.ky_y
  rwa [(h.garb x hx).y, dotProduct_asymptoticUnitVec] at hk

lemma represents : TurnRep (c.B x) (c.spin x) (c.k x) := by
  intro u v hu hv
  rw [← crossHat_mulVec]
  exact tangent_same (h.axis hx).nonzero (by
    rw [← h.step x hx, dotProduct_add, dot_self_cross, add_zero]) hu hv

wvariable Foyer FarApart

lemma licensed : Licensed cmp (c.k x) (c.g x) where
  toAngleOK := Almanac.angleOK (a := registerP) ((Foyer.players c.lane).tilt _ hx) tilt_ok
  planar := cross_up ..
  size := by
    change ‖(shot _ _).k ⨯₃ (shot _ _).g‖ ≤ price 435
    rw [shot_cross (h.garb x hx)]
    exact (norm_smul_le_of_le (h.fee.bound hx)
      ((norm_snd_le _).trans (h.garb x hx).size)).trans (by tfast)

end Called
end

/-! ### Charges for flags on the spatial sheet -/

section
wvariable Foyer FarApart
variable (lane : Fin 3)

lemma flag_fee : MovingDomain.LineExtensionBound lotO (frameO lane) (price 331) :=
  reprice (Foyer.players lane).filed (by tfast) fun _ hx =>
    ((Foyer.players lane).tilt _ hx).size

lemma dual_fee :
    MovingDomain.LineExtensionBound lotO (fun x => (frameO lane x).kx) (price 333) ∧
    MovingDomain.LineExtensionBound lotO (fun x => (frameO lane x).ky) (price 333) ∧
    MovingDomain.LineExtensionBound lotO (fun x => (frameO lane x).kd) (price 333) := by
  have f := flag_fee lane
  have area := f.fst.fst.dot (f.fst.snd.cross f.snd)
  exact ⟨(area.smul (f.fst.snd.cross f.snd)).mono (by tfast),
    (area.smul (f.snd.cross f.fst.fst)).mono (by tfast),
    (area.smul (f.fst.fst.cross f.fst.snd)).mono (by tfast)⟩

end

/-! ### Certifying the calls

Pull Forks back to the angle-zero section: the static banner
spatial directions are wide enough. Thus both prices and pair
contrasts are immediately available.
-/

open Carve Playbill.GhostID
open PolarPhase (Kit)
open RP (banner desk)

section
wvariable Playbill.GhostID CoupledStages.StageGeometry

def first : Call :=
  ⟨2, .one, 0, fun x => clapper x (Tickets.spin x), Tickets.spin, tailSpin⟩

def second : Call :=
  ⟨3, .two, 1, fun x => clinker x (Tickets.spin x), tailSpin, 0⟩

end

wvariable Foyer RP.Ink
variable {x y : AsymptoticVector3}

private abbrev center (x : AsymptoticVector3) : Banner.Z PolarPhase.KP := (x, 0)

private lemma mem (hx : x ∈ landO) : center x ∈ banner.S :=
  ⟨RP.Ink.W.ge (Foyer.land hx), trivial⟩

wvariable FarApart

private lemma space (hx : x ∈ landO) : Lot x :=
  rpRoom.polar _ (mem hx).1

private lemma dir {v} (hd : v ∈ lotO.dir x) :
    ‖banner.cap (center v)‖ < 1 ∧ ‖v 2‖ < (price 440)⁻¹ := by
  change ‖StressInverse.cap desk.tier.H desk.tier.payZ v‖ < _ at hd
  rw [Foyer.desk] at hd
  change ‖StressInverse.cap (price 435) (price 440) v‖ < _ at hd
  refine ⟨max_lt ?_ ?_, ((StressInverse.cap_lt (by tfast) (by tfast)).mp hd).2⟩
  · change ‖banner.dx * v‖ < _
    rw [RP.dx_cap]
    exact hd
  · simp [Banner.cap]

private lemma inject : lotO.Maps banner.seatPlate center where
  ni := NearlyInternalOn.id.prod (.const _)
  maps _ hx := mem hx
  dir x v h := ⟨center v, .inl (dir (h.mem_dir (Foyer.players 0).good.land)).1,
    fun _ _ => Prod.ext rfl (by simp [center])⟩

private lemma collect {f r} (h : banner.Nice f) (hr : 0 ≤ r)
    (fee : ∀ z ∈ banner.S, ‖f z‖ ≤ r) :
    MovingDomain.LineExtensionBound lotO (fun x => f (center x)) r :=
  reprice ((h.filed RP.Ink.facts.ok).comp inject) hr fun _ hx => fee _ (mem hx)

section
variable [Kit]

private lemma reg (lane) : ∀ x ∈ landO, garb (frameO lane x) :=
  fun _ hx => (space hx).regular _

private lemma near (hx : x ∈ landO) (hy : y ∈ landO) (hd : y - x ∈ lotO.dir x)
    {s t : 𝓡} (hst : ‖t - s‖ ≤ (price 363)⁻¹) (lane j) :
    (shot (frameO lane x) s).Near (shot (frameO lane y) t) (Budget.P.δ j) := by
  right
  rw [shot_σ (reg _ x hx), shot_σ (reg _ y hy)]
  exact ⟨hst.trans (le_trans (by tfast) (Budget.P.fine _).1), _, _, rfl, rfl,
    ((space hx).shift_garb (norm_index _) ((rp_narrow (dir hd).1).le.trans (by tfast))).trans
      (Budget.P.slack _), (reg _ y hy).tilt.trans (reg _ x hx).tilt.symm⟩

end

wvariable Playbill.Opened Playbill.Playback Forks

private lemma pair (hx : x ∈ landO) (hy : y ∈ landO) (hd : y - x ∈ lotO.dir x) :
    ‖first.signal y - first.signal x‖ ≤ (price 363)⁻¹ ∧
    ‖second.signal y - second.signal x‖ ≤ (price 363)⁻¹ := by
  have a : center y - center x = center (y - x) :=
    Prod.ext rfl (by simp [center])
  have p := Forks.rp.pair _ (mem hy) _ (mem hx) (by rw [a]; exact (dir hd).1) (dir hd).2
  rwa [hammer, hammer, chisel, chisel,
    Strip.spin_eq (mem hy), Strip.spin_eq (mem hx)] at p

wvariable Rinsed Kit

theorem calls_second : Called second where
  flex := trivial
  clean _ hx := (Rinsed.clean _ hx).next
  step _ hx := chink (space hx)
  garb := reg _
  fee :=
    (collect (Forks.rp.second _ le_rfl).toNice (by tfast)
      (fun _ hz => (Forks.rp.price _ hz).2.trans (by tfast))).congr
        fun x hx => congrArg (clinker x) (Strip.spin_eq (mem hx)).symm
  tiny := (LineExtensionBound.const lotO (crossHat 0)).mono (by
    rw [crossHat_zero, norm_zero]; exact Budget.P.tiny.1)
  flat _ _ := rfl
  near _ hx _ hy hd := near hx hy hd (pair hx hy hd).2 _ _

wvariable GridOK ReferenceMotion.Plate.Static ReferenceMotion.Days Geo.Ghost.Premium

theorem calls_first : Called first where
  flex := trivial
  clean _ hx := (Rinsed.clean _ hx).first
  step _ hx := clack (space hx) (ghost_spin (Playbill.Playback.quill Playbill.Opened.ghost)
    Geo.Ghost.Premium.price one_screen (Foyer.land hx) _).2
  garb := reg _
  fee :=
    (collect (Forks.rp.first _ le_rfl).toNice (by tfast)
      (fun _ hz => (Forks.rp.price _ hz).1.trans (by tfast))).congr
        fun x hx => congrArg (clapper x) (Strip.spin_eq (mem hx)).symm
  tiny := LineExtensionBound.of_entry Budget.P.tiny.1 fun i j =>
    (collect (Forks.rp.tiny _ le_rfl i j).toNice Budget.P.tiny.1
      (fun _ hz =>
        (Matrix.norm_le_iff Budget.P.tiny.1).mp ((Forks.rp.skew _ hz).trans (by tfast)) i j)
    ).congr fun x hx => congrArg (fun w => tinySkew x w i j) (Strip.spin_eq (mem hx)).symm
  flat x _ := by
    change tailSpin x 2 = 0
    rw [tailSpin, Pi.smul_apply, R_vert, smul_zero]
  near _ hx _ hy hd := near hx hy hd (pair hx hy hd).1 _ _

end PressureFeedback.LeadingFrame.Morning

end

end OAI.MathematicalPhysics.NavierStokes
