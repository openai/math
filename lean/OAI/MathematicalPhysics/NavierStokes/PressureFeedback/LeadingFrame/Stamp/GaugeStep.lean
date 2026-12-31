module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Dock
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Stamp.Almanac.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RunOps


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LeadingFrame.Stamp

open Wire HarmonicTransfer Analysis.AsymptoticField MovingDomain Orr Set Matrix
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

namespace Almanac

variable [Scale]

/-! ## Active slots

All charges here borrow the spatial runs from the short launch.
-/
section

variable [Params] {a : Almanac}

def aperture (a : Almanac) := a.loss⁻¹ * a.posted

private lemma repost [FarApart] {r ε} {f : 𝓡 → GramTriple} {F G : 𝓡 → AsymptoticMatrix3}
    (h : Ribbon (a.page r) ε f F) (le : ε ≤ a.aperture) (eq : EqOn G F MovingDomain.slit) :
    Ribbon (a.page r) a.aperture f G where
  sits := by rw [eq MovingDomain.zero_mem_slit]; exact h.sits
  nonneg := h.nonneg.trans le
  tiny := a.due le_rfl
  basis := ⟨h.basis.x.loosen h.nonneg le, h.basis.d.loosen h.nonneg le, h.basis.fixed⟩
  hor i hi := ((h.hor i hi).loosen h.nonneg le).congr
    fun _ hz => by dsimp only; rw [eq hz]
  ver := (h.ver.loosen h.nonneg le).congr fun _ hz => by dsimp only; rw [eq hz]
  valid := h.valid
  det _ hz := by rw [eq hz]; exact h.det _ hz

namespace Session

variable {k : Run AsymptoticVector3}
  {f : AsymptoticVector3 → GramTriple} {P P' : AsymptoticVector3 → Path}
variable (time : a.Timed) (h : a.Session k f P P')
include time h

local notation "s" x : max => a.sit (f x) (P x)

lemma inside : k.time.dom ⊆ a.d.U := fun _ ht => time.in_long (h.active ht)

lemma return_trip : k.time.dom ⊆ a.c.U' :=
  fun _ ht => time.era.sub' (time.suffix (h.active ht))

lemma det {p} (hp : p ∈ k.sheet.dom) : (P p.2 p.1).1.det = 1 :=
  (h.initial _ hp.2).runs.det _ (h.inside time hp.1)

lemma ni : NearlyInternalOn (fun p => P p.2 p.1) k.sheet.dom :=
  (h.short.ni.mono (prod_mono (h.return_trip time) Subset.rfl)).congr
    (fun _ hp => h.same _ hp.2 (h.active hp.1))

lemma track : Track k.time.dom k.land.dom (fun x => s x) :=
  run_track _ h.filed.ni (fun x hx => (h.tilt x hx).valid) (h.ni time) (fun _ hp => h.det time hp)

variable [FarApart]

/-- One ribbon price that works for either kind of run ray.
On spatial rays use agreement with the short launch. -/
lemma tape {p v} (r : MovingDomain.Ray k.sheet p v) :
    let x z := (p + z • v).2
    let t z := (p + z • v).1
    Ribbon (a.page (a.deep p.1)) a.aperture (fun z => f (x z)) (fun z => (P (x z) (t z)).1) ∧
    Fare (fun z => A (P (x z) (t z))) a.posted := by
  have ht := r.mem.1
  have hx := r.mem.2
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  rcases r.mem_dir h.good.ok with ⟨z, d⟩ | ⟨z, d⟩
  · simp only [z, smul_zero, add_zero]
    have air := h.air _ hx _ ht _ d
    have width := h.width _ ht _ d
    have q := (h.initial _ hx).ribbon time (h.inside time ht)
      (fun _ hz => h.inside time (r.stays _ hz).1) air width
    exact ⟨repost q (by unfold aperture; trop [width, a.base]) (fun _ _ => rfl), air.strain⟩
  · have back := h.return_trip time ht
    have day := h.active ht
    simp only [z, smul_zero, add_zero, time.same_price day]
    have g := h.toPlayers.loft time h.short
    have w := h.good.land.ray hx d
    exact ⟨repost (g.ribbon w back) (by unfold aperture; trop [a.slips.2, a.base]) (fun _ hz =>
        congrArg Prod.fst (h.same _ (w.stays _ hz) day)),
      (g.grad w back).congr (fun _ hz => congrArg A (h.same _ (w.stays _ hz) day))⟩

lemma sticker {p v} (r : MovingDomain.Ray k.sheet p v) :
    Sticker (fun z => (s (p + z • v).2).frame (p + z • v).1) a.lateFee :=
  have q := (h.tape time r).1.quote
  Almanac.sticker q (a.late_stamp q.center.ok.base.1 (time.late (h.active r.mem.1)))

lemma charges : a.Charges k (fun x => s x) := by
  have tr := h.track time
  have u := a.usable
  have nn : 0 ≤ a.lateFee := by trop [u]
  refine ⟨LineExtensionBound.mk' nn tr.frame.snd ?_,
    LineExtensionBound.mk' nn tr.frame.fst.fst ?_,
    LineExtensionBound.mk' nn tr.iD (fun _ _ r => (h.sticker time r).iD),
    LineExtensionBound.mk' nn tr.iq (fun _ _ r => (h.sticker time r).iq),
    LineExtensionBound.mk' nn tr.grad (fun _ _ r => (h.tape time r).2.mono u.2.1)⟩
  · intro p v r
    have q := (h.tape time r).1
    exact q.d.fare.mono (by trop [q.sits.ok.base, a.base, a.late_cost])
  · intro p v r
    have q := (h.tape time r).1
    have hr := q.sits.ok.base.1
    exact q.x.fare.mono (by
      trop [hr, a.coarse hr, time.late (h.active r.mem.1), a.base, a.late_cost])

lemma lit {t} (ht : t ∈ k.time.dom) : Light k t (fun x => s x) (rateH a.d) := by
  have u := a.usable
  have one : 1 < rateH a.d := by trop [u]
  have le : a.lateFee ≤ rateH a.d := by trop [u]
  have nn : 0 ≤ a.lateFee := by trop [u]
  have tr := h.track time
  have fees := h.charges time
  have q := LineExtensionBound.mk'
    (S := k.sheet) nn tr.shape.fst.fst (fun _ _ r => (h.sticker time r).Q)
  have x := LineExtensionBound.mk'
    (S := k.sheet) nn tr.hat.fst.fst (fun _ _ r => (h.sticker time r).axis)
  have y := LineExtensionBound.mk'
    (S := k.sheet) nn tr.hat.fst.snd (fun _ _ r => (h.sticker time r).flank)
  refine ⟨one,
    (LineExtensionBound.mk' (S := k.sheet) nn tr.shape.snd
      (fun _ _ r => (h.sticker time r).D)).mono le,
    fees.iD.mono le, q.mono le,
    (LineExtensionBound.mk' (S := k.sheet) nn tr.iQ
      (fun _ _ r => (h.sticker time r).iQ)).mono le,
    ?_, fees.grad.mono le, x.mono le, y.mono le⟩
  have g : MovingDomain.LineExtensionBound k.sheet
    (fun p => Wire.drift ((s p.2).frame p.1) ((s p.2).grad p.1)) (rateH a.d) := by
    simp only [Wire.drift, PlaneKinematics.Shape.r, div_eq_mul_inv]
    exact ((q.mul fees.iD).mul ((x.dot (fees.grad.mulVec y)).add
      (y.dot (fees.grad.mulVec x)))).mono (by trop [u])
  exact (h.good.prim ht g).congr fun _ hp =>
    eta_elapsed ((h.initial _ hp.2).good time) (h.inside time ht) (h.inside time hp.1)

lemma paid (sync : a.Sync k.land f P P') : a.Active k (fun x => s x) :=
  ⟨fun _ ht => h.here time sync (h.active ht), fun _ => h.lit time⟩

lemma watched (b : a.Beam k f P) : a.Watched k (fun x => s x) := by
  have u := a.usable
  have r := h.track time
  have ch := h.charges time
  have p := b.pose.bridge h.good.ok
  have f₁ := b.flag.bridge h.good.ok
  have vu (p) (hp : p ∈ k.sheet.dom) := r.valid hp
  let R (p : 𝓡 × AsymptoticVector3) := (s p.2).frame p.1
  have dd : MovingDomain.Duty h.good.ok _ (fun p => (R p).d) _ := p.fst.mulVec f₁.snd
  have x : MovingDomain.Duty h.good.ok _ (fun p => (R p).x) _ := p.fst.mulVec f₁.fst.fst
  have y : MovingDomain.Duty h.good.ok _ (fun p => (R p).y) _ := p.fst.mulVec f₁.fst.snd
  obtain ⟨iD, _, X, iq⟩ := body R vu (C := a.lateFee) (by trop [u])
    (dd.mono (by trop [u])) (x.mono (by trop [u])) ch.iD ch.iq
  have e := iq.smul X
  have n := ((x.dot (y.cross dd)).mul iD).smul (dd.cross e)
  have q := iq.mul iq
  have inv : MovingDomain.Duty h.good.ok _ (fun p => (P p.2 p.1).1⁻¹) _ :=
    p.fst.adjugate.congr (fun _ hp => inv_of_det_one (h.det time hp))
  have g := p.snd.matMul inv
  refine ⟨Duty.watch
    (g.mono (by trop [u])), Duty.watch (e.mono (by trop [u])),
    Duty.watch ((n.mono (by trop [u])).congr ?_), Duty.watch
      ((q.mono (by trop [u])).congr (fun p _ => readQ (R p)))⟩
  intro p _
  dsimp only
  rw [Seat.N, div_eq_mul_inv]
  rfl

end Session

end

/-! ## Triple fan at active times -/
section

private lemma inverse_lineExtensionBound {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {S : MovingDomain.Sheet X} {f : X → 𝓡} {R : ℝ}
    (n : NearlyInternalOn f S.dom) (nn : 0 ≤ R)
    (h : ∀ x v, MovingDomain.Ray S x v → f (x + (0 : 𝓡) • v) ≠ 0 ∧
      Fare (fun z => (f (x + z • v))⁻¹) R) :
    (∀ x ∈ S.dom, f x ≠ 0) ∧ MovingDomain.LineExtensionBound S (fun x => (f x)⁻¹) R :=
  have nz x hx : f x ≠ 0 := by simpa using (h x 0 (.zero hx)).1
  ⟨nz, LineExtensionBound.mk' nn (n.inv nz) (fun x v r => (h x v r).2)⟩

private lemma evolve {D : Set 𝓡} {p : Path} (run : Runs D p)
    (o : IsOpen D) {t} (ht : t ∈ D) :
    (A (p t)).trace = 0 ∧
    HasDerivAt (fun t => head (p t).1) (-((A (p t))ᵀ *ᵥ head (p t).1)) t := by
  have d := run.det t ht
  have m := run.cd o ht
  have tr := dirDerivWithin_congr_open o ht (f := fun t => (p t).1.det)
    (g := fun _ => (1 : 𝓡)) (fun _ ht => run.det _ ht) 1
  rw [dirDerivWithin_const, dirDerivWithin_det m.reg.diff,
    m.eqn, trace_adj_mul_right, d, one_mul] at tr
  have n := m.adjugate_advect tr (by simp [d])
  refine ⟨tr, ?_⟩
  simpa [head, mulVec_mulVec, neg_mulVec] using
    (n.transpose.mulVec (.const (asymptoticUnitVec 2))).hasDerivAt

variable [Params] [FarApart]

/-- Fit for the triple fan, assembled using the common normal.
`evolve` checks its contragredient evolution. -/
lemma fan {a : Almanac} (time : a.Timed)
    {k : Run AsymptoticVector3} {f : Fin 3 → AsymptoticVector3 → GramTriple} {P P'}
    (h : ∀ i, a.Session k (f i) P P') (turns : a.Turns k.land f) :
    (a.triple f P).Fit k ∅ (rateH a.d) := by
  let F := a.triple f P
  have le : a.lateFee ≤ rateH a.d := by trop [a.usable]
  have one : 1 < rateH a.d := a.usable.2.2.1.trans_le le
  have nn := zero_le_one.trans one.le
  have pay {p} (hp : p ∈ k.sheet.dom) : a.tax * (a.deep p.1) ^ 100 ≤ rateH a.d :=
    (a.late_stamp (time.span.range ((h 0).inside time hp.1)).1
      (time.late ((h 0).active hp.1))).trans le
  have ax (i) : MovingDomain.LineExtensionBound k.sheet (F.axis i)
    (rateH a.d) := ((h i).charges time).d.mono le
  have r i p v (ray : MovingDomain.Ray k.sheet p v) := ((h i).tape time ray).1
  have head p v (ray : MovingDomain.Ray k.sheet p v) := head_ray (r 0 p v ray) (pay ray.mem)
  have nm : MovingDomain.LineExtensionBound k.sheet F.normal (rateH a.d) :=
    LineExtensionBound.mk' nn
      (((h 0).ni time).fst.adjugate.transpose.mulVec (.const (asymptoticUnitVec 2)))
      (fun p v ray => (head p v ray).1)

  have angle (i j) (ne : i ≠ j) :=
    inverse_lineExtensionBound (S := k.sheet) (f := F.wedge i j)
      ((ax i).ni.dot (nm.ni.cross (ax j).ni)) nn
      (fun p v ray => by
        have t := angle_ray (r i p v ray) (pay ray.mem) (r j p v ray)
          (turns _ (ray.stays _ MovingDomain.zero_mem_slit).2 j i ne.symm)
        -- Align representations before comparing (defeq performance).
        dsimp only [Fan.wedge, F, triple, sit, seat]
        dsimp only [Wire.head] at t
        exact t)
  have dual := inverse_lineExtensionBound (S := k.sheet)
    (nm.ni.dot nm.ni) nn (fun p v ray => (head p v ray).2)
  have ev p (hp : p ∈ k.sheet.dom) :=
    evolve ((h 0).initial _ hp.2).runs time.span.op ((h 0).inside time hp.1)
  refine ⟨one, fun i => ⟨ax i, by simp⟩, ⟨nm, by simp⟩,
    ⟨((h 0).charges time).grad.mono le, by simp⟩,
    fun i j e => (angle i j e).1, fun i j e => (angle i j e).2, dual.2,
    ?_, fun p hp => (ev p hp).1,
    fun p hp i => ((h 0).good.tick hp (ax i)).unique
      ((((h i).initial _ hp.2).good time).evolves ((h i).inside time hp.1)).snd.hasDerivAt,
    fun p hp => ((h 0).good.tick hp nm).unique (ev p hp).2⟩
  intro p hp i
  change ((P p.2 p.1).1 *ᵥ (f i p.2).d) ⬝ᵥ Wire.head (P p.2 p.1).1 = 0
  have d := (h i).det time hp
  rw [dotProduct_comm, dualHead d, GramTriple.duality d]
  simpa [asymptoticUnitVec] using ((h i).tilt _ hp.2).d

end

/-! ## Wide receipts

Crude price for the "glass" and oscillation price in normalized
peak coordinates.
-/
open ApertureScript
variable [Params] [FarApart] {a : Almanac} {Z r : ℝ}

/-- Fits a bias fee and pole width, given an overhead `F` for
peak derivative and displacement. -/
private structure Package (a : Almanac) (Z F : ℝ) (w : 𝓡) : Prop where
  book : a.tax * a.top ^ 101 ≤ Z
  width : 1 ≤ ‖w‖ ∧ ‖w‖ ≤ a.top
  cost : 1 ≤ F ∧ a.ink * a.tax ^ 2 * F < 1

private lemma packageP (e : a.tier = .E) : Package a (price 423) 1 widthP := by
  refine ⟨?_, ⟨?_, ?_⟩, le_rfl, ?_⟩ <;>
    simp only [tax, posted, top, ink, widthP, e] <;> tfast

private lemma packageQ (k : a.tier = .K) {L} (h : ‖L‖ ∈ Icc 1 (speeds 2)) :
    Package a (price 812) fee (widthQ L) where
  book := by unfold tax posted top; rw [k]; tfast
  width := by
    rw [widthQ, norm_mul, top, k]
    constructor
    · exact one_le_mul_of_one_le_of_one_le h.1 (by tfast)
    · exact (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)).trans (by tfast)
  cost := by unfold tax posted ink; rw [k]; constructor <;> tfast

private abbrev waiver (a : Almanac) (F : ℝ) := a.ink * a.tax ^ 2 * F

section
variable {v : 𝓡 → GramTriple} {w d : 𝓡 → 𝓡} {δ F : ℝ}

/-- Oscillation in distance units plus relative gap and width fees
suffices: pass to normalized coordinates by arc inversion. -/
private lemma thirst (p : Package a Z F (w 0))
    (q : Quote (a.page r) δ v) (rt : r ≤ a.top)
    (le : δ ≤ waiver a F) (width : MovingDomain.TwinExact (waiver a F) w)
    (diff : Fare (fun z => d z - d 0)
      (waiver a F * max ‖w 0‖ (max ‖d 0‖ ‖(v 0).shape.r‖))) :
    Thirst (fun z => d z / w z) (fun z => (v z).shape.r / w z) Z := by
  have hr := q.center.ok.base.1
  have nn := q.nonneg.trans le
  have nz : w 0 ≠ 0 := norm_ne_zero_iff.mp ((zero_lt_one.trans_le p.width.1).ne')
  have i := width.inv nn p.cost.2 nz
  have c := TwinFare.of_offset
    ((le_max_left ..).trans (le_max_right ..)) diff nn p.cost.2.le
  simp only [div_eq_mul_inv]
  refine ⟨?_, waiver a F, p.cost.2, ?_, ?_⟩
  · trop [q.center.r, hr, rt, p.width, p.book, a.base, a.coarse hr]
  · have b : MovingDomain.TwinExact _ _ := q.r.loosen q.nonneg le
    exact (b.mul i).diff nn
  · refine ((c.mul i).mono ?_).diff nn
    trop []

private lemma vitrine {s : 𝓡 → Seat} {t : 𝓡 → 𝓡}
    (q : Quote (a.page r) δ (fun z => (s z).frame (t z)))
    (rt : r ≤ a.top) (book : a.tax * a.top ^ 101 ≤ Z)
    (grad : Fare (fun z => (s z).grad (t z)) a.posted)
    (clock : Fare (fun z => (s z).time (t z)) (a.tax * a.b ^ 2)) :
    Fare (fun z => glass (s z) (t z)) Z := by
  have hr := q.center.ok.base.1
  have b := sticker q (T := Z) (by trop [hr, rt, book, a.base])
  have eta := q.η.fare.mono (B := Z) (by
    trop [book, a.slope hr, a.world.1, hr, a.base,
      q.center.ok.column.1, a.coarse hr])
  have shape := (b.Q.prod eta).prod b.D
  refine (grad.prod (b.axis.prod (b.flank.prod (clock.prod
    (shape.prod (b.iQ.prod b.iD)))))).mono ?_
  trop [book, a.world.1, a.base]

end

variable {F : ℝ}
variable (time : a.Timed)
include time

namespace Initial
variable {f P} (h : a.Initial f P) (plus : a.Deluxe P) {t v : 𝓡}
include h plus
local notation "s₀" => a.sit f P

private lemma box (ht : t ∈ a.d.U) (hv : v ∈ a.wide t)
    (book : a.tax * a.top ^ 101 ≤ Z) :
    Fare (fun z => glass s₀ (t + z * v)) Z := by
  have e := h.exposure time plus ht hv
  refine vitrine (s := fun _ => s₀) (t := fun z => t + z * v) e.quote
    (time.span.range ht).2 book e.fee ?_
  have q := (h.sits time ht).value
  have sp : ‖((s₀).shape t).Q‖ ≤ a.tax * a.b ^ 2 := speed q
  have c := clock (h.good time) time.span (fun _ hu => (h.sits time hu).value) ht
  refine ((e.clock.add (.const _ ((s₀).time t))).mono ?_).congr (fun _ _ => (sub_add_cancel ..).symm)
  trop [sp, c, time.ink _ ht _ hv, a.slips.1, a.base]

private lemma look (ht : t ∈ a.d.U) (hv : v ∈ a.wide t)
    {w c L : 𝓡} (p : Package a Z F w)
    (rate : ‖L * ((s₀).shape t).Q‖ ≤ F * max ‖w‖ (max ‖(s₀).peak L t - c‖ ‖((s₀).shape t).r‖)) :
    through (fun z => t + z * v) (fun _ => s₀) (fun _ => L) (fun _ => c) (fun _ => w) Z := by
  have e := h.exposure time plus ht hv
  have width := time.ink _ ht _ hv
  refine thirst (d := fun z => (s₀).peak L (t + z * v) - c) p e.quote (time.span.range ht).2
    (by trop [width, p.cost, a.base]) (TwinExact.const _ w) ?_
  simp only [zero_mul, add_zero]
  refine ((e.displacement.add
    ((LineExtensionBound.const _ L).mul e.clock)).mono ?_).congr ?_
  · rw [← Seat.shape]
    trop [rate, width, a.base, p.cost]
  · intro z _
    simp [Seat.peak, mul_sub]; abel

lemma proto (et : a.tier = .E) (ht : t ∈ a.d.U) (hv : v ∈ a.wide t) :
    Proto s₀ t v := by
  refine ⟨h.box time plus ht hv (packageP et).book, fun L hL =>
    h.look time plus ht hv (packageP et) ?_⟩
  have le : LeadingFrame.price 354 * (a.tax * a.b ^ 2) ≤ ‖widthP‖ := by
    unfold tax posted b widthP; rw [et]; tfast
  have sp : ‖((s₀).shape t).Q‖ ≤ a.tax * a.b ^ 2 := speed (h.sits time ht).value
  trop [sp, le, hL]

end Initial

section Sweep
variable {s : 𝓡 → Seat} {t d : 𝓡}
variable (h : Sweep a.d.U a.d.launch s (fun t => a.page (a.deep t)) (a.ink * a.tax))
include h

private lemma side_box (ht : t ∈ a.d.U) (book : a.tax * a.top ^ 101 ≤ Z)
    (grad : Fare (fun z => (s z).grad t) a.posted) :
    Fare (fun z => glass (s z) t) Z :=
  vitrine (t := fun _ => t) (h.quote ht) (time.span.range ht).2 book grad
    ((h.clock ht).fare.mono
      (clock (h.scene _ MovingDomain.zero_mem_slit) time.span (fun _ hu => (h.quote hu).center) ht))

private lemma side (ht : t ∈ a.d.U) (hd : d ∈ a.d.U)
    {L : 𝓡 → 𝓡} (p : Package a Z fee (widthQ (L 0)))
    (grad : ∀ t ∈ a.d.U, MovingDomain.TwinFare a.ink (fun z => (s z).grad t) a.posted)
    (rate : MovingDomain.TwinExact a.ink L) (test : a.Peak (s 0) (L 0) d t) :
    through (fun _ => t) s L (fun z => (s z).peak (L z) d) (fun z => widthQ (L z)) Z := by
  have q := h.quote ht
  have e := a.slips.1.1
  have le : a.ink ≤ a.ink * a.tax := by trop [e, a.base]
  have le' : a.ink * a.tax ≤ waiver a fee := by trop [e, a.base, p.cost]
  have width : MovingDomain.TwinExact a.ink (fun z => widthQ (L z)) :=
    rate.mul (TwinExact.const _ _)
  let C := addr (s 0) (L 0) d t
  have nc : 0 ≤ C := by unfold C addr; trop []
  have x : MovingDomain.TwinFare (a.ink * a.tax) (fun z => ((s z).shape t).η - ((s z).shape d).η)
      (a.tax * (fee * C)) := by
    rcases test.budget with low | high
    · have sub := time.span.ord.uIcc_subset hd ht
      have g := h.displacement ht hd (time.span.diameter ht hd)
        (fun v hv => (grad v (sub hv)).loosen e le) (fun v hv => (low v hv).2)
      exact g.mono (by trop [nc, p.cost.1, a.base])
    · have ge v (hv : v ∈ a.d.U) : 0 ≤ (a.page (a.deep v)).slope := by
        have o := (h.quote hv).center.ok
        trop [o.column, o.base, (a.page (a.deep v)).ok_m]
      change max (a.page (a.deep t)).slope (a.page (a.deep d)).slope ≤ fee * C at high
      exact (q.η.sub (h.quote hd).η).mono (by trop [high, ge t ht, ge d hd, a.base])
  have k := TwinExact.mul (rate.loosen e le) (h.elapsed ht hd)
  have m := x.add (k.mono test.clock)
  refine thirst (d := fun z => (s z).peak (L z) t - (s z).peak (L z) d)
    p q (time.span.range ht).2 le' (width.loosen e (le.trans le')) ?_
  refine ((m.diff q.nonneg).mono ?_).congr ?_
  · change _ ≤ waiver a fee * C
    trop [nc, a.base, e, p.cost]
  · intro z _
    dsimp only
    simp only [Seat.peak, mul_sub]
    abel

end Sweep

namespace Gallery

variable {S f P} (h : a.Gallery S f P) (k : a.tier = .K)
include h k

/-- Both wide budgets on any run ray. -/
private lemma cost {p v} (r : MovingDomain.Ray (a.house S) p v) :
    let o x := a.sit f (P x)
    let t z := (p + z • v).1
    let x z := (p + z • v).2
    Fare (fun z => glass (o (x z)) (t z)) (price 812) ∧
    ∀ d ∈ a.d.U, ∀ L, a.Picks S L → (∀ x ∈ S.dom, a.Gauge (o x) (L x) d) →
      through t (fun z => o (x z)) (fun z => L (x z))
        (fun z => (o (x z)).peak (L (x z)) d)
        (fun z => widthQ (L (x z))) (price 812) := by
  have book : a.tax * a.top ^ 101 ≤ price 812 :=
    (packageQ k (L := 1) (by rw [norm_one]; exact ⟨le_rfl, by tfast⟩)).book
  have ht := r.mem.1
  have hx := r.mem.2
  have dir : v ∈ (a.house S).dir p :=
    r.dir.elim id (fun e => by rw [e]; exact .inl ⟨rfl, time.wide_zero ht⟩)
  rcases dir with ⟨z, w⟩ | ⟨z, w⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, z, smul_zero, add_zero]
  · have i := h.initial _ hx
    have b := h.deluxe _ hx
    exact ⟨i.box time b ht w book, fun _ _ _ pk test =>
      i.look time b ht w (packageQ k (pk.range _ hx)) ((test _ hx).through _ ht).speed⟩
  · have g := h.loft time
    have ray := h.petite.ok.ray hx w
    have s := g.sweep ray
    refine ⟨side_box time s ht book (g.grad ray ht), ?_⟩
    intro d hd L pk test
    have hy := ray.stays _ MovingDomain.zero_mem_slit
    refine side time s ht hd (packageQ k (pk.range _ hy)) ?_ ?_ ((test _ hy).through _ ht)
    · intro t ht
      exact ray_duo h.petite (g.hasLineExtensionBound_A ht) ray g.lever (g.price _ hx _ ht).strain
        (fun _ hu du => (h.shift _ hx _ hu du t ht).2.trans
          (le_mul_of_one_le_right g.lever.1 a.base.1))
    · simpa only [MovingDomain.TwinExact, zero_smul, add_zero] using
        ray_duo h.petite pk.filed ray g.lever le_rfl (pk.shift _ hx)

lemma lifted : a.Lift S (fun x => a.sit f (P x)) where
  glass :=
    have s := (h.loft time).series
    LineExtensionBound.mk' (by tfast)
      (s.grad.prod (s.hat.fst.fst.prod (s.hat.fst.snd.prod (s.time.prod
        (s.shape.prod (s.iQ.prod s.iD))))))
      (fun _ _ r => (h.cost time k r).1)
  thirsty d L hd pk test _ _ r := (h.cost time k r).2 d hd L pk test

end Gallery

end Almanac

public section

theorem meter : WStep (FarApart) (: MeterLaw) := by
  filter_upwards
  intro _ _
  exact ⟨fun time => {
    measured := fun i => i.measured time
    low := fun k i c _ ht _ hu => i.frost time k c ht hu
    day := fun p v _ => p.day time v
    loans := fun h => h.charges time
    active := fun h => h.paid time
    watch := fun h => h.watched time
    fan := Almanac.fan time
    proto := fun e i d _ ht _ => i.proto time d e ht
    lifted := fun k g => g.lifted time k
  }⟩

end
end PressureFeedback.LeadingFrame.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
