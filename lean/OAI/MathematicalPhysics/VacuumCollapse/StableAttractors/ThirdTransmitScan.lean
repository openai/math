module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Sounder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Planner
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

/-!
# Single-cell estimates *before* tuning

For any good scan (see `Sounder`), the mismatch between actual and
ideal readings is controlled on shutter scale. We also estimate changes
between two similar good scans; this is used both for stability
in trial knobs and to transfer from the uncut to the low-passed metric.

* Work at subpower arguments in aperture variables; `Tame` maps
  have the power-0 bounds on all derivatives there. Closeness to a
  given power implies the same for jets, by interpolation.
* Rescale to aperture; section cards; effect of pinning.
* Panel comparison, composing the aperture maps.
* Verify panel comparisons for one slot (scan): actual vs ideal
  (using Mimic); also actual vs actual for similar scans.
* Also handle the center readings: gaps and angles (`Logbook`).
  Then `Scan.Good.mismatch` and `stable` conclude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

namespace Transmit

open Ep
open scoped Cache Accelerate SpaceMemo EstAuto

@[expose] public section
open scoped BdRewrite Dominance EvRW

/-! ## The changes of labels

Compatibility with contact for *anchored* changes. These lemmas will
be used both to check the actual charts (`TestDesk`) and to use the
charts on a tuned scan (`BandCell`). -/

section
open Mat

theorem Anchored.phase {A : Mat 3} (h : Anchored A) (w : Pose) :
    (align A w).1 2 = w.1 2 := by
  change A.inv 2 ⬝ᵥ w.1 = _
  rw [h.inv.row]
  exact congrFun (Mat.one_mv _) 2

theorem align_pair {A : Mat 3} (h : A.det ≠ 0) (w v : Pose) :
    (align A w).2 ⬝ᵥ (align A v).1 = w.2 ⬝ᵥ v.1 := by
  dsimp only [align_apply]
  rw [dotProduct_comm, dot_tp_mv, mv_inv_mv h]

theorem align_horizontal (A : Mat 3) (x : X 3) :
    align A (horizontal x) = horizontal (A.inv.mv x) :=
  Prod.ext rfl (mv_zero _)

theorem align_after_inv {A : Mat 3} (h : A.det ≠ 0) (w : Pose) :
    align A (align A.inv w) = w := by
  rw [← align_mm, inv_mm_self h, align_one]

end

/-! ## Calculus on the subpower aperture -/

/-- Tame on subpower arguments. Here, subpower bounds at *every*
subpower argument and on every derivative (separately). This is local
terminology for transmission. -/
structure Tame {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℋ (E → F)) : Prop where
  sym {x : ℋ E} : K.Bd 0 x → K.g.Sym ⊤ f x (fun _ => 1) 1

theorem sym_der {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι] [Fintype ι]
    {f : ℋ (E → F)} {x : ℋ E} {s : ℋ ℝ} {P : Gauge}
    (h : P.Drift ⊤ f x (fun _ => 1) s) :
    P.Sym ⊤ (fderiv ℝ f) x (fun _ => 1) s :=
  h.fderiv_one le_top

section

variable {E F G ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x y : ℋ E} {f g : ℋ (E → F)} {d : ℝ}

/-- Tame maps close at a specified power on subpower arguments. -/
structure Shadow (d : ℝ) (f g : ℋ (E → F)) : Prop where
  left : Tame f
  right : Tame g
  error {x : ℋ E} : K.Bd 0 x → K.Bd d (f x - g x)

namespace Tame

theorem diff (h : Tame f) (hx : K.Bd 0 x) : Ev (DifferentiableAt ℝ f x) :=
  (h.sym hx).uc.diff le_top

theorem val (h : Tame f) (hx : K.Bd 0 x) : K.Bd 0 (f x) :=
  .of_dom (by simpa using (h.sym hx).val)

theorem id : Tame (fun y : E => y) := by
  refine ⟨fun hx => ?_⟩
  exact Gauge.Drift.id.sym (by simpa using hx.dom)

theorem comp [Axes F κ] [Fintype κ] {q : ℋ (F → G)} (g : Tame q) (h : Tame f) :
    Tame (fun x => q (f x)) :=
  ⟨fun hx => (g.sym (h.val hx)).comp (h.sym hx).drift.fits_one⟩

theorem sub (h : Tame f) (h' : Tame g) : Tame (fun x => f x - g x) :=
  ⟨fun hx => (h.sym hx).sub (h'.sym hx)⟩

theorem map (h : Tame f) {L : ℋ (F →L[ℝ] G)} (hl : K.Bd 0 L) : Tame (fun x => L (f x)) :=
  ⟨fun hx => by simpa using (h.sym hx).map hl.dom⟩

theorem linear {L : ℋ (E →L[ℝ] F)} (hl : K.Bd 0 L) : Tame (fun x => L x) := id.map hl

theorem clm (h : Tame f) (L : F →L[ℝ] G) : Tame (fun x => L (f x)) := h.map (K.const_bd L)

theorem partials (h : Tame f) (i : ι) : Tame (pd i f) :=
  ⟨fun hx => by simpa using (h.sym hx).pd (l := ⊤) i le_top⟩

theorem der [Fintype ι] (h : Tame f) : Tame (fderiv ℝ f) :=
  ⟨fun hx => sym_der (h.sym hx).drift⟩

theorem self (h : Tame f) : Shadow d f f :=
  ⟨h, h, by simp only [sub_self]; exact fun _ => .zero⟩

variable [Fintype ι]

theorem drift_lip
    (h : ∀ z : ℋ E, K.Bd 0 z → K.g.Drift ⊤ f z (fun _ => 1) 1)
    (hx : K.Bd 0 x) (hy : K.Bd 0 y) :
    K.g.Dom (f x - f y) ‖x - y‖ := by
  refine Gauge.dom_segment' fun z hz => ?_
  have hz' : K.Bd 0 z := by
    evrw [← Ev.all (sub_zero z)]
    exact .of_dom (.on_segment (by simpa using hy.dom) (by simpa using hx.dom) hz)
  refine ⟨(h _ hz').uc.diff le_top, ?_⟩
  simpa using (sym_der (h _ hz')).val.eval (show K.g.Dom (x-y) ‖x-y‖ by dominance only)

theorem lip (h : Tame f) (hx : K.Bd 0 x) (hy : K.Bd 0 y) :
    K.g.Dom (f x - f y) ‖x - y‖ :=
  drift_lip (fun _ hz => (h.sym hz).drift) hx hy

theorem of_drift
    (h : ∀ z : ℋ E, K.Bd 0 z → K.g.Drift ⊤ f z (fun _ => 1) 1)
    (h0 : K.Bd 0 (f 0)) : Tame f := by
  refine ⟨fun {x} hx => (h _ hx).sym ?_⟩
  have hl := drift_lip h hx .zero
  simp only [sub_zero] at hl
  evrw [← Ev.all (sub_add_cancel (f x) (f 0))]
  exact (hl.trans (by dominance only [hx])).add (by dominance only [h0])

/-- Interpolate to derivative bounds, paying for a possibly smaller aperture. -/
theorem sharpen_on (h : Tame f) {b : ℝ} (hb : b ≤ 0)
    (v : ∀ y : ℋ E, K.Bd b y → K.Bd d (f y))
    (hx : K.Bd b x) : K.g.Sym ⊤ f x (fun _ => K.val ^ (-b)) (K.val ^ d) := by
  have ne : Ev (K.val ^ (-b) ≠ 0) := Ev.all (Real.rpow_pos_of_pos K.pos _).ne'
  have p {y : ℋ E} (hy : K.g.Box (fun _ => K.val ^ (-b)) (y-x) 1) : K.Bd b y := by
    have z := (Gauge.Box.iso ne).mp hy
    evrw [← Ev.all (sub_add_cancel y x)]
    dominance only [z, hx]
  refine Gauge.renew_box (fun _ => ne) ⟨-d, fun _ hy => ?_⟩ (fun _ hy => (v _ (p hy)).dom)
  exact ((h.sym ((p hy).mono hb)).mono (by dominance only)).cost fun _ => by dominance only [hb]

theorem sharpen (h : Tame f) (v : ∀ y : ℋ E, K.Bd 0 y → K.Bd d (f y))
    (hx : K.Bd 0 x) : K.g.Sym ⊤ f x (fun _ => 1) (K.val ^ d) := by
  simpa using h.sharpen_on le_rfl v hx

theorem sharpen_word (h : Tame f) (v : ∀ y : ℋ E, K.Bd 0 y → K.Bd d (f y))
    (hx : K.Bd 0 x) (w : List ι) : K.Bd d (pds w f x) := by
  exact .of_dom (by simpa using (h.sharpen v hx).bound w le_top)

end Tame

namespace Shadow

theorem comp [Axes F κ] [Fintype κ] {u v : ℋ (F → G)} (a : Shadow d u v)
    (h : Shadow d f g) : Shadow d (fun x => u (f x)) (fun x => v (g x)) := by
  refine ⟨a.left.comp h.left, a.right.comp h.right, fun hx => ?_⟩
  bdrew [a.error (h.left.val hx)] only
  dominance only [a.right.lip (h.left.val hx) (h.right.val hx), h.error hx]

theorem clm (h : Shadow d f g) (L : F →L[ℝ] G) :
    Shadow d (fun x => L (f x)) (fun x => L (g x)) :=
  ⟨h.left.clm L, h.right.clm L, fun hx =>
    .of_dom (by simpa using (h.error hx).dom.clm L)⟩

variable [Fintype ι]

theorem jet (h : Shadow d f g) (hx : K.Bd 0 x) (w : List ι) :
    K.Bd d (pds w f x - pds w g x) := by
  refine ((h.left.sub h.right).sharpen_word (fun _ hy => h.error hy) hx w).congr ?_
  evt [(h.left.sym hx).uc w.length le_top, (h.right.sym hx).uc w.length le_top] with a b
  exact pds_sub w a b

theorem der (h : Shadow d f g) (hx : K.Bd 0 x) :
    K.Bd d (fderiv ℝ f x - fderiv ℝ g x) := by
  have r := (h.left.sub h.right).sharpen (fun _ hy => h.error hy) hx
  refine .of_dom ((sym_der r.drift).val.congr ?_)
  evt [h.left.diff hx, h.right.diff hx] with a b
  exact fderiv_fun_sub a b

theorem partials (h : Shadow d f g) (i : ι) : Shadow d (pd i f) (pd i g) :=
  ⟨h.left.partials _, h.right.partials _, fun hx => h.jet hx [i]⟩

end Shadow

theorem Shadow.sub {u v : ℋ (E → F)} (h : Shadow d f g) (j : Shadow d u v) :
    Shadow d (fun x => f x - u x) (fun x => g x - v x) := by
  refine ⟨h.left.sub j.left, h.right.sub j.right, fun hx => ?_⟩
  simpa only [sub_sub_sub_comm] using (h.error hx).sub (j.error hx)

theorem Tame.dot {u v : ℋ (E → X 3)} (h : Tame u) (j : Tame v) :
    Tame (fun x => u x ⬝ᵥ v x) :=
  ⟨fun hx => by simpa using SymbolEst.dot (h.sym hx) (j.sym hx)⟩

theorem Shadow.dot {u v a b : ℋ (E → X 3)} (h : Shadow d u v) (j : Shadow d a b) :
    Shadow d (fun x => u x ⬝ᵥ a x) (fun x => v x ⬝ᵥ b x) := by
  refine ⟨h.left.dot j.left, h.right.dot j.right, fun hx => ?_⟩
  bdrew [h.error hx, j.error hx] only [h.left.val hx, j.right.val hx]
  simp only [sub_self]
  exact .zero

end

namespace Shadow

variable {d : ℝ} {f g : ℋ (X 3 → Pose)}

theorem position (h : Shadow d f g) : Shadow d (positionError f) (positionError g) :=
  ((h.clm (.fst ..)).sub Tame.id.self).clm scrL

theorem vertical (h : Shadow d f g) (i : Fin 3) :
    Shadow d (verticalError f i) (verticalError g i) :=
  (h.clm (.snd ..)).dot ((h.clm (.fst ..)).partials i)

theorem tests (h : Shadow d f g) (J : ℕ) : K.Bd d (test J f - test J g) :=
  .of_dom (.prodMk (.pi (fun w => (h.position.jet .zero w.seq).dom))
    (.pi (fun w => ((h.vertical w.val.2).jet .zero w.val.1.seq).dom)))

end Shadow

/-! ## Magnification -/

@[simp] theorem magnify_zero (f : Pose → Pose) (z : Pose) (L : ℝ) :
    magnify f z L 0 = 0 := by simp [magnify]

theorem magnify_eq (f : Pose → Pose) (z : Pose) {L : ℝ} (h : L ≠ 0) (x : Pose) :
    f (z + L • x) = f z + L • magnify f z L x := by
  simp [magnify, smul_smul, h]

section

variable {L : ℋ ℝ} {z x : ℋ Pose} {f : ℋ (Pose → Pose)}

theorem tame_magnify
    (h : ∀ x : ℋ Pose, K.Bd 0 x →
      K.g.Drift ⊤ f (z + L • x) (fun _ => L⁻¹) L) :
    Tame (magnify f z L) := by
  refine Tame.of_drift (fun x hx => ?_) (by simpa only [magnify_zero] using Scale.Bd.zero)
  have turn (a : ℋ ℝ) : K.g.Dom (a • ContinuousLinearMap.id ℝ Pose) a := by
    simpa using (Gauge.Dom.refl (G := K.g) (a := a)).smul
      (Gauge.Dom.const (ContinuousLinearMap.id ℝ Pose))
  have s : K.g.Dom (L⁻¹ * L) 1 := by dominance only
  have d : K.g.Drift ⊤ (fun y => z + L • y) x (fun _ => 1) L := by
    refine (Gauge.Drift.const z).add ?_
    exact (Gauge.Drift.id.map (turn L)).mono (by simpa using Gauge.Dom.refl)
  have hf := (h _ hx).comp (f := fun y => z + L • y) (d.fits fun _ => s)
  exact ((hf.sub (.const (f z))).map (turn L⁻¹)).mono s

variable [Epoch]

theorem Zoom.size (q : Zoom L) : K.Bd 0 L := by dominance only [q.small]
theorem Zoom.nz (q : Zoom L) : Ev (L ≠ 0) := q.large.ne_zero
theorem Zoom.cv (q : Zoom L) (hx : K.Bd 0 x) : Cv (L • x) 0 := by
  rw [cv_zero_iff]
  dominance only [q.small, hx]

theorem Zoom.drift (q : Zoom L) (h : ordinary.Sym ⊤ f z (fun _ => 1) 1) :
    K.g.Drift ⊤ f z (fun _ => L⁻¹) L := by
  refine ⟨h.uc, fun w hn _ _ => (h.bound w le_top).of_ordinary.trans ?_⟩
  obtain _|⟨i, w⟩ := w
  · contradiction
  simp only [List.map_cons, List.map_const', List.prod_cons, List.prod_replicate,
    one_pow, mul_one, inv_pow]
  dominance only [q.size, q.nz]

omit [Epoch] in
private theorem rad_two (f : Pose → Pose) (z x : Pose) (L : ℝ) (h : L ≠ 0) :
    L⁻¹ • (f (z + L • x) - radPoly 2 f z (L • x)) =
    magnify f z L x - fderiv ℝ f z x := by
  simp [radPoly, Finset.sum_range_succ, iteratedFDeriv_one_apply,
    magnify, ← sub_sub, smul_sub, smul_smul, h]

theorem Zoom.linearize (q : Zoom L)
    (h : ∀ x : ℋ Pose, K.Bd 0 x → ordinary.Sym ⊤ f (z + L • x) (fun _ => 1) 1)
    (hx : K.Bd 0 x) :
    K.g.Dom (magnify f z L x - fderiv ℝ f z x) L := by
  have t : K.g.Dom (f (z + L • x) - radPoly 2 f z (L • x)) (1 * L^2) := by
    refine Gauge.TopBound.taylor (c := fun _ => 1) (fun r hr => ?_)
      ((Gauge.Box.iso (Ev.all one_ne_zero)).mpr ?_)
    · evrw [Ev.all (smul_comm r L x)]
      obtain ⟨a, ha, hcv⟩ := exists_cv_mem isCompact_Icc hr
      exact ((h (r • x) (by dominance only [hx, hcv.dom])).of_ordinary.lower le_top).topBound
    · dominance only [hx]
  evrw [← q.nz.mono (fun e => rad_two f z x L e)]
  dominance only [t]

end

/-! ## Section cards in aperture variables -/

namespace Card

@[simp] theorem enter_zero (c : Card) (L : ℝ) : c.enter L 0 = 0 := magnify_zero ..
@[simp] theorem exit_zero (c : Card) (L : ℝ) : c.exit L 0 = 0 := magnify_zero ..

theorem launch_eq (c : Card) {L : ℝ} (h : L ≠ 0) (x : Pose) :
    c.launch (L • x) = c.base + L • c.enter L x := by
  simpa only [zero_add, base, enter] using magnify_eq c.launch 0 h x

variable {L : ℋ ℝ} {c r : ℋ Card} {x : ℋ Pose}

theorem Ok.center (h : Ok c) : Ev (c.encode c.base = 0) :=
  h.left cv_const

theorem Ok.exit_eq (h : Ok c) (p : Ev (L ≠ 0)) :
    Ev (∀ y, c.encode (c.base + L • y) = L • c.exit L y) := by
  evt [h.center, p] with a b
  intro y
  rw [magnify_eq c.encode _ b, a, zero_add]
  rfl

variable [Epoch]

theorem Ok.enter (h : Ok c) (q : Zoom L) : Tame (c.enter L) :=
  tame_magnify fun _ hx => q.drift (h.launch (by simpa using q.cv hx))

theorem Ok.exit (h : Ok c) (q : Zoom L) : Tame (c.exit L) :=
  tame_magnify fun _ hx => q.drift (h.encode (by simpa using q.cv hx))

theorem Ok.cancel_left (h : Ok c) (q : Zoom L) (hx : K.Bd 0 x) :
    Ev (c.exit L (c.enter L x) = x) := by
  evt [h.left (q.cv hx), h.exit_eq q.nz, q.nz] with a b l
  rw [launch_eq _ l, b] at a
  exact smul_right_injective _ l a

theorem Ok.cancel_right (h : Ok c) (q : Zoom L) (hx : K.Bd 0 x) :
    Ev (c.enter L (c.exit L x) = x) := by
  have b : Cv (c.base + L • x - c.base) 0 := by simpa using q.cv hx
  evt [h.right b, h.exit_eq q.nz, q.nz] with a b l
  rw [b, launch_eq _ l] at a
  exact smul_right_injective _ l (add_left_cancel a)

omit [Epoch] in
theorem Similar.base (h : Similar c r) : K.Negl (c.base - r.base) :=
  h cv_const

theorem Similar.enter {d : ℝ} (h : Similar c r) (e : Ok c) (b : Ok r) (q : Zoom L) :
    Shadow d (c.enter L) (r.enter L) := by
  refine ⟨e.enter q, b.enter q, fun {x} hx => ?_⟩
  simp only [Card.enter, magnify, zero_add]
  bdrew [h (q.cv hx), h cv_const] only [q.large]
  simp only [sub_self]
  exact .zero

end Card

theorem Shadow.invert {f g p q : ℋ (Pose → Pose)} {d : ℝ} (h : Shadow d f g)
    (l : Tame p) (r : Tame q)
    (a : ∀ {x : ℋ Pose}, K.Bd 0 x → Ev (f (p x) = x))
    (b : ∀ {x : ℋ Pose}, K.Bd 0 x → Ev (q (g x) = x)) :
    Shadow d p q := by
  refine ⟨l, r, fun {x} hx => ?_⟩
  have z := (r.self.comp h).error (l.val hx)
  evrw [a hx, b (l.val hx)] at z
  simpa using z.neg

theorem Card.Similar.exit [Epoch] {c r : ℋ Card} {L : ℋ ℝ} {d : ℝ}
    (h : Similar c r) (e : Ok c) (b : Ok r) (q : Zoom L) :
    Shadow d (c.exit L) (r.exit L) :=
  (h.enter e b q).invert (e.exit q) (b.exit q) (e.cancel_right q) (b.cancel_left q)

section
open scoped Price

variable [Epoch]

/-- Shutter error exponent (K scale). -/
@[price_unfold] def shutterRate : ℝ := a * -dr

theorem rate_neg [Ladder] : shutterRate < 0 := by price only

theorem bd_shutter {E : Type} [SeminormedAddCommGroup E] (x : ℋ E) :
    K.Bd shutterRate x ↔ K.g.Dom x shutter := by
  constructor <;> intro h <;> dominance only [h]

namespace Card.Pinned

variable {c : ℋ Card} {e : ℋ Endpt} {L : ℋ ℝ}

theorem idealExit (h : Pinned c e) : K.Bd 0 (e.exit stationI) := by
  have t := sym_der (h.encode (z := c.base) (by simp)).drift
  bdrew [← h.derivative] only
  exact .of_dom (by simpa using t.val.of_ordinary (G := K.g))

variable [Ladder]

theorem exits (h : Pinned c e) (q : Zoom L) :
    Shadow shutterRate (c.exit L) (e.exit stationI) := by
  refine ⟨h.toOk.exit q, .linear h.idealExit, fun hx => ?_⟩
  bdrew [← h.derivative] only [hx]
  have z := q.linearize (z := c.base)
    (fun _ hu => h.encode (by simpa using q.cv hu)) hx
  unfold Card.exit
  exact .of_dom (z.trans (by dominance only [q.small]))

theorem enters (h : Pinned c e) (q : Zoom L) (b : K.Bd 0 (e.enter stationI))
    (p : Ev (∀ w, e.enter stationI (e.exit stationI w) = w)) :
    Shadow shutterRate (c.enter L) (e.enter stationI) :=
  (h.exits q).invert (h.toOk.enter q) (.linear b) (h.toOk.cancel_left q)
    (fun _ => p.mono (fun t => t _))

end Card.Pinned

end

/-! ## Comparing two panels -/

variable {n : ℕ}

namespace Panel

@[simp] theorem pass_first (p : Panel n) (y : X 3) :
    p.pass 0 y = p.enter (horizontal y) := route_zero ..

theorem pass_next (p : Panel n) (i : Fin n) (y : X 3) :
    p.pass i.succ y = p.cross i (p.pass i.castSucc y) := route_succ ..

structure Compare (d : ℝ) (p q : ℋ (Panel n)) : Prop where
  enter : Shadow d p.enter q.enter
  cross (j) : Shadow d (p.cross j) (q.cross j)
  exit : Shadow d p.exit q.exit
  align : Shadow d (align p.A) (align q.A)

namespace Compare

variable {p q : ℋ (Panel n)} {d : ℝ}

theorem pass (h : Compare d p q) (j : Fin (n+1)) :
    Shadow d (p.pass j) (q.pass j) := by
  induction j using Fin.induction with
  | zero =>
    have e (p : Panel n) : p.pass 0 = _ := funext (pass_first p)
    simp only [e]
    exact h.enter.comp (Tame.linear (K.const_bd horizontal)).self
  | succ j ih =>
    have e (p : Panel n) : p.pass j.succ = _ := funext (pass_next p j)
    simp only [e]
    exact (h.cross j).comp ih

theorem sheet (h : Compare d p q) : Shadow d p.sheet q.sheet :=
  h.align.comp (h.exit.comp (h.pass _))

end Compare
end Panel

/-! ## Ideal geometry of a scan and the period shift -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cv.tx_bd {E : Type} [SeminormedAddCommGroup E] {x : ℋ E} {b : E}
    (h : Cv x b) : K.Bd 0 x :=
  .of_dom (by simpa using h.dom.of_ordinary (G := K.g))

section

variable [Epoch] [TxBase] {s t : ℋ (Scan n)} {c₀ : Cell txJ n}

namespace Scan.Good

variable (h : Good s c₀)
include h

theorem tracks : Tracks stationMet (lay s.cell c₀) :=
  h.limit.toGood.tracks ambient h.cv

theorem current : Ev (s.cell.Good stationI district maxSpan) :=
  (ambient.good_strict TxBase.ground.district h.tracks.close h.limit.toGood h.limit.strict).mono
    fun t => t.1

theorem align_cv : Cv (align s.cell.A) (align c₀.A) :=
  ((Reg.id (k := 1)).A.align h.tracks.det.ne').close h.tracks.close

theorem align_tame : Tame (align s.cell.A) :=
  .linear h.align_cv.tx_bd

theorem leg_live (j : Fin n) : Ev ((s.cell.leg stationI j).Live stationI) := by
  evt [h.current, env] with hc g
  exact (hc.block.sound j).live g.flowing _

theorem period_ap (j : Fin n) :
    Ev ((s.leg j).apOut stationI txJ = (s.cell.leg stationI j).apOut stationI txJ) := by
  evt [h.leg_live j, env] with hl g
  obtain ⟨_, r⟩ := g.regular
  exact congrFun (hl.shift_apOut r (g.periodic _)) _

theorem period_stage (j : Fin n) :
    Ev (∀ u, (s.leg j).ap stationI txJ (u + mark s.epoch) =
      (s.cell.leg stationI j).ap stationI txJ u) := by
  evt [h.leg_live j, env] with hl g
  obtain ⟨_, r⟩ := g.regular
  exact hl.shift_ap r (g.periodic _) _

theorem period_out (j : Fin n) :
    Ev ((s.leg j).out stationI = ((s.cell.block.cast j).finish stationI).z) := by
  evt [h.leg_live j, env, h.current] with hl g hc
  obtain ⟨_, r⟩ := g.regular
  exact (hl.shift_out r (g.periodic _)).trans (hc.out g.flowing _)

theorem period_par (j : Fin n) :
    Ev ((s.leg j).transport stationI (s.leg j).stop 1 =
      (s.cell.leg stationI j).transport stationI (s.cell.leg stationI j).stop 1) := by
  evt [h.leg_live j, env] with hl g
  obtain ⟨_, r⟩ := g.regular
  exact congrFun (hl.shift_transport r (g.periodic _) _) _

/-! ## Crossing maps -/

omit [TxBase] in
theorem cross_tame (j : Fin n) : Tame (s.panel.cross j) := by
  refine tame_magnify (f := (s.leg j).realOut s.metric) (z := (s.leg j).z)
    (L := s.aperture) (fun x hx => ?_)
  have r := ((h.mimic j).clear hx).pose
  simp only [inv_inv] at r
  exact (r.cost (c' := Sum.elim (fun _ => s.aperture⁻¹) (fun _ => s.aperture⁻¹))
    (by rintro (_|_) <;> exact Gauge.Dom.refl)).curryRight (fun _ _ => trivial)

variable [Ladder]

omit [TxBase] in
theorem shadow_leg (j : Fin n) :
    Shadow shutterRate (s.panel.cross j) ((s.leg j).apOut stationI txJ) := by
  refine ⟨h.cross_tame j, ⟨fun hx => ?_⟩, fun hx => ?_⟩
  · have p : K.Bd 0 shutter := ((bd_shutter _).mpr .refl).mono rate_neg.le
    have z : K.g.Dom shutter 1 := by simpa using p.dom
    exact (((h.cross_tame j).sym hx).sub (((h.mimic j).ap hx).mono z)).congr
      (Ev.all (Filter.Eventually.of_forall (fun y => (sub_sub_cancel _ _).symm)))
  · exact (bd_shutter _).mpr ((h.mimic j).ap hx).val

theorem compare : Panel.Compare shutterRate s.panel (s.cell.panel stationI) where
  enter := h.left.enters h.zoom h.tracks.enter_close.cv.tx_bd (by
    evt [h.current, env] with hc g
    exact hc.block.left.enter_exit g.flowing)
  exit := h.right.exits h.zoom
  cross j := by
    have t := h.shadow_leg j
    evrw [h.period_ap j] at t
    exact t
  align := h.align_tame.self

end Scan.Good

theorem Scan.Similar.compare (g : Similar s t) (h : Good s c₀) (k : Good t c₀)
    (d : ℝ) : Panel.Compare d s.panel t.panel where
  enter := by
    change Shadow d (s.left.enter s.aperture) (t.left.enter t.aperture)
    -- transport error at equal scales
    refine ⟨h.left.toOk.enter h.zoom, k.left.toOk.enter k.zoom, fun hx => ?_⟩
    evrw [← g.scale]
    exact (g.left.enter h.left.toOk k.left.toOk h.zoom).error hx
  exit := by
    refine ⟨h.right.toOk.exit h.zoom, k.right.toOk.exit k.zoom, fun {x} hx => ?_⟩
    change K.Bd d (s.right.exit s.aperture x - t.right.exit t.aperture x)
    evrw [← g.scale]
    exact (g.right.exit h.right.toOk k.right.toOk h.zoom).error hx
  align := by
    refine ⟨h.align_tame, k.align_tame, fun hx => ?_⟩
    have e : Ev (s.panel.A = t.panel.A) := g.brief.mono fun hs => congrArg Prod.snd hs
    evrw [e]
    simp only [sub_self]
    exact .zero
  cross j := by
    refine ⟨h.cross_tame j, k.cross_tame j, fun {x} hx => ?_⟩
    change K.Bd d ((s.leg j).realAp s.metric s.aperture x
      - (t.leg j).realAp t.metric t.aperture x)
    evrw [← g.scale]
    exact (g.moves j).ap [] hx d

end

/-! ## Center observations

The other readings (gaps and angles) only use a short list of center
observations: two end poses, then the starting mark, ending mark and
transport for each leg. So they reduce to an ordinary-scale smooth
dependence on those observations.
-/

namespace Cache
variable (n : ℕ)
memo_space (Logbook n)
end Cache

section

variable {J : ℕ}

def Cell.log (c : Cell J n) (G : Met) : Logbook n :=
  ((c.left.z, c.right.z), fun j => ((c.block.cast j).begin,
    (c.block.cast j).finish G, (c.leg G j).transport G (c.leg G j).stop 1))

theorem Cell.Good.log_read {G : Met} {D : District} {s : ℝ} {c : Cell J n}
    (h : c.Good G D s) (g : Flowing G) :
    (c.log G).read G = (c.read G).1 :=
  Prod.ext rfl (funext fun j => (h.block.sound j).angle_sin g (c.kicks j))

namespace Focus

variable {G : 𝕊 Met} {c : Cell J n} (h : Focus G c)
include h

theorem log : Reg 1 (fun d => d.log G) c :=
  (Reg.id.left.snd.pair Reg.id.right.snd).pair
    (.pi fun j => (h.casting j).reg.cast_begin.pair ((h.casting j).finish.pair
      ((h.leg j).transport (h.leg j).stop (.fix _))))

theorem spin (j : Fin n) :
    Reg 1 (fun b => b.spin G j) (c.log (tip G)) := by
  have e := (Reg.id (k := 1) (x := c.log (tip G))).snd.apply j
  have last := (h.sound j).last
  exact ((h.ambient.frame e.snd.fst last).invMat (last.valid h.ambient.limit).det).mm
    (e.snd.snd.mm (h.ambient.frame e.fst (h.sound j).first))

theorem log_read : Reg 1 (fun b => b.read G) (c.log (tip G)) :=
  (Reg.gaps Reg.id.fst.fst Reg.id.fst.snd
    (.pi fun j => (Reg.id.snd.apply j).fst.snd)
    (.pi fun j => (Reg.id.snd.apply j).snd.fst.snd)).pair
    (.pi fun j => ((h.spin j).apply _).apply _)

end Focus

end

variable [Epoch] [TxBase] {s t : ℋ (Scan n)} {c₀ : Cell txJ n}

omit [TxBase] in
theorem Scan.Similar.log_negl (g : Similar s t) (h : Good s c₀) (k : Good t c₀) :
    K.Negl (s.log - t.log) := by
  refine fun d => .of_dom (.prodMk
    (.prodMk (g.left.base d).dom (g.right.base d).dom)
    (.pi fun j => .prodMk ?_ (.prodMk (.prodMk ?_ ((g.moves j).out d).dom)
      ((g.moves j).par d).dom)))
  · exact (Reg.id.cast j).cast_begin.stable h.cv k.cv (g.close d).dom
  · exact (Reg.id.cast j).fst.snd.fst.stable h.cv k.cv (g.close d).dom

variable [Ladder]

namespace Scan.Good

variable (h : Good s c₀)
include h

theorem log_error : K.g.Dom (s.log - s.cell.log stationI) shutter := by
  have a : K.g.Dom (s.left.base - s.cell.left.z) shutter :=
    by dominance only [h.left.base]
  have b : K.g.Dom (s.right.base - s.cell.right.z) shutter :=
    by dominance only [h.right.base]
  refine .prodMk (a.prodMk b) (.pi fun j => ?_)
  have c := (h.mimic j).out
  evrw [h.period_out j] at c
  have d := (h.mimic j).par .zero
  simp only [smul_zero, add_zero] at d
  evrw [h.period_par j] at d
  refine .prodMk ?_ (.prodMk (.prodMk ?_ c) d)
  · exact Gauge.Dom.zero.congr (Ev.all (sub_self _).symm)
  · exact Gauge.Dom.zero.congr (Ev.all (sub_self _).symm)

omit [Ladder] in
theorem ideal_log : Cv (s.cell.log stationI) (c₀.log flatI) :=
  h.tracks.log.close h.tracks.close

theorem log_cv : Cv s.log (c₀.log flatI) :=
  h.ideal_log.perturb_bd ((bd_shutter _).mpr h.log_error) rate_neg

theorem begin_cv (j : Fin n) :
    Cv (s.begin j) (c₀.block.cast j).begin :=
  (tendsto_pi_nhds.mp h.log_cv.snd_nhds j).fst_nhds

theorem finish_cv (j : Fin n) :
    Cv (s.finish j) ((c₀.block.cast j).finish flatI) :=
  (tendsto_pi_nhds.mp h.log_cv.snd_nhds j).snd_nhds.fst_nhds

theorem par_cv (j : Fin n) :
    Cv (s.par j) ((c₀.log flatI).2 j).2.2 :=
  (tendsto_pi_nhds.mp h.log_cv.snd_nhds j).snd_nhds.snd_nhds

/-- Readings agree to shutter precision on a good scan. -/
theorem mismatch :
    K.g.Dom (s.read - s.cell.read stationI) shutter := by
  have p : K.g.Dom (s.log.read stationI - (s.cell.log stationI).read stationI) shutter :=
    h.tracks.log_read.stable h.log_cv h.ideal_log h.log_error
  have e : Ev ((s.cell.log stationI).read stationI = (s.cell.read stationI).1) :=
    (h.current.and env).mono fun z => z.1.log_read z.2.flowing
  evrw [e] at p
  exact .prodMk p ((bd_shutter _).mp (h.compare.sheet.tests txJ))

/-- Readings agree to negligible precision on similar good scans. -/
theorem stable (k : Good t c₀) (g : Similar s t) : K.Negl (s.read - t.read) :=
  fun d => .of_dom (.prodMk
    (h.tracks.log_read.stable h.log_cv k.log_cv (g.log_negl h k d).dom)
    ((g.compare h k d).sheet.tests txJ).dom)

end Scan.Good

end

end Transmit

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
