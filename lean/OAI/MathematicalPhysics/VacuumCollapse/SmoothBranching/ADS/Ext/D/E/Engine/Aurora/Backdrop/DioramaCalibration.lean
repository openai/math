module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Backdrop.DioramaScript
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Calibration through EH windows

We verify the kernel formulas, including actual propagation with the
rail average and primitive. We also exploit exact TT retention and
the resulting locality when all resonant TT is trimmed out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Backdrop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {m : Menu}

open Anchor Axis

/-! ## Coupling pixels and windows -/

omit [Request] [Design] [Forecast] in section

variable (w : Window) (q : K4)

/-- In-window metric components with phase stripped. -/
def strip : KM →ₗ[KC] KM :=
  (w.e q)⁻¹ • (w.pixel q).linear_Y.mk' _

theorem in_window (y) : w.Y y q = strip w q (y (w.chart q)) := rfl

theorem label_eq (y) :
    w.label y q = (w.e q)⁻¹ • (w.pixel q).label (y (w.chart q)) := by
  rw [Window.label, Window.Y, (SW.lin_readTT ..).map_smul, smul_comm]
  rfl

theorem make_eq (y) :
    w.make y q = (w.e q)⁻¹ • (w.pixel q).make (y (w.chart q)) := by
  funext i
  simp only [Window.make, Window.F, Pi.smul_apply, smul_eq_mul,
    Window.pixel, Pixel.make, Pixel.load, (SW.lin_pair _).map_smul,
    mul_inv_rev, EE.half, map_inv₀, map_ofNat]
  ring

private theorem load_f (y) :
    (w.e q)⁻¹ • (w.pixel q).load (y (w.chart q)) = (w.vol q)⁻¹ • w.F y q := by
  simp only [Pixel.load, Window.pixel, Window.F, smul_smul]
  congr 1
  ring

/-- TT input for averaging or propagation in the window. -/
def line (o : Use) : MF → K4 → SW.Lane KC :=
  match o with
  | .C => w.label
  | .T => w.make

theorem line_eq (o y) :
    line w o y q = (w.e q)⁻¹ • send o (w.pixel q) (y (w.chart q)) := by
  cases o
  · exact label_eq ..
  · exact make_eq ..

variable {w q} (g : w.Good) (pq : q ∈ w.S)
include g pq

-- Same cancellation as Lyre.forward_back in G sector.

private theorem forward (A) :
    (w.pixel q).Y ((w.pixel q).back A) = A := by
  have inv := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (g.jac_good _ pq))
  simp only [Pixel.Y, Pixel.back, Window.pixel, mul_smul_comm, smul_mul_assoc,
    smul_inv_smul₀ g.scale, ← mul_assoc, ← Matrix.transpose_mul, inv,
    Matrix.transpose_one, one_mul]
  rw [mul_assoc, inv, mul_one]

theorem strip_back (A) :
    strip w q ((w.pixel q).back A) = (w.e q)⁻¹ • A :=
  congrArg ((w.e q)⁻¹ • ·) (forward g pq A)

theorem strip_emit (z) :
    strip w q ((w.pixel q).emit z) = w.render q ((w.e q)⁻¹ • z) := by
  rw [Pixel.emit, strip_back g pq, (w.lin_render _).map_smul]
  rfl

theorem label_emit (s : w.secular) (z) :
    (w.pixel q).label ((w.pixel q).emit z) = z := by
  rw [Pixel.label, Pixel.emit, forward g pq]
  change (w.amp q)⁻¹ • SW.readTT (w.u q) (w.h q) (w.amp q • SW.writeTT (w.h q) z) = z
  rw [(SW.lin_readTT ..).map_smul, inv_smul_smul₀ (g.amp_ne s _ pq)]
  exact (g.frame s _ pq).read_write z

theorem strip_slice (y) :
    strip w q ((w.pixel q).slice (y (w.chart q))) = w.slice y q := by
  rw [Pixel.slice, strip_back g pq, Window.slice, Window.Y, (SW.lin_cut ..).map_smul]
  rfl

private theorem strip_sol {L : KM → KM} (hl : IsLinearMap KC L) (y) :
    strip w q ((w.pixel q).n2 •
      (w.pixel q).back (L ((w.pixel q).load (y (w.chart q))))) =
      (w.fine q * (w.n^2 * w.vol q)⁻¹) • L (w.F y q) := by
  rw [map_smul, strip_back g pq, ← hl.map_smul, load_f,
    hl.map_smul, smul_smul]
  congr 1
  simp only [Window.pixel, mul_inv_rev]
  ring

theorem strip_virtual (s : w.secular = false) (y) :
    strip w q ((w.pixel q).invert (y (w.chart q))) = w.principal y q := by
  rw [Window.principal, ite_eq_right (by simp [s])]
  exact strip_sol g pq (SW.lin_virtual ..) y

theorem strip_comp (s : w.secular) (y) :
    strip w q ((w.pixel q).comp (y (w.chart q))) = w.principal y q := by
  rw [Window.principal, ite_eq_left s]
  exact strip_sol g pq (SW.lin_complement ..) y

end

/-! ## Through a window -/
set_option linter.unusedSectionVars false -- common setting for setlist analysis

variable [Size] [Socket] [Wire] [Pane.Factory] {a : Backdrop j}
variable {c : j.a.Cell} {l : Ticket b.page} {q : KV 4}

abbrev win (a : Backdrop j) := a.box.window

local notation "W" => win a c l

theorem secular : (W).secular = decide l.1.Single := rfl
theorem scr (q) : (W).chart q = j.a.screen c q := rfl
theorem tapers (q) : (W).taper q = a.tap c q := rfl

namespace Good
variable (h : a.Good)
include h

section
variable {X : KV 4} (u : Here j l X c q)
include u

theorem clear_glass : (W).Good :=
  let ⟨_, v⟩ := u.anchor
  h.good v

theorem pixel : (W).pixel q = a.lens.pixel c l.1 q :=
  let ⟨_, v⟩ := u.anchor
  h.window_pixel v u.clue.patch

theorem stop (s y) : a.halt s l X y =
    s.atPixel (a.ink s c l) ((W).taper q) ((W).pixel q) y := by
  rw [h.halt_spot u.toSpot, now, h.pixel u, tapers]

theorem retained {r} (k : keep r l) (y) :
    a.halt (.buzz r) l X y =
      ((W).pixel q).emit (((W).pixel q).label y) := by
  rw [h.stop u]
  simp [Stop.atPixel, Stop.wet, Stop.action, ink, k]

theorem trim_emit {r} (k : keep r l) (t) :
    a.trim r l X ((a.lens.pixel c l.1 q).emit t) = 0 := by
  have s : (W).secular := by simp [secular, k.1.1]
  rw [trim_apply, h.retained u k, ← h.pixel u, label_emit (h.clear_glass u) u.seat s, sub_self]

/-- Key cancellation: if retained, trimmed tail paths transmit nothing
through a window. -/
theorem trim_tail {r} (k : keep r l) (o p t y) :
    a.trim r l X (a.coeff (.tail o p) l X t y) = 0 := by
  rw [h.packet_spot u.toSpot k.1]
  simp only [packet, relay, map_smul, h.trim_emit u k, smul_zero]

end

section

variable (u : Here j l ((a.win c l).chart q) c q)
include u

theorem retained_label {r} (k : keep r l) (y : MF) :
    strip W q (a.halt (.buzz r) l ((W).chart q) (y ((W).chart q))) =
    (W).render q ((W).label y q) := by
  rw [h.retained u k, label_eq, strip_emit (h.clear_glass u) u.seat]

theorem center_C (y : MF) :
    strip W q (a.center .C l ((W).chart q) (y ((W).chart q))) =
    (W).taper q • (W).slice y q := by
  rw [center, h.stop u]
  simp only [Stop.atPixel, Stop.action, Stop.wet, ink, one_smul, map_smul,
    strip_slice (h.clear_glass u) u.seat]

private theorem principal (y : MF) :
    let X := (W).chart q
    strip W q (a.halt .virt l X (y X) + a.halt .comp l X (y X)) =
      (W).taper q • (W).principal y q := by
  dsimp only
  simp only [h.stop u, Stop.atPixel, Stop.action, Stop.wet, ink]
  split
  · rw [zero_smul, zero_add, one_smul, map_smul, strip_comp (h.clear_glass u) u.seat]
    rw [secular, decide_eq_true ‹_›]
  · rw [zero_smul, add_zero, one_smul, map_smul, strip_virtual (h.clear_glass u) u.seat]
    rw [secular, decide_eq_false ‹_›]

theorem center_T (y : MF) :
    strip W q (a.center .T l ((W).chart q) (y ((W).chart q))) =
    (W).taper q •
      ((W).principal y q + a.ink .socket c l • (W).render q ((W).make y q)) := by
  rw [center, map_add, h.principal u, h.stop u]
  simp only [Stop.atPixel, Stop.action, Stop.wet, map_smul]
  rw [strip_emit (h.clear_glass u) u.seat, smul_add, make_eq, smul_comm (a.ink ..)]

private theorem local_diff (n : ¬OnRail l) (y f) :
    (W).Y (a.play .C l y - a.play .T l f) q =
    (W).taper q •
      ((W).algebraic y f q - a.ink .socket c l • (W).render q ((W).make f q)) := by
  rw [in_window, Pi.sub_apply, play, play, a.no_tails n, a.no_tails n, add_zero, add_zero, map_sub,
    h.center_C u, h.center_T u, Window.algebraic, ← sub_add_eq_sub_sub, smul_sub]

end

end Good

/-! ## Ruling calculation -/

def insert (w : Window) (q : K4) (o : Use) : SW.Lane KC →ₗ[K] KM :=
  (w.taper q • sign o • (w.lin_render q).mk' _).restrictScalars K

section
variable (w : Window) (q : K4)

theorem insert_eq (o x) : insert w q o x =
    w.taper q • sign o • w.render q x := rfl

private theorem strip_relay (g : w.Good) (pq : q ∈ w.S)
    (q' : K4) (o y) (wt : K) :
    strip w q
      (relay o (w.e q / w.e q') (w.taper q) wt (w.pixel q) (w.pixel q')
        (y (w.chart q'))) =
    insert w q o (wt • line w o y q') := by
  rw [insert_eq, ← IsScalarTower.algebraMap_smul KC wt]
  simp only [relay, map_smul, strip_emit g pq, line_eq]
  simp only [(w.lin_render _).map_smul, smul_smul]
  congr 1
  have hz := g.e _ pq
  rw [show (algebraMap K KC) wt = (wt : KC) from rfl]
  simp only [div_eq_mul_inv]
  linear_combination
    (w.e q')⁻¹ * w.taper q * sign o * (wt : KC) * mul_inv_cancel₀ hz

end

abbrev track (a : Backdrop j) (c : j.a.Cell) (l : Ticket b.page) :=
  a.box.schedule.rail c l.1.point

local notation "R" => track a c l q

namespace Good

variable (h : a.Good) (u : Here j l ((a.win c l).chart q) c q)
    (w : OnRail l)

include h u w

theorem licensed : a.box.schedule.Ready c l.1.point q :=
  h.optics.schedule.ready _ (working u.stamp w) (u.row w)

theorem packet_cost (o p y t) :
    strip W q (a.hit (.tail o p) l y ((W).chart q) t) =
    insert W q o (a.weight c l.1.point (take o) p q t •
      line W o y (a.fetch c l.1.point p q t)) := by
  obtain ⟨_, z⟩ := u.anchor
  have pf := h.fetch_patch (working u.stamp w) u.clue.patch p t
  rw [h.hit_spot u.toSpot w]
  simp only [packet, carrier, KC.phase_sub, ← h.pixel u, ← h.window_pixel z pf]
  exact strip_relay W q (h.clear_glass u) u.seat _ _ _ _

theorem lift_line (o) {y} (hy : Lifts y) :
    LiftsOn (fun s => line W o y ((R).curve s)) {s | Price 0 s} := by
  obtain ⟨_, z⟩ := u.anchor
  let U := {s : K | Price 0 s}
  let f := (R).curve
  have pf : ∀ s ∈ U, f s ∈ Glass.patch := fun _ hs =>
    (h.geo.move _ (working u.stamp w) u.clue.patch
      ((show Price _ _ from hs).sub u.clue.patch.2)).1
  have hf : LiftsOn f U :=
    (LiftsOn.const q).add ((LiftsOn.id.sub (.const _)).smul (.const _))
  have hs := h.lift_screen (.const c) hf pf
  have he : LiftsOn (fun s => ((W).e (f s))⁻¹) U := by
    have t : LiftsOn (fun s => KC.phase (j.a.tel c (receipt l.1) (f s))) U :=
      ((LiftsOn.pair (.const c) (LiftsOn.pair (.const _) hf)).post h.bells.tel).phase
    exact t.inv (by intros; exact KC.phase_ne_zero _)
  have hp := h.lift_pixel (.const c) hf pf (.const l.1) fun _ _ => (cartInt_prod.mp u.lattice).1
  refine (he.smul (LiftsOn.pi (send_oils linseed o hp (hs.post hy).entry))).congr ?_
  intro s ms
  dsimp only
  rw [line_eq, h.window_pixel z (pf s ms)]
  rfl

theorem insert_sum (o y) :
    strip W q (a.tails o l y ((W).chart q)) =
      insert W q o (∑ p, ∫ᶻ t in 0..1, a.weight c l.1.point (take o) p q t •
        line W o y (a.fetch c l.1.point p q t)) := by
  change ((strip W q).restrictScalars K) _ = _
  rw [tails, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Backdrop.read, map_integralZ, map_integralZ]
  exact congrArg _ (funext fun t => h.packet_cost u w o p y t)

theorem tails_C {y} (hy : Lifts y) :
    strip W q (a.tails .C l y ((W).chart q)) =
    insert W q .C ((R).average (fun s => (W).label y ((R).curve s))) := by
  rw [h.insert_sum u w]
  exact congrArg _ ((h.licensed u w).average _ (h.lift_line u w .C hy)).symm

theorem tails_T {y} (hy : Lifts y) :
    strip W q (a.tails .T l y ((W).chart q)) =
    insert W q .T ((R).take (fun s => (W).make y ((R).curve s)) (R).now) := by
  rw [h.insert_sum u w]
  exact congrArg _ ((h.licensed u w).take _ (h.lift_line u w .T hy)).symm

theorem forward_rail {y f} (hy : Lifts y) (hf : Lifts f) :
    (W).Y (a.play .C l y - a.play .T l f) q =
    (W).taper q • (W).along y f (R) (R).now := by
  have spot : (R).curve (R).now = q := ((h.licensed u w).good 0 le_rfl).here
  have z : a.ink .socket c l = 0 := by simp [ink, w]
  rw [in_window, Pi.sub_apply, play, play, map_sub, map_add, map_add, h.center_C u, h.center_T u,
    h.tails_C u w hy, h.tails_T u w hf, Window.along, spot, Window.algebraic, ((W).lin_render q).map_add]
  simp only [z, zero_smul, add_zero, insert_eq, sign, neg_smul, one_smul, smul_sub, smul_add, smul_neg]
  abel

end Good

theorem rail_shift (s) :
    track a c l ((R).curve s) = { (R) with now := s } := by
  have eq : (R).curve s 3 = s := by
    simp [track, Schedule.rail, move, Line.ruling]
    exact add_sub_cancel (q 3) s
  have t (x) :
      move j.a c l.1.point ((R).curve s) (x-s) =
      move j.a c l.1.point q (x-q 3) := by
    rw [move]
    change q + (s-q 3) • _ + _ = q + _ • _
    rw [add_assoc, ← add_smul, add_comm (s-q 3), sub_add_sub_cancel]
  change a.box.schedule.rail c l.1.point _ = _
  rw [Schedule.rail, eq]
  simp only [t]
  rfl

namespace Good
variable (h : a.Good)
include h

/-- Answers for arbitrary input lifts. -/
theorem answers (i : CartInt l) {job} (z : Anchor j c job l.1)
    {y f} (hy : Lifts y) (hf : Lifts f) :
    (W).Answers y f (a.play .C l y - a.play .T l f) where
  virtual s q pq := by
    rw [secular, decide_eq_false_iff_not] at s
    have n : ¬OnRail l := fun w => s w.1
    have no : a.ink .socket c l = 0 := by simp [ink, s]
    rw [h.local_diff (h.here i z pq rfl) n, no, zero_smul, sub_zero]
  plugged s q pq r := by
    rw [secular, decide_eq_true_eq] at s
    have n : ¬OnRail l := fun w => by rw [rail_eq, ite_eq_left w] at r; cases r
    have t : (W).socket q = a.ink .socket c l := by
      rw [ink, ite_eq_left ⟨s, n⟩]
      exact h.optics.juice ..
    rw [h.local_diff (h.here i z pq rfl) n, Window.plugged, ((W).lin_render q).map_smul, t]
  along _ q pq r eq := by
    rw [rail_eq] at eq
    split at eq
    swap; · cases eq
    rename_i w
    cases eq
    have g := (h.licensed (h.here i z pq rfl) w).good 0 le_rfl
    refine g.near.mono fun _ hs => ?_
    have v := h.forward_rail (h.here i z (as_seat w (g.maps hs)) rfl) w hy hf
    rw [rail_shift] at v
    exact v

/-! ## Calibration, retention and locality -/

theorem calibrated : a.box.Calibrated a.dock where
  windows _ _ := .rfl
  answers := by
    rintro k _ i ⟨_, _, z, rfl⟩ _ _ hy hf
    exact h.answers (stub_int i) z hy hf
  buzz := by
    rintro k _ i ⟨c, _, z, rfl⟩ r y q pq
    rw [in_window, buzz_eq]
    split
    · rename_i t
      exact h.retained_label (h.here (stub_int i) z pq rfl) t y
    · rename_i t; rw [a.muted t, map_zero]
  ignores _ _ := a.ignores

theorem resolution {k w} (i : CartInt k) (hw : w ∈ a.dock.plan.windows k) (r) (pq : q ∈ w.S) :
    (∀ y, w.Y (a.dock.buzz r k y) q = 0) ∨
    (∀ y, w.Y (y - a.dock.buzz r k y) q = w.rest y q) := by
  have t (y) := h.calibrated.buzz i hw r y q pq
  by_cases s : keep r (stub k)
  · have e : w.secular := by
      obtain ⟨_, _, _, rfl⟩ := hw
      exact decide_eq_true s.1.1
    exact .inr fun y => by
      rw [w.lin_Y.map_sub, Pi.sub_apply, t, ite_eq_left s, Window.rest, ite_eq_left e]
  · exact .inl fun y => (t y).trans (ite_eq_right s)

theorem trim_all_zero {k} (i : CartInt k) {y : MF} (hy : a.dock.plan.OnFace k y)
    (o p X t) :
    a.trim (.mac none) (stub k) X (a.hit (.tail o p) (stub k) y X t) = 0 := by
  by_cases m : X ∈ face j (eh k)
  swap; · rw [h.quiet i hy m, map_zero]
  unfold hit
  by_cases w : OnRail (stub k)
  · obtain ⟨_, _, u⟩ := h.on_face (stub_int i) m
    exact h.trim_tail u ⟨w, _, rfl, fun _ e => by cases e⟩ ..
  rw [a.coeff_tail w, map_zero]

theorem stationary {u} (v : a.Setlist u) {k} (i : CartInt k) (X) :
    ∃ L : KM →ₗ[KC] KM, ∀ {y}, a.dock.plan.OnFace k y →
      cutback a.dock u (.mac none) k y X = L (y X) := by
  induction v with
  | add _ _ ih₁ ih₂ =>
    obtain ⟨L, e⟩ := ih₁
    obtain ⟨L', f⟩ := ih₂
    rw [cut_add]
    exact ⟨L+L', fun hy => congrArg₂ (·+·) (e hy) (f hy)⟩
  | one p =>
    cases p with
    | home s =>
      let L := (a.halt_linear s (stub k) X).mk' _
      refine ⟨(a.trim (.mac none) (stub k) X).comp L, fun _ => ?_⟩
      rw [cut_eq, part, read_home]
      rfl
    | tail o p =>
      refine ⟨0, fun hy => ?_⟩
      simp only [cut_part, h.trim_all_zero i hy, integralZ_zero, LinearMap.zero_apply]

/-! ## Staying above the floor -/

theorem lit (pq : q ∈ (W).S) : b.Lit ((W).chart q) :=
  ⟨_, (base pq).1.2, rfl⟩

theorem tap_one (hi : Fuzzy b.stepup (b.ann.level ((W).chart q))) :
    (W).taper q = 1 :=
  (congrArg (fun x : K => (x : KC)) (h.optics.taper.one hi)).trans KC.ofK_one

theorem tap_disc (pq : q ∈ (W).S) (hi : Fuzzy b.stepup (b.ann.level ((W).chart q)))
    {v} (hv : High 0 (v-q)) : (W).taper v = 1 := by
  apply h.tap_one
  have s := (base pq).1
  obtain ⟨s', g, _⟩ := h.geo.layout.neighbors s hv
  refine hi.trans ?_
  rw [scr, scr, h.level s.1, h.level s'.1]
  exact (Fuzzy.refl _).perturb_right (h.geo.aperture.depth s.2).2.2 g

theorem clear_glow {job} (z : Anchor j c job l.1) (pq : q ∈ (W).S)
    (hi : Fuzzy b.stepup (b.ann.level ((W).chart q))) : (W).Clear q 0 where
  taper := h.tap_one hi
  rest := by rw [(W).lin_rest.map_zero]; rfl
  socket _ _ := by rw [(W).lin_label.map_zero]; rfl
  along _ r t := by
    refine ⟨⟨0, ?_⟩, ?_⟩
    · obtain ⟨w, rfl⟩ := onRail t
      intro s hs
      apply h.tap_disc pq hi
      change High 0 (q + (s-q 3) • _ - q)
      rw [add_sub_cancel_left]
      simpa only [add_zero] using! (mem_disc.mp hs).smul_price (h.price_ruling (h.ray z w.1))
    · rw [(W).lin_label.map_zero]; exact HasDifZ.const 0

theorem clear : ClearSky a.dock 0 := by
  rintro k _ _ ⟨_, _, z, rfl⟩ _ pq hi
  rw [Clock.mode_zero]
  exact h.clear_glow z pq hi

/-! ## Verification with the frequency plan -/

theorem weight : Clock.Weight a.dock.plan.range (priceTag b) :=
  h.fan.weight.of_subset fun _ t => t.2

variable (v : Weave a.lens a.vignette)
include v

theorem safe [Axis.Theory] [GenericTheory] [IntegrationTheory] : a.dock.Safe where
  calibrated := {
    nonempty := ⟨_, Set.mem_singleton _⟩
    bounded := v.bounded
    good := by rintro _ _ _ ⟨_, _, z, rfl⟩; exact h.good z
    cover := by
      rintro _ _ _ ⟨_, _, z, _, p, e⟩
      exact ⟨_, ⟨_, _, z, rfl⟩, _, p, e⟩
    C_safe := Axis.Theory.good_safe (h.nylon (a.set_kernel .C)).toGood
    T_safe := Axis.Theory.good_safe (h.nylon (a.set_kernel .T)).toGood
    respects := fun _ i _ y _ =>
      ⟨h.respects i.int y (a.set_kernel .C), h.respects i.int y (a.set_kernel .T)⟩
    answers := fun _ i _ _ _ hy _ hf _ hw => h.calibrated.answers i.int hw _ _ hy hf
    extra_zero := v.extra_void _ fun _ _ => by rw [Clock.mode_zero]; rfl
    extra_sub := fun x y => v.extra_sub x.extra y.extra
  }
  dc := fun i => i.1 rfl
  extra_sub := v.extra_sub
  extra_smul := v.extra_smul
  extra_void := v.extra_void
  C := h.nylon (a.set_kernel .C)
  T := h.nylon (a.set_kernel .T)
  buzz r := h.nylon (a.set_buzz r)
  paths_C := h.pathed (a.set_kernel .C)
  paths_T := h.pathed (a.set_kernel .T)
  paths_buzz r := h.pathed (a.set_buzz r)
  full := a.buzz_full
  local_eq _ _ _ _ _ _ e := by rw [buzz_eq, buzz_eq, e]
  resolution r _ i _ hw _ pq := (h.resolution i.int hw r pq).imp_right Or.inl

theorem solid : ∃ ε > 0, ∀ U, b.PocketWide U →
    (∀ ⦃X Y⦄, b.Step X Y → X ∈ U → Y ∈ U) →
      a.dock.Solid U (priceTag b) ε := by
  obtain ⟨_, p, g⟩ := h.gain
  refine ⟨_, p, fun U wu cu => {
    cost := by eprice [b.yr.pos]
    gain := p
    entropy := fun _ _ => h.weight.of_subset fun _ t => t.1.2
    checks := ?_
    tracks := ?_
  }⟩
  · rintro _ _ _ ⟨_, _, z, rfl⟩
    exact ⟨h.bounds z, g .., h.window_wide z wu, h.closed_on z cu⟩
  · intro y hy e k i w hw p
    apply v.tracks hy e k i w hw _ Set.inter_subset_left
    · obtain ⟨_, _, z, rfl⟩ := hw
      exact h.wide_on z wu
    · obtain ⟨_, _, z, rfl⟩ := hw
      exact h.closed_on z cu

end Good

/-! ## Matching through azimuth actions

Follow the same slide, also at every sample. Since the region
includes every step we charge for, it's enough to have input data
matching over that region.
-/

open Rotate T.Glide

section
variable (φ : Map)

theorem mirror_keep (r) (x : Ticket m) :
    keep r (mirror φ x) ↔ keep r x := by
  simp only [keep, mirror_onRail, mirror_fst, mirror_point]

theorem mirror_carrier (e q q') :
    carrier c (mirror φ e) q q' = φ.scalar (carrier c e q q') := by
  simp only [mirror, φ.scalar_apply, carrier]
  cases φ.star
  · rfl
  · simp only [Bool.cond_true, receipt_neg, tel_neg, KC.conj_phase, neg_sub_neg, neg_sub]

theorem stub_freq (k : Spool m) :
    stub (φ.freq false k) = mirror φ (stub k) := by
  unfold Map.freq mirror
  cases φ.star <;> rfl

theorem sign_spin (o) : φ.scalar (sign o) = sign o := by cases o <;> simp [sign]

theorem ink_spin (a : Backdrop j) (s c l) :
    a.ink s c (mirror φ l) = φ.scalar (a.ink s c l) := by
  cases s <;> simp [ink, mirror_fst, mirror_single, mirror_onRail, mirror_keep,
    apply_ite φ.scalar, a.sip_mirror]

end

variable {φ : Map} {X : KV 4} {u v : K}

namespace Good

variable (h : a.Good)
include h

section
variable (g : Waltz j c φ u v) (e : Here j l X c q)
include g e

theorem here_spin : Here j (mirror φ l) (φ.iso.pos X) c (slide u v q) := by
  obtain ⟨job, z⟩ := e.anchor
  refine h.here (job:=job) ?_ ?_ ?_ (by rw [g.screen e.clue.patch, e.scr])
  · unfold mirror; cases φ.star; exact e.lattice; exact e.lattice.neg
  · rw [mirror_fst]; exact z.mirror _
  · rw [mirror_fst]; exact h.seats_mirror _ _ _ e.seat

omit g in
theorem tap_slide (φ : Map) (u v) :
    a.tap c (slide u v q) = φ.scalar (a.tap c q) := by
  rw [tap, tap, h.level_slide _ _ e.seated.1, Map.scalar_ofK]

theorem halt_spin (s y) :
    a.halt s (mirror φ l) (φ.iso.pos X) (φ.mat y) =
      φ.mat (a.halt s l X y) := by
  have wet : φ.scalar (s.wet (a.tap c q)) = s.wet (φ.scalar (a.tap c q)) := by
    cases s <;> simp [Stop.wet]
  rw [h.halt_spot (h.here_spin g e).toSpot, h.halt_spot e.toSpot, now, now, Stop.atPixel, Stop.atPixel,
    ink_spin, h.tap_slide e φ, mirror_fst, φ.mat_smul, φ.mat_smul, wet]
  by_cases n : a.ink s c l = 0
  · rw [n, map_zero, zero_smul, zero_smul]
  obtain ⟨_, z⟩ := e.anchor
  have p := h.spin g z e.clue.patch
  congr 1
  congr 1
  cases s with
  | slice => exact p.slice (posture_sq ..) y
  | virt => exact p.invert (posture_sq ..) y
  | comp =>
    have sec : l.1.Single := of_not_not fun f => n (by simp [ink, f])
    exact p.comp (by simp [posture, sec]) y
  | socket =>
    have sec : l.1.Single := of_not_not fun f => n (by simp [ink, f])
    simp only [Stop.action, p.make (by simp [posture, sec]), p.emit]
  | buzz _ => simp only [Stop.action, p.label, p.emit]

private theorem relay_spin (w : OnRail l) (o x k) {q'} (pq : q' ∈ Glass.patch) (y) :
    relay o (φ.scalar x) (a.tap c (slide u v q)) (k : K)
      (a.lens.pixel c (mirror φ l.1) (slide u v q)) (a.lens.pixel c (mirror φ l.1) (slide u v q'))
      (φ.mat y) =
    φ.mat (relay o x (a.tap c q) k (a.lens.pixel c l.1 q) (a.lens.pixel c l.1 q') y) := by
  obtain ⟨_, z⟩ := e.anchor
  have p := h.spin g z e.clue.patch
  have p' := h.spin g z pq
  simp only [relay, φ.mat_smul, sign_spin, φ.scalar_ofK, h.tap_slide e φ]
  cases o
  · simp only [send, p'.label, p.emit]
  · simp only [send, p'.make (by simp [posture, w.1]), p.emit]

theorem hit_spin {U} (hu : ∀ ⦃X Y⦄, b.Step X Y → X ∈ U → Y ∈ U)
    {y y'} (m : FieldMatch φ U y y') (hx : X ∈ U) (p t) :
    a.hit p (mirror φ l) y' (φ.iso.pos X) t =
      φ.mat (a.hit p l y X t) := by
  cases p with
  | home s =>
    simp only [hit, coeff_home, shift_home, m hx, h.halt_spin g e]
  | tail o p =>
    by_cases w : OnRail l
    swap
    · rw [hit, hit, a.coeff_tail w, a.coeff_tail (mt (mirror_onRail φ l).mp w), map_zero]
    rw [h.hit_spot (h.here_spin g e).toSpot ((mirror_onRail _ _).mpr w), h.hit_spot e.toSpot w]
    simp only [packet, mirror_fst, mirror_point, fetch_slide, weight_slide, h.carrier_slide, mirror_carrier]
    by_cases wt : a.weight c l.1.point (take o) p q t = 0
    · simp [wt, relay]
    obtain ⟨e', r⟩ := h.sent e w wt
    rw [g.screen e'.clue.patch, m (hu r.step hx)]
    exact h.relay_spin g e w _ _ _ e'.clue.patch _

end

section
variable (az : ∃ t z, φ.iso = .az t z)
include az

theorem face_spin {k} (i : CartInt k) (z : X ∈ face j (eh k)) :
    φ.iso.pos X ∈ face j (eh (φ.freq false k)) := by
  obtain ⟨c, _, e⟩ := h.on_face (stub_int i) z
  obtain ⟨_, _, g⟩ := h.waltz c φ az
  have v := h.here_spin g e
  rw [← stub_freq] at v
  exact v.face

theorem from_right {k} (i : CartInt k)
    (z : φ.iso.pos X ∈ face j (eh (φ.freq false k))) : X ∈ face j (eh k) := by
  obtain ⟨t, v, eq⟩ := az
  have y := h.face_spin (φ:=φ.symm) ⟨_, _, by rw [Map.iso_symm, eq, Iso.symm_az]⟩
    (φ.cartInt_freq_of false i) z
  rw [Map.iso_symm, Iso.pos_symm_pos] at y
  change X ∈ face j (eh (φ.freq false (φ.freq false k))) at y
  rwa [φ.freq_freq] at y

theorem kernel_match {U} (hu : ∀ ⦃X Y⦄, b.Step X Y → X ∈ U → Y ∈ U)
    {d} (s : a.Setlist d) :
    KernelMatch φ U false a.dock.plan a.dock.plan d d := by
  intro k i y y' _ _ m X hx z
  obtain ⟨c, _, e⟩ := h.on_face (stub_int i) (z.elim (fun t => t.2) (fun t => h.from_right az i t.2))
  obtain ⟨_, _, g⟩ := h.waltz c φ az
  induction s with
  | add _ _ h₁ h₂ => simp only [Pi.add_apply, h₁, h₂, map_add]
  | one p =>
    rw [part, part, stub_freq, Backdrop.read, Backdrop.read]
    change _ = φ.mat.toLinearMap _
    rw [map_integralZ]
    exact congrArg _ (funext fun _ => h.hit_spin g e hu m hx _ _)

end

/-! ## The proscenium -/

theorem proscenium [Axis.Theory] [GenericTheory] [IntegrationTheory]
    (v : Weave a.lens a.vignette) : Proscenium a.dock where
  safe := h.safe v
  lambda := rfl
  eh_only _ i := i.2.1
  solid := h.solid v
  weight := h.weight
  fits := by rintro _ _ g ⟨_, _, z, rfl⟩; exact h.fits z
  wall := a.buzz_wall
  clear := h.clear
  lit := by rintro _ _ ⟨_, _, _, rfl⟩ _ pq; exact h.lit pq
  wide := by rintro _ _ _ ⟨_, _, z, rfl⟩; exact h.window_wide z
  buzz_local _ _ _ _ _ := a.buzz_local _ _ _ _
  stationary _ X i := by
    obtain ⟨_, g⟩ := h.stationary (a.set_kernel .C) i X
    obtain ⟨_, t⟩ := h.stationary (a.set_kernel .T) i X
    exact ⟨_, _, fun _ _ hy => ⟨g hy, t hy⟩⟩
  neg := v.neg
  twin := by
    rintro k _ _ ⟨c, job, z, rfl⟩
    refine ⟨_, ⟨c, job, neg z, rfl⟩, rfl, twin_set rfl,
      fun _ pq => h.twin z rfl (base pq).1.1⟩
  hm hu az := ⟨h.kernel_match az hu (a.set_kernel .C),
    h.kernel_match az hu (a.set_kernel .T),
    fun _ => h.kernel_match az hu (a.set_buzz _)⟩

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Backdrop
