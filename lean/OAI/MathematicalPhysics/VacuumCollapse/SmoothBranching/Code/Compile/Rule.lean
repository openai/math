module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile.Machine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Leading
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Pilot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Leading rules through the machine

Cf. Vg–Vk. This module explains how the spectral-update circuit
evaluates at leading order.

* `Mild` and `Sharp`: hypotheses on the wire instructions.
* `Test`: test array x wired in the rest of circuit but not necessarily
  satisfying its feedback equation.
* A row-wise proof calculus interface to `Code.Leading`.
* `Voiced c x f p z`: state of printer p at frame f is aligned through
  cost c with scalar spectra z.
* Self evaluation theorem: arbitrary-input and aligned-input variants.
  Verify also a counting variant, for high cost in the silent end of a
  yearly run.
* Handover variants, under hypothesis `Guarded` on the received guard.
* Decode chain: calibration; seed preparation; outputs given stamp estimate.
  Later we will use this to automatically secure `Guarded`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow Ultra.LocalTactic Ultra.LocalTools Ultra.UPar

open CPU

open Ultra Param Cal CPU.Spec Leading
open Decoder (Slots)
open scoped ComplexConjugate Classical

attribute [local instance] hardware writer pacing hardwareOK writerOK pacingOK wireOK

variable [Press] [Device]

section
variable [Scale] [Cabinet]

/-- Unit table accuracy (also used on readers). -/
structure Mild (n : Hy Fld) : Prop where
  unit {w : Hy Wire} {j i : Hy ℤ} {y : Hy ℕ}
    (h : Recv w j i y) (hw : Ev w.dst.gate.Emits) :
    TableOK (trainK w.dst) 0 (Spec.patch w i y n)

variable [Shapes] [Pilot]

/-- Sharpness through .8ι. -/
structure Sharp (n : Hy Fld) : Prop extends Mild n where
  approx {w : Hy Wire} {j i : Hy ℤ} {y : Hy ℕ}
    (h : Recv w j i y) (hw : Ev w.dst.gate.Emits) :
    TableOK (trainK w.dst) (0.8*ι) (Spec.patch w i y n - lead i j w)

/-- Test array: unit, wired even if circuit feedback is not solved. -/
structure Test (n : Hy Fld) (x : Hy Arr) : Prop where
  sharp : Sharp n
  wired : Ev (Wired n x)
  pin {f : Hy Tick} {l : Hy Label} (h : Slot f l) (s : Hy (Fin 4)) :
    SignalOK 0 (f.pins l x s)

end

/-! ## Rewriting the instruction tables -/

section
variable [UIdx]

abbrev Op.C (o : Op) := o.coeff grid board
abbrev Op.D (y : ℕ) (o : Op) := o.dil grid y
abbrev Op.ξ (y : ℕ) (o : Op) := o.shift grid y

def Op.send (y : ℕ) (o : Op) : Spec1 → Spec1 :=
  Leading.send y o.C (o.D y) (o.ξ y)

namespace Tick
variable (f : Tick) (l : Label) (r : Fin 4) (a : Atom)

def tableAt [Cabinet] (n : Fld) : Table :=
  Spec.patch (f.edge l r a) ((f.prev l).time a.1) (f.prev l).y n

def leadAt [Shapes] [Pilot] : Table :=
  Leading.table ((f.prev l).join a.1) (l.aperture r) (f.tags l r) a.2.C

def frameAt : Frame :=
  Leading.frame (f.prev l).y a.1.aperture f.y (l.aperture r) (a.2.D f.y) (a.2.ξ f.y)

section
omit [Device]

lemma coeff_edge : coeff (f.edge l r a) = a.2.C := by
  change (op (wire _ _)).C = _
  rw [op_wire]

lemma dil_edge : dil f.y (f.edge l r a) = a.2.D f.y := by
  change (op (wire _ _)).D _ = _
  rw [op_wire]

lemma shift_edge : shift f.y (f.edge l r a) = a.2.ξ f.y := by
  change (op (wire _ _)).ξ _ = _
  rw [op_wire]

variable (hk : l.kind ≠ .write)
include hk

lemma count : layout.count (f.port l r) = nLogic :=
  ite_eq_left hk

lemma order : trainK (f.edge l r a).dst = logicOrder (l.aperture r) := by
  change trainK (f.port l r) = _
  rw [trainK, f.count l r hk, f.aperture]
  rfl

lemma train_edge [Shapes] : train (f.edge l r a).dst = logicMask (l.aperture r) := by
  change train (f.port l r) = _
  rw [train, f.count l r hk, f.aperture]
  rfl

end
end Tick

namespace Regular
variable {f : Tick} {l : Label} (h : Regular f l) {r : Fin 4} {a : Atom} (ha : a ∈ f.row l r)
include h ha

lemma lead_edge [Shapes] [Pilot] (hk : l.kind ≠ .write) :
    lead ((f.prev l).time a.1) (f.time l) (f.edge l r a) = f.leadAt l r a := by
  unfold lead
  rw [f.coeff_edge, f.train_edge l r a hk, h.src ha]
  rfl

lemma frame_edge : pulseFrame (f.edge l r a) (f.prev l).y = f.frameAt l r a := by
  rw [pulseFrame, h.nextY ha, h.src ha, f.dil_edge, f.shift_edge,
    show layout.aperture (f.edge l r a).dst = _ from f.aperture ..]
  simp_rw [show ∀ s, layout.aperture ⟨(f.prev l).gate a.1, s⟩ = a.1.aperture s
    from (f.prev l).aperture _]
  rfl

lemma fire_edge [Cabinet] (n) :
    f.fire l r a n = play (f.frameAt l r a) (f.tableAt l r a n) := by
  rw [Tick.fire, shot, h.frame_edge ha]; rfl

end Regular

end

/-! ## Estimates on a row -/

section
variable [Scale]
variable {f : Hy Tick} {l : Hy Label} {r : Hy (Fin 4)} {a : Hy Atom}

structure Logic (f : Hy Tick) (l : Hy Label) : Prop extends Slot f l where
  hk : Ev (l.kind ≠ .write)

structure Driver (f : Hy Tick) (l : Hy Label) : Prop extends Logic f l where
  enabled : Ev (f.Enabled l)

lemma Slot.logic (h : Slot f l) (hk : Ev (l.kind ≠ .write)) : Logic f l := ⟨h, hk⟩

lemma Slot.driver (h : Slot f l) (he : Ev (f.Enabled l)) : Driver f l :=
  ⟨⟨h, he.mono Tick.Enabled.logic⟩, he⟩

lemma Step.driver (h : Step f) (hl : Ev (board.has l))
    (hk : Ev (l.kind = .ordinary)) (ne : Ev (¬ l.ending)) : Driver f l := by
  have he : Ev (f.Enabled l) := by
    filter_upwards [hl, hk, ne, h.run] with _ hl hk ne hr
    exact ⟨hl, hr, by simp [hk], fun e => (ne e).elim, by simp [hk]⟩
  exact (h.slot hl (he.mono Tick.Enabled.logic)).driver he

lemma Cell.logic {p : Hy Printer} {t : Hy Track} (h : Cell f p t) : Logic f (.s p t) :=
  ⟨h, .of_forall nofun⟩

lemma Cell.driver {p : Hy Printer} {t : Hy Track} (h : Cell f p t) (hf : Step f) :
    Driver f (.s p t) :=
  hf.driver h.has (.of_forall rfl) (.of_forall nofun)

variable [PressOK]

lemma Slot.row (h : Slot f l) (r : Hy (Fin 4)) : Std YY (f.row l r) := by
  have sl : Std YY l := (std_board.map Board.labels).of_mem_fs
    (h.has.mono fun h => board.mem_labels.mpr h)
  have sr : Std YY r := (Std.const Finset.univ).of_mem_fs (.of_forall (Finset.mem_univ _))
  by_cases e : Ev (f.Landing l)
  · exact (std_board.map₂ sl Board.land).congr (e.mono fun h => (ite_eq_left h).symm)
  exact ((std_board.map₂ sl Board.home).app sr).congr
    ((ev_not.mpr e).mono fun h => (ite_eq_right h).symm)

variable [DeviceOK]

section
variable [Pilot] [PilotOK]

lemma Slot.tagOK (h : Slot f l) (r : Hy (Fin 4)) : TagOK (f.tags l r) :=
  fun c _ => (PilotOK.tag_bound h.alive (h.port r) c).mono level_le_sub

lemma Driver.dual (h : Driver f l) : Dual (f.join l) (f.tags l) :=
  ⟨fun i _ => (PilotOK.join_bound (h.emits h.enabled) i).mono level_le_sub,
    h.tagOK, PilotOK.contract (h.emits h.enabled)⟩

end

namespace Logic
variable (h : Logic f l) (ha : Ev (a ∈ f.row l r))
include h ha

lemma driver : Driver (f.prev l) a.1 :=
  (h.source ha).driver (filter_all _ => (¡h.regular).prev_enabled ¡ha)

lemma coeff : ‖a.2.C‖ ≲[sub] 1 := by
  have hc : Std YY a.2.C := (BuiltOK.std_coeff.app (std_wire (h.receives ha).mem)).congr
    (.of_forall (f.coeff_edge ..))
  exact (hc.map norm).level_bound.mono level_le_sub

lemma dil : a.2.D f.y ≲[sub] hh ^ e := by
  have hd : Ev (|a.2.D f.y| ≤ cal.h f.y ^ (0.8:ℝ)) := by
    filter_upwards [WireOK.dil_le h.year.late, (h.receives ha).mem] with _ hs hw
    rw [← f.dil_edge l r]
    exact hs _ hw
  ugrow [hd, h.year.same_rpow (.const 0.8), level_le_sub,
    h.year.ok.rpow_le (by upar : Ev (e ≤ 0.8))]

lemma shift : a.2.ξ f.y ≲[sub] hh ^ σR := by
  have hd : Ev (|a.2.ξ f.y| ≤ cal.h f.y ^ σR) := by
    filter_upwards [WireOK.shift_le h.year.late, (h.receives ha).mem] with _ hs hw
    rw [← f.shift_edge l r]
    exact hs _ hw
  ugrow [hd, h.year.same_rpow (a := σR) (by upar), level_le_sub]

variable [Cabinet] {n : Hy Fld}

lemma table_unit (hn : Mild n) :
    TableOK (logicOrder (l.aperture r)) 0 (f.tableAt l r a n) := by
  uswap hn.unit (h.receives ha) h.hk
  exact h.hk.mono fun hk => by rw [f.order _ _ _ hk]; rfl

lemma fire_cost [SpecTheory] (hn : Mild n) {c : Hy ℝ} (hc : Std YY c) {x : Hy Slots}
    (hx : ∀ s : Hy (Fin 4), SignalOK c (x s)) :
    SignalOK (4*c) (f.fire l r a n x) := by
  have : Fact Scale.Ok := ⟨h.year.ok⟩
  have hf : FrameOK (f.frameAt l r a) := frame_ok h.prev.year h.year _ _ (h.dil ha) _
  uswap hf.play hc (.const _) (std_logicOrder _) (logicOrder_large _) (h.table_unit ha hn) hx
  filter_upwards [h.regular, ha] with _ hh hm
  rw [add_zero, hh.fire_edge hm]

variable [Pilot] [Shapes]

lemma table_approx (hn : Sharp n) :
    TableOK (logicOrder (l.aperture r)) (0.8*ι) (f.tableAt l r a n - f.leadAt l r a) := by
  uswap hn.approx (h.receives ha) h.hk
  filter_upwards [h.regular, h.hk, ha] with _ hh hk hm
  rw [f.order _ _ _ hk, hh.lead_edge hm hk]
  rfl

lemma rule [ShapesOK] [KernelsAPI] [PilotOK] [SpecTheory] (hn : Sharp n) :
    Rule (f.prev l).y a.1.aperture ((f.prev l).join a.1)
      f.y (l.aperture r) (f.tags l r) a.2.C (a.2.D f.y) (a.2.ξ f.y) (f.fire l r a n) := by
  uswap rule_play h.prev.year h.year a.1.aperture (h.driver ha).dual.join (h.tagOK r)
    (h.coeff ha) (h.dil ha) (h.shift ha) (h.table_approx ha hn)
  exact filter_all _ => ((¡h.regular).fire_edge ¡ha n).symm

end Logic
end

/-! ## Propagation

`Echo`: drop at a slot to scalar response z.
`Tone`: cast one pin as z.
`Cost`: all pins meet requested cost.
-/

abbrev Response := Label → Spec1

def Tick.packet [UIdx] (f : Tick) (z : Response) (a : Atom) : Spec1 :=
  a.2.send f.y (z a.1)

def Tick.answer [Shapes] [UIdx] (f : Tick) (l : Label) (z : Response) (s : Fin 4) : Spec1 :=
  Leading.finish f.y (l.aperture s) (∑ a ∈ f.row l s, f.packet z a)

/-- `P` holds on source labels in row s (up to Ev equality). -/
def Sources (s : Hy (Finset Atom)) (P : Hy Label → Prop) : Prop :=
  ∀ a : Hy Atom, Ev (a ∈ s) → ∃ l : Hy Label, Ev (a.1 = l) ∧ P l

section
variable [Scale]

def Cost (c : Hy ℝ) (x : Hy Arr) (f : Hy Tick) (l : Hy Label) :=
  ∀ s : Hy (Fin 4), SignalOK c (f.pins l x s)

section
variable [Pilot]

abbrev Echo (c : Hy ℝ) (x : Hy Arr) (f : Hy Tick) (l : Hy Label) (z : Hy Spec1) :=
  Drop c f.y l.aperture (f.join l) (f.pins l x) z

abbrev Tone (c : Hy ℝ) (x : Hy Arr) (f : Hy Tick) (l : Hy Label) (s : Hy (Fin 4)) (z : Hy Spec1) :=
  Cast c (l.aperture s) (f.tags l s) (f.pins l x s) z

end

omit [Scale] in
@[local_rule]
lemma Cost.loc : local_pred% YY (fun h => @Cost _ _ ⟨h⟩) := by show_local

variable {f : Hy Tick} {l : Hy Label} {c : Hy ℝ} {x : Hy Arr}
variable [Cabinet] [Shapes] [Pilot] {n : Hy Fld}

lemma Test.pins (hx : Test n x) (ns : Ev (¬ l.state)) (f : Hy Tick) (s : Hy (Fin 4)) :
    Ev (f.pins l (update n x) s = f.pins l x s) :=
  filter_all _ => congrFun ((¡hx.wired).pins ¡ns f).symm _

variable [PressOK] [DeviceOK] [SpecTheory]

lemma Logic.cost_update (h : Logic f l) (hx : Test n x) (hc : Std YY c)
    {g : Hy Tick} (ep : Ev (f.prev l = g))
    (hs : ∀ s : Hy (Fin 4), Sources (f.row l s) (Cost c x g)) :
    Cost (4*c) (update n x) f l := by
  have : Fact Scale.Ok := ⟨h.year.ok⟩
  intro s
  have hc' (a : Hy Atom) (ha : Ev (a ∈ f.row l s)) : Cost c x (f.prev l) a.1 := by
    obtain ⟨_, e, w⟩ := hs s a ha
    uswap w
    exact filter_all _ => by rw [¡e, ¡ep]
  uswap SignalOK.sum (f := fun a => f.fire l s a n ((f.prev l).pins a.1 x))
    (((h.row s).map (fun s => (s.card:ℝ))).level_bound.mono level_le_sub)
    (fun a ha => h.fire_cost ha hx.sharp.toMild hc (hc' a ha))
  exact h.regular.mono fun u => (u.pins_update ..).symm

lemma Logic.cost (h : Logic f l) (ns : Ev (¬ l.state)) (hx : Test n x)
    (hc : Std YY c) (hc' : Ev (0 ≤ c))
    (hs : ∀ s : Hy (Fin 4), Sources (f.row l s) (Cost c x (f.prev l))) :
    Cost c x f l := by
  have : Fact Scale.Ok := ⟨h.year.ok⟩
  have e : Ev (c ≤ 4*c) := hc'.mono fun h => by linarith only [h]
  intro s
  uswap (h.cost_update hx hc (.of_forall rfl) hs s).mono e
  exact hx.pins ns f s

variable [PilotOK] [ShapesOK] [KernelsAPI]

lemma Logic.tone_update (h : Logic f l) (hx : Test n x) (hc : Ev (c ≤ 0.8*ι))
    {g : Hy Tick} (ep : Ev (f.prev l = g))
    (s : Hy (Fin 4)) (z : Hy Response)
    (hs : Sources (f.row l s) (fun k => Echo c x g k (z k))) :
    Tone c (update n x) f l s (f.answer l z s) := by
  have hu : ∀ a : Hy Atom, Ev (a ∈ f.row l s) →
      Take c f.y (l.aperture s) (f.tags l s) (f.fire l s a n ((f.prev l).pins a.1 x))
        (f.packet z a) := by
    intro a ha
    apply (h.rule ha hx.sharp).pass hc
    obtain ⟨k, e, hk⟩ := hs a ha
    unfold Echo at hk
    uswap hk
    exact filter_all _ => by rw [¡e, ¡ep]
  unfold Tone Tick.answer
  uswap (Take.sum (u := fun a => f.fire l s a n ((f.prev l).pins a.1 x))
    (f := f.packet z) h.year (h.row s) hu).cast
  exact h.regular.mono fun u => (u.pins_update ..).symm

lemma Logic.tone (h : Logic f l) (ns : Ev (¬ l.state)) (hx : Test n x) (hc : Ev (c ≤ 0.8*ι))
    (s : Hy (Fin 4)) (z : Hy Response)
    (hs : Sources (f.row l s) (fun k => Echo c x (f.prev l) k (z k))) :
    Tone c x f l s (f.answer l z s) := by
  have e := h.tone_update hx hc (.of_forall rfl) s z hs
  unfold Tone at e ⊢
  uswap e
  exact hx.pins ns f s

end

section
variable [Scale] [Pilot]
variable {c : Hy ℝ} {x : Hy Arr} {f : Hy Tick} {l : Hy Label} {s : Hy (Fin 4)}

lemma Tone.congr {z z' : Hy Spec1} (h : Tone c x f l s z)
    (e : Ev (z = z')) : Tone c x f l s z' := by
  uswap h; exact e

variable [DeviceOK] [PressOK] [KernelsAPI] [PilotOK]

lemma Driver.echo (h : Driver f l) (hc : Ev (c ≤ 0.8*ι)) (v : Hy (Fin 4 → Spec1))
    (hv : ∀ s : Hy (Fin 4), Tone c x f l s (v s))
    {z : Hy Spec1} (eq : Ev (ringOut f.y l.aperture v = z)) :
    Echo c x f l z := by
  unfold Echo
  uswap drop_cast h.year hc h.dual hv
  exact eq

end

/-! ## The self circuit -/

section
omit [Device] [Press]

namespace Sources
variable {P : Hy Label → Prop} {s : Hy (Finset Atom)}

lemma fixed (l : Hy Label) (hp : P l) (h : Ev (∀ a ∈ s, a.1 = l)) : Sources s P :=
  fun _ ha => ⟨l, filter_all _ => (¡h) _ ¡ha, hp⟩

lemma singleton {a : Hy Atom} (hp : P a.1) : Sources {a} P :=
  fixed _ hp (.of_forall fun _ h => congrArg _ (Finset.mem_singleton.mp h))

lemma image {X : Type} [Nonempty X] {t : Hy (Finset X)} {k : Hy (X → Atom)}
    (h : ∀ x : Hy X, Ev (x ∈ t) → P (k x).1) :
    Sources (t.image k) P := by
  intro a ha
  obtain ⟨x, e⟩ := ev_exists.mp (ha.mono Finset.mem_image.mp)
  exact ⟨_, e.mono fun e => congrArg Prod.fst e.2.symm, h x (ev_and.mp e).1⟩

end Sources

def Label.middle : Label → Bool
  | .a .. | .b .. => true
  | _ => false

lemma Label.middle_ns {l : Label} (h : l.middle) : ¬ l.state := by
  intro e
  cases l <;> cases e
  cases h

end

lemma Tick.Run.row_succ [UIdx] {f : Tick} (h : f.Run) (p t s) :
    f.succ.row (.s p t) s = board.probed p t :=
  ite_eq_right (fun e => h.onTick.awake.succ.2 e.2)

omit [Press] in
lemma Step.prev_succ [Scale] {f : Hy Tick} (h : Step f) (p : Hy Printer) (t : Hy Track) :
    Ev (f.succ.prev (.s p t) = f) :=
  h.run.mono fun hr => f.prev_succ hr.onTick.awake rfl

/-- Induction principle for self propagation. The property may refer
to a frame; every source is at f. -/
lemma self_sources [Scale] {f : Hy Tick} (hf : Step f)
    {p : Hy Printer} (hp : Ev (board.pr p))
    (P : Hy Tick → Hy Label → Prop)
    (start : ∀ t : Hy Track, Ev (t ∈ Press.aut.tracks) → P f (.s p t))
    (next : ∀ l : Hy Label, Ev l.middle → Driver f l →
      (∀ s : Hy (Fin 4), Sources (f.row l s) (P (f.prev l))) → P f l)
    {t : Hy Track} (ht : Ev (t ∈ Press.aut.tracks)) (s : Hy (Fin 4)) :
    Sources (f.succ.row (.s p t) s) (P f) := by
  have db (r k : Hy Bool) : Driver f (.b p r t k) :=
    hf.driver (hp.and ht) (.of_forall rfl) (.of_forall nofun)
  have sel (r : Hy Bool) (v : Hy Aut.Triangle) (hv : Ev (v ∈ Press.aut.triangles)) :
      P f (.a p r v) := by
    refine next _ (.of_forall rfl)
      (hf.driver (hp.and hv) (.of_forall rfl) (.of_forall nofun)) fun s => ?_
    refine Sources.image fun z hz => ?_
    exact start z.2 (hz.mono fun h => (Finset.mem_product.mp h).2)
  have comb (r : Hy Bool) : P f (.b p r t false) :=
    next _ (.of_forall rfl) (db ..) fun _ => Sources.image (sel r)
  have pow (r : Hy Bool) : P f (.b p r t true) :=
    next _ (.of_forall rfl) (db ..) fun _ => Sources.singleton (comb r)
  intro a ha
  replace ha : Ev (a ∈ board.probed p t) := filter_all _ => ((¡hf.run).row_succ ..) ▸ ¡ha
  obtain ⟨z, e⟩ := ev_exists.mp (ha.mono Finset.mem_image.mp)
  have hz : Ev (a.1 = .b p z.1 t z.2.1) := e.mono fun h => congrArg Prod.fst h.2.symm
  by_cases k : Ev z.2.1
  · exact ⟨_, filter_all _ => by rw [¡hz, ¡k], pow z.1⟩
  · have k' : Ev (z.2.1 = false) := by simpa using ev_not.mpr k
    exact ⟨_, filter_all _ => by rw [¡hz, ¡k'], comb z.1⟩

section
variable [Scale]

def Quiet (c : Hy ℝ) (x : Hy Arr) (f : Hy Tick) (p : Hy Printer) :=
  ∀ t : Hy Track, Ev (t ∈ Press.aut.tracks) → Cost c x f (.s p t)

def Voiced [Pilot] (c : Hy ℝ) (x : Hy Arr) (f : Hy Tick) (p : Hy Printer) (z : Hy States) :=
  ∀ t : Hy Track, Ev (t ∈ Press.aut.tracks) → ∀ s : Hy (Fin 4), Tone c x f (.s p t) s (z t)

omit [Scale] in
@[local_rule]
lemma Quiet.loc : local_pred% YY (fun h => @Quiet _ _ ⟨h⟩) := by show_local

omit [Scale] in
@[local_rule]
lemma Voiced.loc [Pilot] : local_pred% YY (fun h => @Voiced _ _ ⟨h⟩ _) := by show_local

variable [PressOK] [DeviceOK] [Cabinet] [Pilot] [Shapes] [SpecTheory]

/-- Propagate cost after halt. -/
theorem quiet_update {n : Hy Fld} {x : Hy Arr} (hx : Test n x)
    {f : Hy Tick} (hf : Step f) {p : Hy Printer} (hp : Ev (board.pr p))
    {c : Hy ℝ} (hc : Std YY c) (hc' : Ev (0 ≤ c))
    (h : Quiet c x f p) : Quiet (4*c) (update n x) f.succ p := by
  intro t ht
  refine (hf.succ.cell hp ht).logic.cost_update hx hc (hf.prev_succ p t)
    (self_sources hf hp (Cost c x) h ?_ ht)
  intro l hl hd
  exact hd.toLogic.cost (hl.mono Label.middle_ns) hx hc hc'

end

/-! ## Instruction algebra -/

section
variable [UIdx]

namespace Op
variable (y : ℕ)

lemma send_eq (o : Op) (z : Spec1) (q : ℝ) :
    let p := q / (1 + o.D y)
    o.send y z q = o.C * Complex.exp (↑(p * o.rate grid y) * Complex.I) * z p := by
  simp only [Op.send, Leading.send, ξ, shift, wave_grid, mul_div_assoc,
    mul_div_cancel_left₀ _ (cal.h_pos y).ne', Micro.cis, mul_comm Complex.I]

lemma send_read (r i w) (z : Spec1) (q : ℝ) :
    (read r i w).send y z q = w * z (Reference.factor y r i * q) := by
  simp [send_eq, C, D, coeff, dil, rate]
  rw [mul_comm q]; exact .inl rfl

lemma send_keep (b) (z : Spec1) (q : ℝ) :
    (keep b).send y z q = (if b then 1 else 0) * z q := by
  simp [send_eq, C, D, coeff, dil, rate]

lemma send_id (z : Spec1) : Op.id.send y z = z := by
  funext q
  simp [send_eq, C, D, coeff, dil, rate]

lemma send_probe_sum (r k) (z : Spec1) (q : ℝ) :
    ∑ m ∈ probeModes probeOrder r, (probe r k m).send y z q =
      Reference.weight y r q * (amp k * z q) := by
  simp only [send_eq, D, dil, add_zero, div_one, rate, grid.phase_probeRate, C, coeff]
  rw [← Finset.sum_mul]
  simp_rw [mul_assoc (amp k), show board.probeOrder = probeOrder from rfl]
  rw [← Finset.mul_sum, sum_probeModes, mul_comm (amp k), mul_assoc]
  rfl

lemma send_seed_sum (hy : 0 < y) (z : Spec1) :
    ∑ m ∈ stampModes (board.stampM 0), (seed m).send y z =
      fun q => stampAt y stampOrder q * z q := by
  funext q
  simp only [Finset.sum_apply, send_eq, D, dil, add_zero, div_one, rate,
    grid.phase_stampRate hy, C, coeff]
  have e : board.stampM 0 = stampOrder := by change stampM 0 = _; simp [stampM]
  rw [← Finset.sum_mul, sum_stampModes, e]
  rfl

end Op

/-! ## Self evaluation

`z` supplies arbitrary scalar responses of the state gates (post-quartic).
`reply` extends this through both probes, `out` is the resulting next state.
-/

namespace Self
variable (y : ℕ) (z : States)

def probe (r : Bool) (q : ℝ) : Aut.Vec :=
  fun i t => z t (Reference.factor y r i * q)

def b (r : Bool) (t : Track) (k : Bool) : Spec1 :=
  let w q := abs4 (Press.aut.combine t (probe y z r q))
  if k then fun q => abs4 (w q) else w

def reply : Response
  | .s _ t => z t
  | .a _ r v => fun q => Press.aut.select v (probe y z r q)
  | .b _ r t k => b y z r t k
  | _ => 0

def combine (t : Track) : Spec1 :=
  fun q => ∑ r, Reference.weight y r q * Press.aut.phi t (probe y z r q)

variable [Shapes]

def out : States :=
  fun t => spread (logicK y .R) (combine y z t)

variable (f : Tick)

lemma answer_a (p r v) :
    f.answer (.a p r v) (reply f.y z) =
      fun s q => Press.aut.form (Aut.weight v s) (probe f.y z r q) := by
  funext s
  change ∑ a ∈ board.home (.a p r v) s, f.packet (reply f.y z) a = _
  rw [Board.home, Finset.sum_image, Finset.sum_product]
  · funext q
    simp only [Finset.sum_apply, Tick.packet, Op.send_read]
    rfl
  · rintro ⟨i,t⟩ _ ⟨j,s⟩ _ h; cases h; rfl

lemma answer_b (p r t) :
    f.answer (.b p r t false) (reply f.y z) =
      fun _ q => Press.aut.combine t (probe f.y z r q) := by
  funext s
  change ∑ a ∈ board.home (.b p r t false) s, f.packet (reply f.y z) a = _
  rw [Board.home, Finset.sum_image]
  · funext q
    simp only [Finset.sum_apply, Tick.packet, Op.send_keep]
    rfl
  · intro u _ v _ h; cases h; rfl

lemma answer_pow (p r t) :
    f.answer (.b p r t true) (reply f.y z) = fun _ => b f.y z r t false := by
  funext s
  change ∑ a ∈ board.home (.b p r t true) s, f.packet (reply f.y z) a = _
  rw [Board.home, Finset.sum_singleton, Tick.packet, Op.send_id]
  rfl

lemma reply_eq {l : Label} (hl : l.middle) :
    ringOut f.y l.aperture (f.answer l (reply f.y z)) = reply f.y z l := by
  cases l with
  | a => rw [answer_a]; rfl
  | b _ _ _ k =>
    cases k
    · rw [answer_b]; rfl
    rw [answer_pow]; rfl
  | _ => cases hl

omit [Shapes] [Device] in
lemma restored (r t q) :
    ∑ k, Op.amp k * b y z r t k q = Press.aut.phi t (probe y z r q) := by
  rw [Fintype.sum_bool, add_comm]
  change 4/3 * abs4 _ + -(1/3) * abs4 _ = _
  rw [neg_mul, ← sub_eq_add_neg]
  rfl

lemma answer_succ (hf : f.Run) (p t s) :
    f.succ.answer (.s p t) (reply f.y z) s = out f.y z t := by
  rw [Tick.answer, hf.row_succ]
  change spread (logicK f.y .R) (∑ a ∈ board.probed p t, f.packet (reply f.y z) a) =
    spread _ (combine _ _ _)
  apply congrArg
  rw [Board.probed, Finset.sum_image, Finset.sum_sigma]
  · simp_rw [Finset.sum_product]
    funext q
    simp only [Finset.sum_apply, Tick.packet, reply, show board.probeOrder = probeOrder from rfl,
      Op.send_probe_sum, ← Finset.mul_sum, Self.restored]
    rfl
  · rintro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h; cases h; rfl

end Self

/-- State quartic for aligned inputs. -/
def reply (y : ℕ) (z : Spec1) : Spec1 :=
  fun q => abs4 (spread (liftK y .R) z q)

def Tick.replies [Pilot] (f : Tick) (p : Printer) (x : Arr) : States :=
  fun t => dip f.y (fun _ => .R) (f.join (.s p t)) (f.pins (.s p t) x)

lemma self_aligned [Shapes] (y : ℕ) (z : States) {t} (ht : t ∈ Press.aut.tracks) :
    Self.out y (fun t => reply y (z t)) t = Reference.selfRule y (kernels y) z t := by
  rw [Reference.selfRule, ite_eq_left ht]
  rfl

end

/-! ## Self leading step -/

section
variable [Scale] [Pilot]

def Offers (c : Hy ℝ) (x : Hy Arr) (f : Hy Tick) (p : Hy Printer) (z : Hy States) :=
  ∀ t : Hy Track, Ev (t ∈ Press.aut.tracks) → Echo c x f (.s p t) (z t)

variable {x : Hy Arr} {n : Hy Fld} {c : Hy ℝ} {f : Hy Tick} {p : Hy Printer} {z : Hy States}
variable [PressOK] [DeviceOK] [PilotOK] [KernelsAPI]

lemma Voiced.offers (h : Voiced c x f p z) (hc : Ev (c ≤ 0.8*ι))
    (hf : Step f) (hp : Ev (board.pr p)) :
    Offers c x f p (fun t => reply f.y (z t)) :=
  fun t ht => ((hf.phase.cell hp ht).driver hf).echo hc (fun _ => z t) (h t ht) (.of_forall rfl)

variable [Shapes] [Cabinet]

lemma Test.offers (hx : Test n x) (hf : Step f) (hp : Ev (board.pr p)) (c : Hy ℝ) :
    Offers c x f p (f.replies p x) := by
  intro t ht
  have slot := hf.phase.cell hp ht
  exact drop_dip (aps := fun _ => .R) hf.year (.of_forall fun _ => nofun)
    (slot.driver hf).dual.join (hx.pin slot) c

variable [ShapesOK] [SpecTheory]

theorem Offers.self_step (h : Offers c x f p z) (hx : Test n x) (hc : Ev (c ≤ 0.8*ι))
    (hf : Step f) (hp : Ev (board.pr p)) :
    Voiced c (update n x) f.succ p (Self.out f.y z) := by
  intro t ht s
  refine ((hf.succ.cell hp ht).logic.tone_update hx hc (hf.prev_succ p t)
    s (Self.reply f.y z) ?_).congr (hf.run.mono fun h => Self.answer_succ _ _ h ..)
  refine self_sources hf hp (fun g l => Echo c x g l (Self.reply f.y z l)) h ?_ ht s
  intro l hl hd hs
  exact hd.echo hc (f.answer l (Self.reply f.y z))
    (fun s => hd.toLogic.tone (hl.mono Label.middle_ns) hx hc s _ (hs s))
    (hl.mono (Self.reply_eq z f))

/-- Self leading rule, aligned case. -/
theorem Voiced.self_step (h : Voiced c x f p z) (hx : Test n x) (hc : Ev (c ≤ 0.8*ι))
    (hf : Step f) (hp : Ev (board.pr p)) :
    Voiced c (update n x) f.succ p (Reference.selfRule f.y (kernels f.y) z) :=
  fun t ht s => ((h.offers hc hf hp).self_step hx hc hf hp t ht s).congr
    (ht.mono (fun ht => self_aligned _ _ ht))

/-- Through self update, get alignment even starting from arbitrary signals. -/
theorem Test.self_step (hx : Test n x) (hc : Ev (c ≤ 0.8*ι))
    (hf : Step f) (hp : Ev (board.pr p)) :
    ∃ z : Hy States, Voiced c (update n x) f.succ p z :=
  ⟨_, (hx.offers hf hp c).self_step hx hc hf hp⟩

end

/-! ## Handover

Here we assume the decoded guard signals match their targets (`Guarded`).
-/

def Tick.land (y : ℕ) : Tick := ⟨y,0⟩

lemma Tick.row_land [UIdx] (hr : cal.stop = none) (y p t s) :
    (Tick.land y).row (.s p t) s = board.land (.s p t) :=
  ite_eq_left ⟨rfl, hr, rfl⟩

section
variable [Shapes] [UIdx]

namespace Handover
variable (y : ℕ) (z : States)

def signal : Spec1 := guardTarget y (kernels y)

def inputs (tx : Spec1) (s : Fin 4) : Spec1 :=
  if s = 0 then tx else signal y

def emit (tx : Spec1) : Spec1 :=
  fun q =>
    let g := spread (liftK y .R) (signal y) q
    tx q * g * conj g * conj g

def launch : Response
  | .t _ j => emit y (z (.tx j))
  | _ => 0

def out : States :=
  fun t => (Reference.boot t).elim 0 (fun j =>
    spread (logicK (y+1) .R) (emit y (z (.tx j))))

lemma answer_tx (p j) (u : Spec1) :
    (Tick.send y).answer (.t p j) (fun _ => u) 0 = u := by
  change ∑ a ∈ {((.s p (.tx j), .id) : Atom)}, (Tick.send y).packet (fun _ => u) a = _
  rw [Finset.sum_singleton]
  exact Op.send_id ..

lemma answer_land (hr : cal.stop = none) (p t s) :
    (Tick.land (y+1)).answer (.s p t) (launch y z) s = out y z t := by
  rw [Tick.answer, Tick.row_land hr]
  change spread (logicK (y+1) .R) (∑ a ∈ board.land (.s p t),
    (Tick.land (y+1)).packet (launch y z) a) = _
  rw [Board.land, show board.boot t = Reference.boot t by cases t <;> rfl, out]
  cases Reference.boot t
  · simp [spread_zero]
  · simp [Tick.packet, Op.send_id, launch]

lemma aligned :
    out y (fun t => reply y (z t)) = Reference.sendRule y (kernels y) (kernels (y+1)) z :=
  rfl

end Handover
end

omit [Device] in
lemma land_src [UIdx] {p t} {a : Atom} (ha : a ∈ board.land (.s p t)) :
    ∃ j ∈ Press.aut.boots, a.1 = .t p j := by
  rw [Board.land] at ha
  unfold Board.boot at ha
  split at ha
  · next j =>
      split at ha
      · next h => exact ⟨j, h, congrArg _ (Finset.mem_singleton.mp ha)⟩
      simp at ha
  simp at ha

section
variable [Scale]
variable {p : Hy Printer} {y : Hy ℕ}

omit [Press] in
lemma land_phase (hy : AliveYear y) (hr : Ev (cal.stop = none)) : Phase (Tick.land y) :=
  ⟨hy, hr.mono (Tick.on_zero _)⟩

lemma transfer_driver (hy : AliveYear y) (hr : Ev (cal.stop = none)) (hp : Ev (board.pr p))
    {j : Hy ℕ} (hj : Ev (j ∈ Press.aut.boots)) :
    Driver (Tick.send y) (.t p j) := by
  apply ((send_step hy hr).slot (l := .t p j) (hp.and hj) (.of_forall nofun)).driver
  exact filter_all _ => ⟨⟨¡hp, ¡hj⟩, Tick.run_send _ ¡hr, nofun, nofun, fun _ => ⟨¡hr, rfl⟩⟩

variable [Pilot] {x : Hy Arr} {c : Hy ℝ}

lemma Tone.mono {f : Hy Tick} {l : Hy Label} {s : Hy (Fin 4)} {z : Hy Spec1}
    (h : Tone c x f l s z) (hok : Scale.Ok)
    {d : Hy ℝ} (h' : Ev (d ≤ c)) : Tone d x f l s z :=
  ⟨h.unit, h.pool, h.calm, fun k hk q => (h.near k hk q).trans (hok.rpow_le h')⟩

variable [Shapes]

/-- Decoded guards, at transfer gates. -/
def Guarded (x : Hy Arr) (y : Hy ℕ) (p : Hy Printer) :=
  ∀ j : Hy ℕ, Ev (j ∈ Press.aut.boots) → ∀ s : Hy (Fin 4), Ev (s ≠ 0) →
    Tone (0.8*ι) x (Tick.send y) (.t p j) s (Handover.signal y)

variable [Cabinet] [DeviceOK] [PressOK] [ShapesOK] [PilotOK] [KernelsAPI] [SpecTheory]
variable {n : Hy Fld} {z : Hy States}

lemma Offers.handover (h : Offers c x (Tick.send y) p z) (hx : Test n x)
    (hc : Ev (c ≤ 0.8*ι)) (hy : AliveYear y) (hr : Ev (cal.stop = none)) (hp : Ev (board.pr p))
    (hg : Guarded x y p) :
    Voiced c (update n x) (Tick.land (y+1)) p (Handover.out y z) := by
  have echo (j : Hy ℕ) (hj : Ev (j ∈ Press.aut.boots)) :
      Echo c x (Tick.send y) (.t p j) (Handover.emit y (z (.tx j))) := by
    have d := transfer_driver hy hr hp hj
    have ht : Tone c x (Tick.send y) (.t p j) 0 (z (.tx j)) := by
      refine (d.toLogic.tone (.of_forall nofun) hx hc 0 (fun _ => z (.tx j)) ?_).congr
        (.of_forall (Handover.answer_tx ..))
      exact Sources.singleton (h (.tx j) (hj.mono fun e => Press.aut.tx_mem_tracks.mpr e))
    refine d.echo hc (Handover.inputs y (z (.tx j))) ?_ (.of_forall rfl)
    intro s
    by_cases e : Ev (s = 0)
    · uswap ht
      exact e.mono fun e => by rw [e]; rfl
    exact ((hg j hj s (ev_not.mpr e)).mono hy.ok hc).congr
      ((ev_not.mpr e).mono fun e => (ite_eq_right e).symm)
  intro t ht s
  have cell := (land_phase hy.next hr).cell hp ht
  have ep : Ev ((Tick.land (y+1)).prev (.s p t) = Tick.send y) :=
    hr.mono fun hr => ite_eq_left (show (Tick.land _).Landing _ from ⟨rfl, hr, rfl⟩)
  refine (cell.logic.tone_update hx hc ep s (Handover.launch y z) ?_).congr
    (hr.mono fun hr => Handover.answer_land _ _ hr ..)
  intro a ha
  have ha' : Ev (a ∈ board.land (.s p t)) :=
    filter_all _ => (Tick.row_land ¡hr ..) ▸ ¡ha
  obtain ⟨j, e⟩ := ev_exists.mp (ha'.mono land_src)
  obtain ⟨hj, e⟩ := ev_and.mp e
  exact ⟨_, e, echo j hj⟩

theorem Voiced.handover (h : Voiced c x (Tick.send y) p z) (hx : Test n x)
    (hc : Ev (c ≤ 0.8*ι)) (hy : AliveYear y) (hr : Ev (cal.stop = none)) (hp : Ev (board.pr p))
    (hg : Guarded x y p) :
    Voiced c (update n x) (Tick.land (y+1)) p
      (Reference.sendRule y (kernels y) (kernels (y+1)) z) :=
  (h.offers hc (send_step hy hr) hp).handover hx hc hy hr hp hg

theorem Test.handover (hx : Test n x) (hc : Ev (c ≤ 0.8*ι))
    (hy : AliveYear y) (hr : Ev (cal.stop = none)) (hp : Ev (board.pr p))
    (hg : Guarded x y p) :
    ∃ z : Hy States, Voiced c (update n x) (Tick.land (y+1)) p z :=
  ⟨_, (hx.offers (send_step hy hr) hp c).handover hx hc hy hr hp hg⟩

end

/-! ## Decoder

Table rewriting specializes to calibration of scripts in the physical
update. We also give the preparation rule (through the seed).
-/

namespace Block
variable [UIdx] {b : Block} (hb : board.block b)
include hb

omit [Device] in
lemma order_link (f : Tick) (o) :
    trainK (b.link f o).dst = logicOrder (Decoder.portAp o.dst) :=
  (f.order _ _ _ (b.logic _)).trans (congrArg _ (ap hb _))

lemma lead_link [Cabinet] [Shapes] [Pilot] (f : Tick) (n : Fld) (o) :
    lead (f.time (b.node o.src)) (f.time (b.label o.dst)) (b.link f o) =
      (b.script f n).lead b.gain o := by
  have train : train (b.link f o).dst = logicMask (Decoder.portAp o.dst) :=
    (f.train_edge _ _ _ (b.logic _)).trans (congrArg _ (ap hb _))
  unfold lead
  rw [b.src_link, b.coeff_link, train]
  rfl

end Block

namespace Showing

variable [Scale] {f : Hy Tick} {b : Hy Block} (h : Showing f b)
variable [Cabinet] [Pilot] [PressOK] [DeviceOK] [PilotOK] {n : Hy Fld}
include h

lemma ok (hn : Mild n) : Decoder.OK (b.script f n) where
  tag _ hp := (h.slot hp).tagOK _
  table o ho := by
    uswap hn.unit (h.receives ho) (.of_forall (b.logic _))
    filter_upwards [h.valid, ho] with _ hb ho
    rw [b.table_script _ _ ho, Block.order_link hb]

lemma calibrated [Shapes] (hn : Sharp n) :
    Decoder.Calibrated (b.script f n) b.gain where
  join _ hx := ((h.node hx).driver (h.enabled hx)).dual.join
  normed _ hx := ((h.node hx).driver (h.enabled hx)).dual.normed
  approx o ho := by
    uswap hn.approx (h.receives ho) (.of_forall (b.logic _))
    filter_upwards [h.valid, ho] with _ hb ho
    rw [b.table_script _ _ ho, Block.order_link hb, Block.lead_link hb f n]

lemma decode [Shapes] [ShapesOK] [DecoderData] [DecoderAPI] (hn : Mild n) :
    DecodeOK f.y (b.script f n) :=
  decode_ok h.step.year (h.ok hn)

omit [PilotOK] in
lemma run [Shapes] {x : Hy Arr} (hx : Test n x) :
    Ev (f.pins b.exit x b.slot = (b.script f n).run f.y (f.pins (.d b 0) x)) :=
  filter_all _ => (¡hx.wired).run ¡h.step.full ¡h.valid

end Showing

lemma seed_answer [Shapes] [UIdx] (f : Tick) (hy : 0 < f.y) (b : Block) (z : Spec1) (s) :
    f.answer (.d b 0) (fun _ => reply f.y z) s = seed f.y (kernels f.y) z := by
  change spread (logicK f.y .S) (∑ a ∈ board.seeds b, a.2.send f.y (reply f.y z)) = _
  rw [Board.seeds, Finset.sum_image, Op.send_seed_sum f.y hy]
  · rfl
  · intro _ _ _ _ h; cases h; rfl

section
variable [Scale] [Cabinet] [Pilot] [Shapes]

abbrev Start (n : Hy Fld) (x : Hy Arr) (f : Hy Tick) (b : Hy Block)
    (bits : Hy (ℤ → Bool)) :=
  Decoder.Start f.y (b.script f n) bits (f.pins (.d b 0) x)

variable {n : Hy Fld} {x : Hy Arr} {f : Hy Tick} {b : Hy Block}
variable [PressOK] [DeviceOK] [PilotOK] [ShapesOK]

namespace Showing
variable (h : Showing f b) (hx : Test n x)
include h hx

section
variable [KernelsAPI] [SpecTheory]

lemma seed_tone {c : Hy ℝ} (hc : Ev (c ≤ 0.8*ι)) {z : Hy States} (hz : Voiced c x f b.p z)
    (s : Hy (Fin 4)) :
    Tone c x f (.d b 0) s (Code.seed f.y (kernels f.y) (z b.track)) := by
  have l := h.seed.logic (.of_forall nofun)
  refine (l.tone (.of_forall nofun) hx hc s (fun _ => reply f.y (z b.track)) ?_).congr
    (h.step.year.pos.mono fun e => seed_answer f e ..)
  exact Sources.image fun _ _ => hz.offers hc h.step h.pr b.track (.of_forall (board.track_mem b))

/-- The seed meets decoder hypotheses on the strength of the stamp estimate. -/
theorem start [StampAPI] {bits : Hy (ℤ → Bool)} {z : Hy States}
    (hz : Voiced (0.25*ι) x f b.p z) (hr : Ev (Rapid (z b.track)))
    (hw : ∀ q : Hy ℝ,
      stampAt f.y 1 q * ‖z b.track q - tileValue f.y bits q‖ ≲[sub] hh ^ ι) :
    Start n x f b bits where
  unit := hx.pin h.seed
  near s c hc q := by
    let u : Hy ℂ := f.pins (.d b 0) x s c q
    let t : Hy ℂ := f.tags (.d b 0) s c
    let a : Hy ℂ := Code.seed f.y (kernels f.y) (z b.track) q
    let d : Hy ℂ := stamped f.y stampOrder bits q
    change ‖u - t*d‖ ≲[sub] _
    have hz' := (hz b.track (.of_forall (board.track_mem b)) s).pool
    have e : ‖a-d‖ ≲[sub] hh ^ ι :=
      seed_error h.step.year (kernels_ok h.step.year) hr hz'.bound hw q
    have near : ‖u - t*a‖ ≲[sub] hh ^ (0.25*ι) :=
      (h.seed_tone hx (by upar) hz s).near c hc q
    have ht : ‖t‖ ≲[sub] 1 := h.seed.tagOK s c hc
    vgrow [show Ev (u - t*d = u - t*a + t*(a-d)) from .of_forall (by intro; ring), ht, e,
      near, h.step.year.ok.rpow_le (by upar : Ev (0.25*ι ≤ ι))]

end

variable [DecoderData] [DecoderAPI]

theorem off (hs : Start n x f b (fun _ => false)) :
    SignalOK (30 * (A:ℝ)) (f.pins b.exit x b.slot) := by
  intro c hc
  refine { hx.pin h.exit b.slot c hc with bound := fun q => ?_ }
  exact (Budget.Bound.of_ev_eq ((h.run hx).mono (congrArg (fun x => ‖x c q‖)))).trans
    ((h.decode hx.sharp.toMild).off hs c hc q)

theorem mark [StampAPI] [KernelsAPI]
    (hg : Decoder.Calibrated (b.script f n) (grid.guardGain finalM))
    (hs : Start n x f b (grid.guardBit f.y)) :
    Tone (0.8*ι) x f b.exit b.slot (Handover.signal f.y) where
  unit := hx.pin h.exit b.slot
  pool :=
    let g := guard_ok h.step.year (kernels_ok h.step.year)
    ⟨g.rapid.mono Rapid.mb,
      fun q => (g.bound q).mono ((Budget.level_mono (by decide : 1300 ≤ YY)).trans level_le_sub)⟩
  calm e := by
    have ha : Ev (b.exit.aperture b.slot = .F) :=
      h.valid.mono fun u => Block.ap u none
    obtain ⟨_, he, he'⟩ := (e.and ha).exists
    cases he.symm.trans he'
  near c hc q := by
    refine Budget.Bound.trans (.of_ev_eq ?_) ((h.decode hx.sharp.toMild).mark hg hs c hc q)
    filter_upwards [h.run hx] with _ hr; rw [hr]; rfl

end Showing

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile
