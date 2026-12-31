module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew.Billing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAFrequency

/-!
# The pole profile lease

Base and marked profile equations in pairs. The marked operator is
symmetric for pairing over the dual numbers, by cubic symmetry and
annihilation of the constrained entries. This gives an exact Schur
readout at a pinned label: both observation scalars are determined
by **one marked pairing** with opposite shots, even without
controlling the rest of the profile.

In particular we prove a sharp Schur *estimate with marks*. We take
the base pole as denominator in **both** slots. Thanks to the
normalization variation in the shot (the same one used to read out
the action), the obstruction to doing this to high precision is the
variation of impedance at the daughter, in normalized convention.
We assume small tested response there; off resonance, Taylor then
bounds this variation with a **second-order** gain.

ADS jfabric (“Bond interaction”) and jbelt (“Reserve sampling”);
cf. F E4 and E5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Marked operations -/

-- Dual numbers `x + ε y`, with `ε² = 0`. No conjugation.

def boost {A : Type} [SMul KC A] [Add A] (v : Dot) (z : A × A) : A × A :=
  (v.1 • z.1, v.1 • z.2 + v.2 • z.1)

def scalar (c : KC) : Dot := (c, 0)

def pair (x z : Slip) : Dot :=
  (couple x.1 z.1, couple x.1 z.2 + couple x.2 z.1)

section
variable {A : Type} [AddCommGroup A] [Module KC A]

theorem boost_sub (v) (z w : A × A) :
    boost v (z - w) = boost v z - boost v w := by
  apply Prod.ext <;> simp [boost, smul_sub]
  abel

theorem boost_scalar (c) (z : A × A) :
    boost (scalar c) z = c • z := by
  apply Prod.ext <;> simp [boost, scalar]

theorem boost_one (z : A × A) : boost (scalar 1) z = z := by
  rw [boost_scalar, one_smul]

theorem boost_assoc (v w : Dot) (z : A × A) :
    boost (boost v w) z = boost v (boost w z) := by
  apply Prod.ext <;> simp [boost, add_smul, smul_add, mul_smul]
  abel

variable [Prices A] [PriceGroup A] [PriceSMul KC A]

theorem price_boost {p q} {v : Dot} {z : A × A}
    (hv : Price p v) (hz : Price q z) :
    Price (p+q) (boost v z) :=
  ⟨hv.fst.smul hz.fst, (hv.fst.smul hz.snd).add (hv.snd.smul hz.fst)⟩

end

theorem boost_comm (v w : Dot) : boost v w = boost w v := by
  apply Prod.ext <;> simp [boost, mul_comm, add_comm]

theorem price_scalar {p} {c : KC} (h : Price p c) :
    Price p (scalar c) := ⟨h, .zero⟩

def drop (z : Slip) : Slip :=
  (keepOff 1 z.1, keepOff 1 z.2)

theorem drop_sub (x y : Slip) : drop (x - y) = drop x - drop y :=
  Prod.ext (keepOff_sub ..) (keepOff_sub ..)

theorem drop_add (x y : Slip) : drop (x + y) = drop x + drop y :=
  Prod.ext (keepOff_add ..) (keepOff_add ..)

theorem drop_boost (v : Dot) (x : Slip) :
    drop (boost v x) = boost v (drop x) := by
  simp [drop, boost, keepOff_add, keepOff_smul]

section

variable (x y z : Slip)

theorem pair_comm : pair x y = pair y x := by
  simp [pair, couple_comm, add_comm]

theorem pair_zero : pair x 0 = 0 := by
  apply Prod.ext <;> simp [pair, couple_zero_right]

theorem pair_boost (v : Dot) : pair (boost v x) y = boost v (pair x y) := by
  apply Prod.ext <;> simp [pair, boost, couple_add_left, couple_smul_left, mul_add, add_assoc]

theorem pair_add : pair x (y+z) = pair x y + pair x z := by
  apply Prod.ext <;> simp [pair, couple_add_right]
  abel

theorem pair_sub : pair x (y-z) = pair x y - pair x z := by
  apply Prod.ext <;> simp [pair, couple_sub_right]
  abel

theorem pair_drop (hu : Light x.1) (hv : Light x.2) :
    pair x (drop y) = pair x y := by
  simp [drop, pair, hu.couple_keepOff_right, hv.couple_keepOff_right]

end

/-- Restricted marked equation. -/
def Solves (G : Rest) (H : MF) (z f : Slip) : Prop :=
  drop (op G H z + f) = 0

/-! ## Workbench and hard profiles -/

variable [Request] [Design] [Forecast] {s : Stage} {l : Label}

structure Armed (s : Stage) (l : Label) (u : MF) : Prop where
  hard : s.hard l u
  light : Light u

namespace Armed
variable {u v : MF}

theorem add (h : Armed s l u) (k : Armed s l v) : Armed s l (u + v) :=
  ⟨h.hard.add k.hard, h.light.add k.light⟩

theorem sub (h : Armed s l u) (k : Armed s l v) : Armed s l (u - v) :=
  ⟨h.hard.sub k.hard, h.light.sub k.light⟩

theorem smul (h : Armed s l u) (c : KC) : Armed s l (c • u) :=
  ⟨h.hard.const_smul c, h.light.const_smul c⟩

theorem syn (h : Armed s l u) {m} (e : l.Syn m) : Armed s m u :=
  ⟨h.hard.syn e, h.light⟩

theorem wear (h : Armed s l u) : Wear l u :=
  ⟨h.hard.reg, h.hard.flo, h.light.sym⟩

end Armed

structure Crewman (s : Stage) (l : Label) (z : Slip) : Prop where
  first : Armed s l z.1
  second : Armed s l z.2

namespace Crewman

variable {x y : Slip}

theorem tidy [ProfileTheory] (h : Crewman s l x)
    (hs : s.Valid) (hl : s.Audible l) : Tidy s x :=
  ⟨.hard hs hl h.first.hard, .hard hs hl h.second.hard⟩

theorem boosted (h : Crewman s l x) (v : Dot) : Crewman s l (boost v x) :=
  ⟨h.first.smul _, (h.second.smul _).add (h.first.smul _)⟩

theorem sub (h : Crewman s l x) (k : Crewman s l y) : Crewman s l (x-y) :=
  ⟨h.first.sub k.first, h.second.sub k.second⟩

theorem syn (h : Crewman s l x) {m} (e : l.Syn m) : Crewman s m x :=
  ⟨h.first.syn e, h.second.syn e⟩

end Crewman

structure Workshop (s : Stage) (t : Keyboard) : Prop extends Mode.Board s t where
  frame : t.toFrame = s.frame
  stage : s.Valid
  valid : t.G.Valid
  field : t.G.FieldLaws
  hard : WF.HardLaws s t
  vat {y} : Place s y → Vat s y t.G
  site {y} : Place s y → LocalLaw s t y
  base (X : K4) : X 2 ∈ rink s → Price (-fee s 230.41) (t.G.base X)

theorem Workshop.keys [ModeTheory] [ProfileTheory] [WF.HardTheory] [RelayTheory] [DyeTheory]
    (hs : s.Valid) {G} (hg : s.Timber G) :
    Workshop s (s.keys G) := by
  have g := (hs.fieldStage.coat hg).toValid
  refine ⟨(ModeTheory.ensemble hs).keys hg, rfl, hs, g, g.field,
    WF.HardTheory.actual hs hg, DyeTheory.keys hs hg, RelayTheory.atSite hs hg, ?_⟩
  intro X hx
  have α : ExactPrice (s.fy ((1-s.β)/2)) s.α := .mon _
  have t := hs.fieldStage.plane.fieldTape.tape_pen hg α le_rfl (R := s.bandR)
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos]) hx
  exact t.base.plus.mono (by eprice [s.weight_pos])

variable {t : Keyboard} {H : MF} {n : Note}

theorem ok_zero (s : Stage) : OkTag s 0 := ⟨.zero, .zero⟩

theorem tag_zero (s : Stage) : tag s 0 = 0 := by
  simp [tag, Frame.lab]

theorem worn (h : Scion s 0 H) : Wear 0 H :=
  ⟨h.reg, tag_zero s ▸ h.flo, h.sym⟩

theorem core (h : Medic s H) : Mode.CorePrice s (-fee s 230.39) H :=
  fun X hx => (h.price X (Price.mono hx (by eprice [s.weight_pos]))).mono
    (by eprice [s.weight_pos])

theorem zero_medic (s : Stage) : Medic s 0 where
  reg := .zero
  flo := .zero
  sym := .zero
  hol _ := .const _
  price _ _ := Price.zero

namespace Workshop

variable (w : Workshop s t)
include w

theorem tint {y} (hy : Place s y) (h : Scion s 0 H) : Tint s y 0 H :=
  tag_zero s ▸ (w.site hy).tint (ok_zero s) h

theorem sheet [ArcTheory] (h : Medic s H) : Sheet s t.G H where
  valid := w.valid
  base := w.base
  reg := h.reg
  jet X hx := by
    have hh := (w.site (show Place s 0 from Price.zero)).hol (ok_zero s) h.toScion X hx
    rw [Plane.centered_zero] at hh
    have k (Y : K4) (hy : Y ∈ disc (leafRate s) X) : Y 2 ∈ rink s := by
      rw [← sub_add_cancel (Y 2) (X 2)]
      change High _ (Y-X) at hy
      exact ((hy.price.apply 2).mono (by eprice [s.weight_pos] : -s.bandR ≤ _)).add hx
    exact (price_jet4 (by eprice [s.weight_pos]) hh (fun Y hy => h.price Y (k Y hy))).mono
      (by eprice [s.weight_pos])

omit w in
theorem ticket (hl : s.Audible l) : Ticket s l.pitch l :=
  ⟨hl, by rw [sub_self]; exact .zero⟩

theorem dyer (hl : s.Audible l) : Dyer s l.pitch t :=
  ⟨w.vat hl.pitch, w.toBoard, w.stage, hl.pitch, w.hard⟩

theorem pinned (hn : s.Tuned n) :
    t.G.Pass n.lab (t.pin n) (s.hard n.lab) s.pinLoss :=
  (w.dyer hn.audible).pinned hn

theorem X (hn : s.Tuned n) : Armed s n.lab (t.X n) :=
  let d := w.dyer hn.audible
  let tk := ticket hn.audible
  ⟨d.read tk (d.dyed_X hn tk.near), (w.playing hn).clean.light⟩

theorem D2 (hl : s.Audible l) (h : Scion s 0 H)
    {u} (hu : Armed s l u) :
    s.hard l (t.G.D2 H u) ∧ SymF (t.G.D2 H u) := by
  have v := w.vat hl.pitch
  have d := v.D2 (w.tint hl.pitch h).dyed (v.dip (ticket hl) hu.hard hu.light.sym)
  rw [zero_add] at d
  exact ⟨v.read (ticket hl) d, d.sym⟩

theorem variable_clean (hn : s.Tuned n) (h : Scion s 0 H) :
    ∃ b, t.G.Clean n.lab (t.pin n) (t.G.D2 H (t.X n))
      (t.a H (t.reed n)) (t.XVar H n) b :=
  ⟨_, ((w.dyer hn.audible).XVar hn (ticket hn.audible).near
    (w.tint hn.audible.pitch h).dyed).2⟩

theorem man (hn : s.Tuned n) (h : Scion s 0 H) :
    Crewman s n.lab (shoot t H n) := by
  have d := w.dyer hn.audible
  have tk := ticket hn.audible
  obtain ⟨dy, c⟩ := d.XVar hn tk.near (w.tint hn.audible.pitch h).dyed
  exact ⟨w.X hn, d.read tk dy, c.light⟩

theorem inserted (hn : s.Tuned n) (h : Scion s 0 H) :
    Mode.AtNote s t H n :=
  w.insertions.note h.reg (worn h).flo.still hn

theorem counter (hn : s.Tuned n) (h : Scion s 0 H) :
    Mode.AtReed s t H (t.reed n) :=
  w.insertions.reed h.reg (worn h).flo.still (w.playing hn).reed

end Workshop

/-! ## Price through hard solves -/

def observe (Y : MF) (z : Slip) : Dot :=
  (listen Y z.1, listen Y z.2)

def send (Y : MF) (b : Dot) : Slip :=
  (b.1 • Y, b.2 • Y)

section
omit [Request] [Design] [Forecast]

theorem observe_sub (Y) (x y : Slip) :
    observe Y (x-y) = observe Y x - observe Y y :=
  Prod.ext (listen_sub_right ..) (listen_sub_right ..)

theorem observe_boost (Y) (v : Dot) (z) :
    observe Y (boost v z) = boost v (observe Y z) := by
  simp [observe, boost, listen_smul_right, listen_add_right]

theorem observe_zero (z) : observe 0 z = 0 :=
  Prod.ext (listen_zero_left _) (listen_zero_left _)

theorem send_neg (Y) (v) : send Y (-v) = - send Y v := by
  apply Prod.ext <;> simp [send]

theorem send_boost (Y) (b v : Dot) :
    boost v (send Y b) = send Y (boost v b) := by
  simp [send, boost, mul_smul, add_smul]

theorem pair_send (z) (Y : MF) (b) :
    pair z (send (bar Y) b) = boost b (observe Y z) := by
  simp [pair, send, listen, observe, boost, couple_smul_right, couple_comm z.1 (bar Y),
    couple_comm z.2 (bar Y), add_comm]

end

variable {x z : Slip} {p : ℝ}

namespace Workshop

variable (w : Workshop s t)
include w

/-- Single slot, no need to control the regularity of the source.
Enough that what remains of it after dropping constrained entries
is determined by the operator and pin. -/
theorem one_slot (hl : s.Audible l)
    {Y g} (pass : t.G.Pass l Y (s.hard l) g)
    {u f} {b : KC} (hu : Armed s l u) (eqn : keepOff 1 (t.G.L u + f) = b • Y)
    (price : Price p f) (obs : Price p (listen Y u)) :
    Price (p - g) u := by
  have hv := w.vat hl.pitch
  have hL := hv.L (hv.dip (ticket hl) hu.hard hu.light.sym)
  have hf : Armed s l (keepOff 1 f) := by
    rw [keepOff_add, add_comm, ← eq_sub_iff_add_eq] at eqn
    rw [eqn]
    have pin : Armed s l Y := ⟨pass.slot, pass.slot_light⟩
    exact (pin.smul b).sub ⟨(hv.read (ticket hl) hL).keepOff 1, hL.sym.keepOff 1⟩
  rw [keepOff_add] at eqn
  have sol : ∃ c, t.G.Solution l Y (keepOff 1 f) (listen Y u) u c := by
    by_cases h : Y = 0
    · refine ⟨0, hu.hard.toProfile, hu.light, ?_, rfl, fun _ => rfl⟩
      rw [keepOff_add, keepOff_idem, eqn, h, smul_zero, smul_zero]
    refine ⟨b, hu.hard.toProfile, hu.light, ?_, rfl, fun e => (h e).elim⟩
    rw [keepOff_add, keepOff_idem, eqn]
  obtain ⟨_, sol⟩ := sol
  exact (w.field.price_solution pass sol hu.hard hf.hard hf.light.sym (price_keepOff price 1) obs).fst

section
variable [ProfileTheory] [ArcTheory]

theorem two_slots (hl : s.Audible l) (h : Medic s H)
    {Y g} (pass : t.G.Pass l Y (s.hard l) g) (hg : 0 ≤ g)
    {f} {b : Dot} (hz : Crewman s l z)
    (eqn : drop (op t.G H z + f) = send Y b)
    (price : Price p f) (obs : Price p (observe Y z)) :
    Price (p - 2*g - fee s 230.42) z := by
  have base := w.one_slot hl pass (b := b.1) hz.first
    (congrArg Prod.fst eqn) price.fst obs.fst
  have mark : keepOff 1 (t.G.L z.2 + (t.G.D2 H z.1 + f.2)) = b.2 • Y := by
    rw [← add_assoc]
    exact congrArg Prod.snd eqn
  have e : p - g - fee s 230.42 ≤ p := by eprice [s.weight_pos, hg]
  have d := (w.sheet h).price_D2 (hz.tidy w.stage hl).1 base
  exact ⟨base.mono (by eprice [s.weight_pos, hg]),
    (w.one_slot hl pass hz.second mark (d.add (price.snd.mono e))
      (obs.snd.mono e)).mono (by linarith only)⟩

theorem vacant_price (hl : s.Audible l) (h : Medic s H)
    {g} (lo : 0 ≤ g) (hi : g ≤ s.fy 0.1) (gap : s.Gap l g)
    {f} (hz : Crewman s l z)
    (eqn : Solves t.G H z f) (price : Price p f) :
    Price (p - 2*g - fee s 230.43) z := by
  have eq : drop (op t.G H z + f) = send 0 0 :=
    eqn.trans (by apply Prod.ext <;> simp [send])
  have pass := w.hard.vacant hl lo hi gap
  exact (w.two_slots hl h pass (by eprice [lo, s.weight_pos]) hz eq price
    (by rw [observe_zero]; exact .zero)).mono (by eprice [s.weight_pos])

end

/-! ## Marked symmetry -/

private theorem D2_sub {u v} (hu : Reg u) (hv : Reg v) :
    t.G.D2 H (u-v) = t.G.D2 H u - t.G.D2 H v := by
  rw [w.field.D2_comm H, w.field.D2_comm H u, w.field.D2_comm H v,
      eq_sub_iff_add_eq, ← w.field.D2_add (hu.sub hv) hv, sub_add_cancel]

theorem op_sub (hx : Crewman s l x) (hz : Crewman s l z) (H) :
    op t.G H (x-z) = op t.G H x - op t.G H z := by
  apply Prod.ext
  · exact w.field.L_sub hx.first.hard.reg hz.first.hard.reg
  · simp only [op, Prod.snd_sub, Prod.fst_sub]
    rw [w.field.L_sub hx.second.hard.reg hz.second.hard.reg,
      w.D2_sub hx.first.hard.reg hz.first.hard.reg, sub_add_sub_comm]

theorem solves_sub (hx : Crewman s l x) (hz : Crewman s l z)
    {f g} (ex : Solves t.G H x f) (ez : Solves t.G H z g) :
    Solves t.G H (x-z) (f-g) := by
  rw [Solves, w.op_sub hx hz, sub_add_sub_comm, drop_sub, ex, ez, sub_self]

theorem op_boost (hz : Crewman s l z) (v : Dot) (H) :
    op t.G H (boost v z) = boost v (op t.G H z) := by
  have a := hz.first.hard.reg
  have b := hz.second.hard.reg
  apply Prod.ext
  · exact w.field.L_smul a _
  · simp only [op, boost]
    rw [w.field.L_add (b.const_smul _) (a.const_smul _),
      w.field.L_smul b, w.field.L_smul a, w.field.D2_comm H, w.field.D2_smul a,
      w.field.D2_comm z.1 H, smul_add]
    abel

theorem couple_L {u v} (hu : Armed s (-l) u) (hv : Armed s l v) :
    couple u (t.G.L v) = couple v (t.G.L u) :=
  w.field.couple_L hu.hard.reg hv.hard.reg hu.hard.flo hv.hard.flo
    hu.light.sym hv.light.sym (.inr hv.hard.short)

variable [CombatTheory]

theorem couple_D2 (h : Scion s 0 H) {u v} (hu : Armed s (-l) u) (hv : Armed s l v) :
    couple u (t.G.D2 H v) = couple v (t.G.D2 H u) := by
  rw [w.field.D2_comm H v]
  exact CombatTheory.trio w.valid hv.wear (worn h) hu.wear
    (by rw [add_zero, add_neg_cancel]; exact ⟨rfl, .zero⟩) (.inl hv.hard.short)

theorem pair_op (h : Scion s 0 H) (hx : Crewman s (-l) x) (hz : Crewman s l z) :
    pair x (op t.G H z) = pair z (op t.G H x) := by
  apply Prod.ext
  · exact w.couple_L hx.first hz.first
  · simp only [op, pair, couple_add_right]
    rw [w.couple_L hx.first hz.second, w.couple_L hx.second hz.first,
      w.couple_D2 h hx.first hz.first]
    abel

end Workshop

/-! ## The shot -/

def meter (t : Keyboard) (H : MF) (n : Note) : Dot :=
  (1, t.a H (t.reed n))

def debit (t : Keyboard) (H : MF) (n : Note) : Dot :=
  (t.d n, t.dVar H n - t.a H (t.reed n) * t.d n)

omit [Request] [Design] [Forecast] in
theorem debit_meter (t : Keyboard) (H : MF) (n : Note) :
    boost (debit t H n) (meter t H n) = ((t.d n : KC), t.dVar H n) := by
  simp [boost, debit, meter, mul_comm]

/-- Marked Schur projection. -/
def project (t : Keyboard) (H : MF) (n : Note) (f : Slip) : Dot :=
  pair (shoot t H n.opp) f

namespace Workshop

variable (w : Workshop s t)
include w

theorem debit_opp (hn : s.Tuned n) (h : Scion s 0 H) :
    debit t H n.opp = debit t H n := by
  rw [debit, debit, Keyboard.dVar, Keyboard.dVar, (w.inserted hn h).opp,
    (w.playing hn).d_opp, Frame.reed_opp, (w.counter hn h).opp]

theorem shoot_observe (hn : s.Tuned n) (h : Scion s 0 H) :
    observe (t.pin n) (shoot t H n) = meter t H n :=
  let ⟨_, c⟩ := w.variable_clean hn h
  Prod.ext (w.playing hn).clean.obs c.obs

section
variable [CombatTheory]

theorem direct (hn : s.Tuned n) (h : Scion s 0 H) :
    t.direct H n = listen (t.X n) (t.G.D2 H (t.X n)) := by
  symm
  rw [listen, Keyboard.direct, ← (w.playing hn).X_opp]
  have hx := w.X hn
  have ho : Armed s (-n.lab) (t.X n.opp) := w.X (w.playing hn).opp
  exact CombatTheory.trio w.valid (worn h) hx.wear ho.wear
    (by rw [zero_add, add_neg_cancel]; exact ⟨rfl, .zero⟩) (.inr (.inl hx.hard.short))

theorem shoot_eq (hn : s.Tuned n) (h : Scion s 0 H) :
    drop (op t.G H (shoot t H n)) = send (t.pin n) (debit t H n) := by
  have a := (w.playing hn).clean.toSolution
  obtain ⟨b, c⟩ := w.variable_clean hn h
  have eb : (debit t H n).2 = b := by
    rw [w.field.sec_solution c.toSolution a, ← w.direct hn h]
    simp only [debit, Keyboard.dVar]
    ring
  have eq : keepOff 1 (t.G.L (t.X n)) = (t.d n : KC) • t.pin n := by
    simpa only [add_zero] using a.eqn
  apply Prod.ext
  · exact eq
  · simp only [send, eb]
    exact c.eqn

/-- Exact marked Schur identity. -/
theorem schur (hn : s.Tuned n) (h : Scion s 0 H)
    (hz : Crewman s n.lab z) {f} (eqn : Solves t.G H z f) :
    boost (debit t H n) (observe (t.pin n) z) + project t H n f = 0 := by
  have o := (w.playing hn).opp
  have hx : Crewman s (-n.lab) (shoot t H n.opp) := w.man o h
  rw [← pair_send, ← (w.playing hn).pin_opp, ← w.debit_opp hn h, ← w.shoot_eq o h,
      pair_drop _ _ hz.first.light hz.second.light, ← w.pair_op h hx hz,
      project, ← pair_add, ← pair_drop _ _ hx.first.light hx.second.light,
      eqn, pair_zero]

end

theorem a_price (hn : s.Tuned n) (h : Medic s H) :
    Price (-fee s 230.45002) (t.a H (t.reed n)) :=
  ((w.counter hn h.toScion).price (core h)).mono (by eprice [s.weight_pos])

theorem shoot_price [CombatTheory] [ProfileTheory] [ArcTheory]
    (hn : s.Tuned n) (h : Medic s H) :
    Price (-fee s 230.45003) (shoot t H n) := by
  have e : drop (op t.G H (shoot t H n) + 0) = send (t.pin n) (debit t H n) := by
    rw [add_zero, w.shoot_eq hn h.toScion]
  have obs : Price (-fee s 230.45002) (observe (t.pin n) (shoot t H n)) := by
    rw [w.shoot_observe hn h.toScion]
    exact ⟨Price.one.mono (by eprice [s.weight_pos]), w.a_price hn h⟩
  exact (w.two_slots hn.audible h (w.pinned hn) (by eprice [s.weight_pos])
    (w.man hn h.toScion) e Price.zero obs).mono (by eprice [s.weight_pos])

end Workshop

/-! ## At a pole -/

variable {E : ℝ}

/-- Price data on bias and impedance. -/
structure Detuning (s : Stage) (t : Keyboard) (E : ℝ) (n : Note) : Prop where
  bias : Price (E - s.fy s.geom) (t.bias n)
  price : Price (E - s.fy s.geom) (t.d n : KC)
  low : Low (E + s.fy s.geom) (t.d n : KC)

structure Strike (s : Stage) (t : Keyboard) (E : ℝ) (H : MF) (n : Note) : Prop
    extends Detuning s t E n where
  var : Price (2*E - fee s 230.45004) (t.dVar H n)
  tail : Price (E - fee s 230.45004) (debit t H n).2

namespace Workshop
variable (w : Workshop s t)
include w

theorem detuning [PlaneTheory] (hn : s.Tuned n)
    (r : Bond.Range s E) (he : ExactPrice E (s.Λ n)) :
    Detuning s t E n := by
  have err := Frequency.resonance_error w.stage hn
  change Price _ ((n.key - s.baseKey (s.frame.reed n)) - _) at err
  rw [← w.frame] at err
  have root := (w.calibration (w.playing hn).reed).root
  have k : ExactPrice E (n.key - t.root (t.reed n)) := by
    have := he.add ((err.high (by eprice [s.weight_pos, r.2])).sub
      (root.high (by eprice [s.weight_pos, r.2])))
    rw [← add_sub_assoc, add_sub_cancel, sub_sub_sub_cancel_right] at this
    exact this
  have dr := w.stage.frame.drift
  have τ : t.τ = s.frame.τ := by rw [w.frame]
  have bp : Price (E-s.fy s.geom) (t.bias n) := by
    rw [Keyboard.bias, τ, div_eq_mul_inv, sub_eq_add_neg]
    exact k.price.mul dr.τ_inv_price
  have bl : Low (E+s.fy s.geom) (t.bias n) := by
    rw [Keyboard.bias, τ, ← sub_neg_eq_add]
    exact k.low.div dr.τ_price dr.τ_pos.ne'
  have sign : ExactPrice 0 (n.q / |n.q|) := by
    rcases (show n.q ≠ 0 from hn.audible.low.ne_zero).lt_or_gt with h|h
    · rw [abs_of_neg h, div_neg, div_self h.ne]; exact ExactPrice.one.neg
    · rw [abs_of_pos h, div_self h.ne']; exact .one
  have er := (w.playing hn).taylor bp
  constructor
  · exact bp
  · apply Price.ofK
    have a := sign.price.mul bp
    rw [zero_add] at a
    rw [← sub_add_cancel (t.d n) (n.q / |n.q| * t.bias n)]
    exact (er.mono (by eprice [s.weight_pos, r.1])).add a
  · apply Low.ofK
    have a := sign.low.mul bl
    rw [zero_add] at a
    have := a.add (er.high (by eprice [s.weight_pos, r.1]))
    simpa only [add_sub_cancel] using this

theorem strike [PlaneTheory] (hn : s.Tuned n)
    (r : Bond.Range s E) (he : ExactPrice E (s.Λ n))
    (h : Medic s H) (hp : Price (2*E) (t.P H (t.reed n))) :
    Strike s t E H n := by
  have d := w.detuning hn r he
  have v := (w.inserted hn h.toScion).taylor d.bias (core h)
  have e : Price (2*E-fee s 230.45004) (t.dVar H n) := by
    rw [← sub_add_cancel (t.dVar H n) (t.P H (t.reed n))]
    exact (v.mono (by eprice [s.weight_pos])).add (hp.mono (by eprice [s.weight_pos]))
  exact ⟨d, e, (e.mono (by eprice [s.weight_pos, r.1])).sub
    (((w.a_price hn h).mul d.price).mono (by eprice [s.weight_pos]))⟩

end Workshop

/-- Reading back the two-price system. -/
theorem Strike.collect (d : Strike s t E H n)
    {o : Dot} (ho : Price (p+E-fee s 230.45004) (boost (debit t H n) o)) :
    Price (p-fee s 230.45006) o := by
  have inv {x : KC} {a} (h : Price a ((debit t H n).1 * x)) :
      Price (a - (E+s.fy s.geom)) x :=
    mul_div_cancel_left₀ x d.low.ne_zero ▸ h.div d.low
  have p1 : Price (p-fee s 230.450041) o.1 :=
    (inv ho.fst).mono (by eprice [s.weight_pos])
  have p2 : Price (p+E-fee s 230.45005) ((debit t H n).1 * o.2) := by
    rw [← add_sub_cancel_right ((debit t H n).1 * o.2) ((debit t H n).2 * o.1)]
    exact (ho.snd.mono (by eprice [s.weight_pos])).sub
      ((d.tail.mul p1).mono (by eprice [s.weight_pos]))
  exact ⟨p1.mono (by eprice [s.weight_pos]), (inv p2).mono (by eprice [s.weight_pos])⟩

namespace Workshop

variable (w : Workshop s t)
include w

/-- Marked pole estimate.

The leading coefficient `v` is specified by a pairing criterion:
the opposite shot projects the forcing to minus impedance times
`v`, to precision one detuning power relative to the size of the
forcing. No impedance variation enters this criterion. -/
theorem pole [ProfileTheory] [ArcTheory] [CombatTheory]
    (hn : s.Tuned n) (h : Medic s H) (d : Strike s t E H n)
    {f} {v : Dot} (hz : Crewman s n.lab z)
    (ez : Solves t.G H z f)
    (pf : Price p f) (pv : Price (p-E) v)
    (close : Price (p+E) (project t H n f + (t.d n : KC) • v)) :
    Price (p-fee s 230.45007) (z - boost v (shoot t H n)) := by
  have a := h.toScion
  have x := w.man hn a
  have error : Price (2*E-fee s 230.45004)
      (boost (debit t H n) (meter t H n) - scalar (t.d n)) := by
    rw [debit_meter]
    constructor
    · simp [scalar]
    · simpa [scalar] using d.var
  have obs : Price (p-fee s 230.45006)
      (observe (t.pin n) (z - boost v (shoot t H n))) := by
    apply d.collect
    have sch := eq_neg_of_add_eq_zero_left (w.schur hn a hz ez)
    rw [observe_sub, observe_boost, w.shoot_observe hn a, boost_sub, sch,
      ← boost_assoc, boost_comm (debit t H n) v, boost_assoc]
    have c : Price (p+E-fee s 230.45004) _ :=
      (close.mono (by eprice [s.weight_pos])).add
        ((price_boost pv error).mono (by linarith only))
    rw [boost_sub, boost_comm v (scalar _), boost_scalar,
      add_assoc, add_sub_cancel] at c
    rw [← neg_add']
    exact c.neg
  have eqn : drop (op t.G H (z - boost v (shoot t H n)) + f) =
      send (t.pin n) (-boost v (debit t H n)) := by
    rw [w.op_sub hz (x.boosted v), sub_add_eq_add_sub, drop_sub, ez, w.op_boost x,
      drop_boost, w.shoot_eq hn a, send_boost, zero_sub, send_neg]
  exact (w.two_slots hn.audible h (w.pinned hn) (by eprice [s.weight_pos])
    (hz.sub (x.boosted v)) eqn (pf.mono (by eprice [s.weight_pos]))
    obs).mono (by eprice [s.weight_pos])

end Workshop

/-! ## Projection price -/

def Regular (z : Slip) : Prop := Reg z.1 ∧ Reg z.2

omit [Request] [Design] [Forecast] in
theorem Regular.sub (a : Regular x) (b : Regular z) : Regular (x-z) :=
  ⟨a.1.sub b.1, a.2.sub b.2⟩

theorem Stowed.regular_force [ProfileTheory] [ArcTheory] [FilterTheory] [TransferTheory]
    {ι : Type} [Finite ι] {G : Rest} {u : Duel ι}
    (k : Stowed s G H u) (g : G.Valid) (h : Reg H)
    {I : Code ι} (hi : I ≤ war) (hz : I ≠ 0) :
    Regular (force G u I) :=
  let r := (k.erase_stowed hi hz).hit_reg g h
  ⟨r _, r _⟩

section

variable [GenericTheory] [IntegrationTheory] {q : ℝ}

theorem SmallBox.couple_price {u v : MF} (hu : SmallBox s u) (hv : Reg v)
    (hp : Price p u) (hq : Price q v) :
    Price (p+q+-s.bandR) (couple u v) := by
  refine price_pave (hu.reg.eePair hv).lifts (fun X => price_pair (hp X) (hq X)) ?_
  intro X ne
  by_contra hx
  exact ne (by simp [hu.off X hx, EE.pair])

theorem Tidy.pair_price (hx : Tidy s x) (hz : Regular z)
    (hp : Price p x) (hq : Price q z) :
    Price (p+q+-s.bandR) (pair x z) :=
  ⟨hx.1.couple_price hz.1 hp.fst hq.fst,
    (hx.1.couple_price hz.2 hp.fst hq.snd).add (hx.2.couple_price hz.1 hp.snd hq.fst)⟩

theorem Workshop.project_diff [CombatTheory] [ProfileTheory] [ArcTheory]
    (w : Workshop s t) (hn : s.Tuned n) (h : Medic s H)
    (hx : Regular x) (hz : Regular z) (d : Price p (x-z)) :
    Price (p-fee s 230.45004) (project t H n x - project t H n z) := by
  rw [project, project, ← pair_sub]
  have o := (w.playing hn).opp
  exact (((w.man o h.toScion).tidy w.stage o.audible).pair_price (hx.sub hz)
    (w.shoot_price o h) d).mono (by eprice [s.weight_pos])

end

/-! ## Cutting a stationary combat -/

variable {ι : Type} [Finite ι]

/-- Slot data available after a stationary minority cut, with
both readouts available via the marked action. -/
structure Run (s : Stage) (t : Keyboard) (B : Battle ι) (lo : Code ι → Prop)
    (H : MF) (Y : Duel ι) : Prop where
  stowed : Stowed s t.G H Y
  manned {I} : B.kept lo I → Crewman s (B.label I) (pack Y I)
  skip {I} : I ≤ war → I ≠ 0 → ¬ B.kept lo I → pack Y I = 0
  solves {I} : B.kept lo I → 2 ≤ I.size →
    Solves t.G H (pack Y I) (force t.G Y I)

/-- Boost encoding a scale and a logarithmic variation. -/
def scale (r δ : KC) : Dot := (r, r*δ)

omit [Request] [Design] [Forecast] in
theorem scale_zero (r) : scale r 0 = scalar r := by simp [scale, scalar]

variable {B : Battle ι}

omit [Request] [Design] [Forecast] in
theorem still_syn (b : B.Still) : (-B.topLabel).Syn 0 :=
  neg_zero (G := Label) ▸ (show B.topLabel.Syn 0 from
    ⟨b.1, by simpa using b.2⟩).neg

theorem placed {y} (r : B.Ready s) (h : B.Near y) : Place s y :=
  let ⟨⟨i⟩, _⟩ := Nat.card_pos_iff.mp ((by decide : 0 < 3).trans_le r.size)
  (show Ticket s y (B.n i).lab from
    ⟨(r.tuned i).audible, h.leaf r.toDuty i⟩).place

/-- Cut with scales and counterterms of our choice. -/
theorem Workshop.cut [MajorityTheory] [Cal.ZoomTheory] [ProfileTheory]
    (w : Workshop s t) (et : B.t = t)
    {lo : Code ι → Prop} (m : Minority lo) (r : B.Ready s)
    (b : B.Still) {y} (hy : B.Near y) {g : Duel ι} (hg : HardCombat s B g)
    (h : Scion s 0 H) (a δ : ι → KC) :
    ∃ Y, Run s t B lo H Y ∧
      (∀ i, pack Y (leg i) = boost (scale (a i) (δ i)) (shoot t H (B.n i))) ∧
      action t.G Y war =
        (∏ i ∈ MI.letters ι, a i) • ((B.signal g,
          B.test g H + (∑ i ∈ MI.letters ι, δ i) * B.signal g) : Dot) := by
  subst t
  have k := w.tint (placed r hy) h
  have t : Tint s y (-B.topLabel) H :=
    ⟨k.toWear.syn (still_syn b).symm,
      (congrArg Prod.snd (still_syn b).1).trans k.q, k.ratio⟩
  obtain ⟨Y, u⟩ := (MajorityTheory.rules r).cut hg m hy t a δ fun n => (n b).elim
  have armed I hi hm : Armed s (B.label I) (Y I) :=
    ⟨u.hard I hi hm, u.light I hi hm⟩
  have manned I (hi : B.kept lo I) : Crewman s (B.label I) (pack Y I) := by
    have e : (B.label (I+mark)).Syn (B.label I) := by
      rw [Battle.label_add, Battle.label_mark]
      simpa using (Label.Syn.refl (B.label I)).add (still_syn b)
    have z := hi.1.1
    exact ⟨armed I z (unmarked hi.1.le),
      (armed (I+mark) (by simp [z]) (by simp [z])).syn e⟩
  have stowed : Stowed s B.t.G H Y := by
    have tidy I (hi : B.kept lo I) :=
      (manned I hi).tidy r.valid (r.audible I hi.1 hi.2.1)
    refine ⟨u.head, u.test, fun n hn hm => ?_⟩
    by_cases z : Y n = 0
    · rw [z]; exact .zero
    rcases u.keeps n hn hm z with i|⟨I, i, rfl⟩
    · exact (tidy _ i).1
    · exact (tidy _ i).2
  refine ⟨Y, ⟨stowed, manned _, ?_, ?_⟩, ?_, ?_⟩
  · intro I hi hz nk
    exact Prod.ext (u.zero hi hz nk) (u.zero_mark hz nk)
  · intro I hi si
    rw [Solves, ← stowed.balance w.valid hi.1.le hi.1.1]
    exact Prod.ext (u.solves I hi si) (u.solves_mark I hi si)
  · intro i
    apply Prod.ext
    · exact u.leaf i
    · simp only [pack, boost, scale, shoot, u.leaf_mark, Battle.response,
        ite_eq_left b, smul_add, mul_smul, Battle.X]
  · exact Prod.ext (u.value b) u.value_mark

/-! ## Variation rules and joint lifting -/

open Set
open scoped ComplexConjugate

omit [Request] [Design] [Forecast] in
theorem jcomp {A B R T : Type} [Reps A R] [Reps B T] {S : Set A}
    {Q : B → Prop} {f : B → MF}
    (h : LiftsOn (fun z : B × K4 => f z.1 z.2) {z | Q z.1}) {g : A → B}
    (j : LiftsOn g S) (k : ∀ a ∈ S, Q (g a)) :
    JField S (fun a => f (g a)) :=
  h.comp (.pair (j.comp LiftsOn.id.fst fun _ e => e.1) LiftsOn.id.snd)
    fun _ e => k _ e.1

namespace Workshop

variable (w : Workshop s t)
include w

theorem XVar_add (hn : s.Tuned n) (h : Scion s 0 H) {J} (k : Scion s 0 J) :
    t.XVar (H+J) n = t.XVar H n + t.XVar J n := by
  obtain ⟨_, b⟩ := w.variable_clean hn h
  obtain ⟨_, c⟩ := w.variable_clean hn k
  have v := (worn h).add (worn k)
  have a := w.insertions.reed v.reg v.flo.still (w.playing hn).reed
  rw [Keyboard.XVar, w.field.D2_add h.reg k.reg, a.via_counter,
    couple_add_left, ← (w.counter hn h).via_counter, ← (w.counter hn k).via_counter,
    w.field.answer_of_clean (w.field.clean_add b c)]

theorem XVar_smul (hn : s.Tuned n) (h : Scion s 0 H) (c : KC) :
    t.XVar (c • H) n = c • t.XVar H n := by
  obtain ⟨_, b⟩ := w.variable_clean hn h
  have v := (worn h).smul c
  have a := w.insertions.reed v.reg v.flo.still (w.playing hn).reed
  rw [Keyboard.XVar, w.field.D2_smul h.reg, a.via_counter,
    couple_smul_left, ← (w.counter hn h).via_counter,
    w.field.answer_of_clean (w.field.clean_smul b c)]

theorem XVar_bar (hn : s.Tuned n) (h : Scion s 0 H) :
    t.XVar (bar H) n.opp = bar (t.XVar H n) := by
  obtain ⟨_, b⟩ := w.variable_clean hn h
  have no := w.playing hn
  rw [Keyboard.XVar, (w.counter no.opp h).star, Frame.reed_opp,
    (w.counter hn h).opp, no.pin_opp, no.X_opp,
    w.field.D2_bar h.reg (w.X hn).hard.reg,
    w.field.answer_of_clean (w.field.clean_bar b)]

theorem XVar_rev (r : t.G.Reversible) (hn : s.Tuned n) (h : Scion s 0 H) :
    t.XVar (revF H) n.opp = revF (t.XVar H n) := by
  obtain ⟨_, b⟩ := w.variable_clean hn h
  have no := w.playing hn
  rw [Keyboard.XVar, (w.counter no.opp h).reversal r, Frame.reed_opp,
    (w.counter hn h).opp, no.pin_opp, no.X_opp, ← no.rev_pin, ← no.rev_X r,
    w.field.D2_rev r h.reg (w.X hn).hard.reg h.sym (w.X hn).light.sym,
    w.field.answer_of_clean (w.field.clean_rev r b)]

variable [ProfileTheory] [GenericTheory] [IntegrationTheory]
    [TransferTheory] [FilterTheory]

omit [ProfileTheory] [GenericTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] in
theorem hard_XVar (hn : s.Tuned n) (h : Scion s 0 H) : s.hard n.lab (t.XVar H n) := by
  simpa only [shoot] using (w.man hn h).second.hard

/-- Joint liftability of both shot jets. -/
theorem joint
    {A R : Type} [Reps A R] {S : Set A} {P : A → MF} {m : A → Note}
    (jp : JJet S P) (hp : ∀ a ∈ S, Scion s 0 (P a))
    (jm : LiftsOn m S) (hm : ∀ a ∈ S, s.Tuned (m a)) :
    JJet S (fun a => t.X (m a)) ∧ JJet S (fun a => t.XVar (P a) (m a)) := by
  have jr : LiftsOn (fun a => t.reed (m a)) S :=
    .pair (.pair (jm.fst.fst.sub (.mul (.const _) jm.snd.snd.snd)) jm.fst.snd)
      (.pair jm.snd.fst jm.snd.snd.fst)
  have hr a ha := (w.playing (hm a ha)).reed
  have jc : JField S (fun a => t.counter (t.reed (m a))) :=
    jcomp (f := t.counter) w.liftable.counter jr hr
  have jp' : JField S P :=
    LiftsOn.matrix fun i j => jp.apply (.v i j)
  have ja : LiftsOn (fun a => t.a (P a) (t.reed (m a))) S :=
    (lifts_couple jp' jc fun a ha => (w.insertions.counter (hr a ha)).support).congr
      fun a ha => (w.counter (hm a ha) (hp a ha)).via_counter.symm
  have jy : JField S (fun a => t.pin (m a)) :=
    jcomp (f := t.pin) w.liftable.pin jm hm
  have jl : LiftsOn (fun a => (m a).lab) S :=
    .pair jm.fst jm.snd.snd.snd
  have stage := w.stage.fieldStage
  have jx : JJet S (fun a => t.X (m a)) :=
    jjet (jcomp (f := t.X) w.liftable.X jm hm) fun a h =>
      stage.uniform (hm a h).audible (w.X (hm a h)).hard
  refine ⟨jx, jjet ?_ fun a h => stage.uniform (hm a h).audible
    (w.hard_XVar (hm a h) (hp a h))⟩
  have d a h := w.D2 (hm a h).audible (hp a h) (w.X (hm a h))
  unfold JField Keyboard.XVar
  exact (w.field.liftsOn_answer
    (fun a h => stage.boxed (hm a h).audible)
    (fun a h => w.pinned (hm a h))
    jl jy (jD2 w.valid jp jx) ja
    (fun a h => (d a h).1) (fun a h => (d a h).2)
    (fun a h e => ((w.playing (hm a h)).pin_ne e).elim)).1

end Workshop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew
