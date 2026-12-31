module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMALedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HardTheory

/-!
# Carrying hard bands through the recipes

On the finitely many slots of an interaction, the pitches touched
at the hard solves can be taken near one location y. Work **inside**
the calculation using another condition on all the fields, centered
at y, without any restriction on whether the current labels are
audible. It's a graded differential algebra condition, and at the
hard solves we can read/write with the true hard bands of the solver.

* `Dyed`: regular symmetric content with centered band condition.
* `Vat`, `DyeTheory`: keyboard rules for hard-slot computations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

/-- Pitch and charge appropriate for the location's hard solves. -/
structure Ticket (s : Stage) (y : K) (l : Label) : Prop extends s.Audible l where
  near : Price 0 (l.pitch - y)

/-- Centered band condition. -/
structure Zone (s : Stage) (y : K) (l : Label) {A : Type} [Zero A] [Arcs A]
    (u : K4 → A) : Prop where
  within : Within s.bandN l.q (s.centered y u)
  ratio (x t : K) : Price (-s.bandN) (x ^ 2) →
    Hol (onSlice (s.centered y u)) (ratioDisc s.bandN x ×ˢ disc s.bandN t)

/-- For a metric or density coefficient. -/
structure Dyed (s : Stage) (y : K) (l : Label) (u : MF) : Prop
    extends Wear l u, Zone s y l u

structure Vat (s : Stage) (y : K) (G : Rest) : Prop where
  valid : G.Valid
  -- convert at a hard slot
  dip {l} (t : Ticket s y l) {u : MF} (hu : s.hard l u) (su : SymF u) : Dyed s y l u
  read {l} (t : Ticket s y l) {u : MF} (hu : Dyed s y l u) : s.hard l u
  -- density computations
  head : Dyed s y 0 G.gc
  L {l u} (hu : Dyed s y l u) : Dyed s y l (G.L u)
  D2 {l m u v} (hu : Dyed s y l u) (hv : Dyed s y m v) : Dyed s y (l+m) (G.D2 u v)
  hit {σ : Type} [Finite σ] {l : σ → Label} {u : Series σ MF}
    (head : u 0 = G.gc) (dyed : ∀ n, Dyed s y (MI.weight l n) (u n)) (n) :
    Dyed s y (MI.weight l n) (G.hit u n)

class DyeTheory : Prop where
  keys [Zoom] [Request] [Design] [Forecast] {s : Stage} (hs : s.Valid) {G : Rest}
    (hG : s.Timber G) {y} (hy : Place s y) :
    Vat s y (s.keys G).G
  plane [Zoom] [Request] [Design] [Forecast] {s : Stage} (hs : s.Valid) {y}
    (hy : Place s y) :
    Vat s y s.rest

variable {s : Stage} {y : K} {l m : Label} {u v : MF}

/-! ## Zone algebra -/

namespace Zone

theorem entry (h : Zone s y l u) (i j) : Zone s y l (fun X => u X i j) where
  within X hn := h.within X fun he => hn (congrArg (fun a => a i j) he)
  ratio x t hx _ ha hs := arc_matrix_iff.mp (h.ratio x t hx ha hs) i j

theorem matrix (h : ∀ i j, Zone s y l (fun X => u X i j)) : Zone s y l u where
  within X hn := by
    rw [Ne, ← Matrix.ext_iff] at hn
    push Not at hn
    obtain ⟨i, j, hne⟩ := hn
    exact (h i j).within X hne
  ratio x t hx _ ha hs := arc_matrix_iff.mpr fun i j => (h i j).ratio x t hx ha hs

theorem syn {A : Type} [Zero A] [Arcs A] {w : K4 → A} (h : Zone s y l w) (e : l.Syn m) :
    Zone s y m w where
  within := by
    have : l.q = m.q := congrArg Prod.snd e.1
    rw [← this]; exact h.within
  ratio := h.ratio

theorem const (z : KC) : Zone s y 0 (fun _ => z) where
  within _ _ := by simp [Label.q]
  ratio _ _ _ := .const z

theorem zero : Zone s y l (0 : K4 → KC) where
  within _ hn := (hn rfl).elim
  ratio _ _ _ := .const 0

variable {a b : K4 → KC}

theorem add (h : Zone s y l a) (k : Zone s y l b) : Zone s y l (a + b) where
  within X hn := by
    change s.centered y a X + s.centered y b X ≠ 0 at hn
    by_cases he : s.centered y a X = 0
    · rw [he, zero_add] at hn
      exact k.within X hn
    exact h.within X he
  ratio x t hx := (h.ratio x t hx).add (k.ratio x t hx)

theorem mul (h : Zone s y l a) (k : Zone s y m b) : Zone s y (l+m) (a * b) where
  within X hn := by
    change s.centered y a X * s.centered y b X ≠ 0 at hn
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hn
    rw [show (l+m).q = l.q + m.q from rfl, add_mul]
    exact (h.within X ha).add (k.within X hb)
  ratio x t hx := (h.ratio x t hx).mul (k.ratio x t hx)

theorem smul (h : Zone s y l a) (z : KC) : Zone s y l (z • a) := by
  have := (const z).mul h
  rw [zero_add] at this
  exact this

theorem neg (h : Zone s y l a) : Zone s y l (-a) := by simpa using h.smul (-1)

end Zone

namespace Dyed

theorem syn (h : Dyed s y l u) (e : l.Syn m) : Dyed s y m u :=
  ⟨h.toWear.syn e, h.toZone.syn e⟩

theorem zero : Dyed s y l 0 :=
  ⟨.zero, .matrix fun _ _ => Zone.zero⟩

theorem add (h : Dyed s y l u) (k : Dyed s y l v) : Dyed s y l (u + v) :=
  ⟨h.toWear.add k.toWear, .matrix fun i j => (h.entry i j).add (k.entry i j)⟩

theorem smul (h : Dyed s y l u) (z : KC) : Dyed s y l (z • u) :=
  ⟨h.toWear.smul z, .matrix fun i j => (h.entry i j).smul z⟩

theorem neg (h : Dyed s y l u) : Dyed s y l (-u) := by simpa using h.smul (-1)

theorem sub (h : Dyed s y l u) (k : Dyed s y l v) : Dyed s y l (u - v) :=
  sub_eq_add_neg u v ▸ h.add k.neg

end Dyed

theorem Tint.dyed (h : Tint s y l u) : Dyed s y l u :=
  ⟨h.toWear, ⟨fun _ _ => by simp [h.q], h.ratio⟩⟩

/-! ## With hard solvers -/

/-- Rules in force at a calculation. -/
structure Dyer (s : Stage) (y : K) (t : Keyboard) : Prop extends Vat s y t.G, Mode.Board s t where
  stage : s.Valid
  place : Place s y
  hard : WF.HardLaws s t

namespace Dyer

section
variable [ModeTheory] [DyeTheory] [WF.HardTheory]

theorem keys (hs : s.Valid) {G} (hG : s.Timber G) (hy : Place s y) :
    Dyer s y (s.keys G) :=
  ⟨DyeTheory.keys hs hG hy, (ModeTheory.ensemble hs).keys hG,
    hs, hy, WF.HardTheory.actual hs hG⟩

theorem ideal (hs : s.Valid) (hy : Place s y) :
    Dyer s y s.ideal :=
  ⟨DyeTheory.plane hs hy, (ModeTheory.ensemble hs).ideal, hs, hy, WF.HardTheory.ideal hs s.rest⟩

end

variable {t : Keyboard} (d : Dyer s y t) {n : Note}
include d

theorem pinned (hn : s.Tuned n) :
    t.G.Pass n.lab (t.pin n) (s.hard n.lab) s.pinLoss :=
  d.hard.pinned hn.valid.voice hn

theorem pinned_syn (hn : s.Tuned n) {l} (e : n.lab.Syn l) :
    t.G.Pass l (t.pin n) (s.hard l) s.pinLoss := by
  have h : l.note n.2 = n := Prod.ext e.1.symm rfl
  rw [← h]
  exact d.hard.pinned (hn.valid.voice.syn e) (by rwa [h])

theorem dyed_pin (hn : s.Tuned n) (hp : Price 0 (n.pitch - y)) :
    Dyed s y n.lab (t.pin n) :=
  d.dip ⟨hn.audible, hp⟩ (d.pinned hn).slot (d.pinned hn).slot_light.sym

theorem solve (hl : Ticket s y l) {Y loss} (pass : t.G.Pass l Y (s.hard l) loss)
    {f} (hf : Dyed s y l f) {a} (ha : Y = 0 → a = 0) :
    let z := t.G.answer Y f a
    Dyed s y l z.1 ∧ t.G.Clean l Y f a z.1 z.2 := by
  have h := d.read hl hf
  have c := pass.solves h hf.sym ha
  exact ⟨d.dip hl (pass.maps h hf.sym ha) c.light.sym, c⟩

theorem solve_pin (hn : s.Tuned n) (hp : Price 0 (n.pitch - y))
    {f} (hf : Dyed s y n.lab f) (a) :
    let z := t.G.answer (t.pin n) f a
    Dyed s y n.lab z.1 ∧ t.G.Clean n.lab (t.pin n) f a z.1 z.2 :=
  d.solve ⟨hn.audible, hp⟩ (d.pinned hn) hf (fun e => (d.hard.pin_ne hn e).elim)

theorem dyed_X (hn : s.Tuned n) (hp : Price 0 (n.pitch - y)) :
    Dyed s y n.lab (t.X n) :=
  (d.solve_pin hn hp .zero 1).1

theorem XVar (hn : s.Tuned n) (hp : Price 0 (n.pitch - y))
    {H} (hH : Dyed s y 0 H) :
    let f := t.G.D2 H (t.X n)
    let a := t.a H (t.reed n)
    Dyed s y n.lab (t.XVar H n) ∧
      t.G.Clean n.lab (t.pin n) f a (t.XVar H n) (t.G.answer (t.pin n) f a).2 := by
  have h := d.D2 hH (d.dyed_X hn hp)
  rw [zero_add] at h
  exact d.solve_pin hn hp h _

theorem XBeat (hn : s.Tuned n) (hp : Price 0 (n.pitch - y))
    {l H} (hH : Dyed s y l H)
    (tk : Ticket s y (l+n.lab)) {loss}
    (pass : t.G.Pass (l+n.lab) 0 (s.hard (l+n.lab)) loss) :
    Dyed s y (l+n.lab) (t.XBeat H n) ∧
      t.G.Clean (l+n.lab) 0 (t.G.D2 H (t.X n)) 0 (t.XBeat H n) 0 := by
  obtain ⟨h,c⟩ := d.solve tk pass (d.D2 hH (d.dyed_X hn hp)) (fun _ => rfl)
  rw [c.noSlot rfl] at c
  exact ⟨h,c⟩

end Dyer

namespace Ticket

theorem place (h : Ticket s y l) : Place s y := by
  have p : 0 ≤ s.pitchR := by
    have := s.weight_pos
    unfold Params.pitchR Params.ny Params.fy Params.β Params.v
    positivity
  have := h.pitch.sub (h.near.mono (neg_nonpos.mpr p))
  rw [sub_sub_cancel] at this
  exact this

theorem syn (h : Ticket s y l) (e : l.Syn m) : Ticket s y m := by
  have p : l.pitch = m.pitch := by unfold Label.pitch Label.b Label.q; rw [e.1]
  have q : l.q = m.q := congrArg Prod.snd e.1
  exact ⟨⟨q ▸ h.top, q ▸ h.low, p ▸ h.pitch⟩, p ▸ h.near⟩

theorem neg (h : Ticket s y l) : Ticket s y (-l) := by
  have p : (-l).pitch = l.pitch := by simp [Label.pitch, Label.q, Label.b]
  exact ⟨⟨h.top.neg, h.low.neg, p.symm ▸ h.pitch⟩, p.symm ▸ h.near⟩

end Ticket

theorem gap_syn {g} (h : s.Gap l g) (e : l.Syn m) : s.Gap m g := by
  intro i hi hp
  have : m.note i = l.note i := Prod.ext e.1.symm rfl
  rw [this]
  exact h i (hi.syn e.symm) hp

theorem gap_neg {g} (h : s.Gap l g) : s.Gap (-l) g := by
  intro i hi hp
  have := hi.opp
  rw [neg_neg] at this
  have ha := (h i.opp this hp).neg
  rw [← Plane.Λ_opp] at ha
  have e : (-l).note i = (l.note i.opp).opp := Prod.ext rfl (Voice.opp_opp i).symm
  rw [e]
  exact ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
