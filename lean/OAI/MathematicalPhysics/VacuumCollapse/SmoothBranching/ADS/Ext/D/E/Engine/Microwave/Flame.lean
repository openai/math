module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Blink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandCadence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Star reserve and its request space
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Place Aurora

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-- Family of launch programs for setting an angular jet (F D7,
ADS `dann`): a standing array, and a linear marker. -/
structure Flame (a : Atlas b) where
  blank (d : Date b.page) (i : Part) : Kick a
  tick (d : Date b.page) : AXJet b.page →ₗ[KC] Kick a

/-- Activated launches. -/
def Flame.act {a : Atlas b} (s : Flame a) (d : Date b.page) (F : AXJet b.page)
    (i : Part) : Kick a :=
  if i = dims.mark then s.tick d F else s.blank d i

structure AXJet.Ready (a : Atlas b) (F : AXJet b.page) (d : Date b.page)
    (t : ℝ) : Prop extends F.Valid a d (Widths.day b t) where
  ap {v p} : F v p ≠ 0 → Age.Ap b (d.val + 0.75) (p 3)

namespace Text.Valid

variable {F G : Text} {w w' : Widths}

theorem zero : Text.Valid b 0 w where
  lift := .const _
  deck _ _ _ _ := rfl
  hol _ _ := Hol.const _

theorem add (h : F.Valid b w) (g : G.Valid b w) : Text.Valid b (F+G) w where
  lift := h.lift.add g.lift
  deck t z _ _ := congrArg₂ (· + ·) (h.deck t z ..) (g.deck t z ..)
  hol v p := (h.hol v p).add (g.hol v p)

theorem neg (h : F.Valid b w) : Text.Valid b (-F) w where
  lift := h.lift.neg
  deck t z _ _ := congrArg Neg.neg (h.deck t z ..)
  hol v p := (h.hol v p).neg

theorem sub (h : F.Valid b w) (g : G.Valid b w) : Text.Valid b (F-G) w :=
  sub_eq_add_neg F G ▸ h.add g.neg

theorem widens (h : F.Valid b w) (d : w.Widens w') : F.Valid b w' where
  lift := h.lift
  deck := h.deck
  hol v p := (h.hol v p).mono (fun z hz => ⟨High.mono hz.1 d.pass, fun i =>
    (hz.2 i).mono (by
      fin_cases i
      · exact d.time
      · exact d.time
      · exact add_le_add_right d.x _
      · exact add_le_add_right d.x _)⟩)

end Text.Valid

namespace AXJet

variable {a : Atlas b} {F G : AXJet b.page} {d : Date b.page}

namespace Valid

variable {w w' : Widths}

theorem zero : Valid a 0 d w where
  page _ := Text.Valid.zero
  real _ _ _ := KC.zero_im
  period _ _ _ := rfl
  mean _ _ _ := integralZ_zero _
  band ne := (ne rfl).elim

theorem add (h : Valid a F d w) (g : Valid a G d w) : Valid a (F+G) d w where
  page i := (h.page i).add (g.page i)
  real _ _ _ := by simp only [Pi.add_apply, KC.add_im, h.real, g.real, add_zero]
  period y v p := congrArg₂ (· + ·) (h.period y v p) (g.period y v p)
  mean i v p := by
    simp only [zmean, Pi.add_apply, integralZ_add]
    exact (congrArg₂ (· + ·) (h.mean i v p) (g.mean i v p)).trans (add_zero _)
  band {v p} ne := by
    by_cases e : F v p = 0
    · exact g.band (by simpa [e] using ne)
    exact h.band e

theorem neg (h : Valid a F d w) : Valid a (-F) d w where
  page i := (h.page i).neg
  real _ _ _ := by simp only [Pi.neg_apply, KC.neg_im, h.real, neg_zero]
  period y v p := congrArg Neg.neg (h.period y v p)
  mean i v p := by
    simp only [zmean, Pi.neg_apply, integralZ_neg]
    exact neg_eq_zero.mpr (h.mean i v p)
  band {v p} ne := h.band (by simpa using ne)

theorem sub (h : Valid a F d w) (g : Valid a G d w) : Valid a (F-G) d w :=
  sub_eq_add_neg F G ▸ h.add g.neg

theorem widens (h : Valid a F d w) (u : w.Widens w') : Valid a F d w' :=
  { h with page := fun i => (h.page i).widens u }

end Valid

namespace Ready

variable {t t' : ℝ}

theorem zero : Ready a 0 d t :=
  ⟨.zero, fun ne => (ne rfl).elim⟩

theorem add (h : Ready a F d t) (g : Ready a G d t) : Ready a (F+G) d t where
  toValid := h.toValid.add g.toValid
  ap {v p} ne := by
    by_cases e : F v p = 0
    · exact g.ap (by simpa [e] using ne)
    exact h.ap e

theorem neg (h : Ready a F d t) : Ready a (-F) d t where
  toValid := h.toValid.neg
  ap ne := h.ap (by simpa using ne)

theorem sub (h : Ready a F d t) (g : Ready a G d t) : Ready a (F-G) d t :=
  sub_eq_add_neg F G ▸ h.add g.neg

theorem widens (h : Ready a F d t) (hf : 0 < b.f) (le : t ≤ t') : Ready a F d t' :=
  ⟨h.toValid.widens
    ⟨(dayX_strict hf).monotone le, (dayT_strict hf).monotone le,
      (dayT_strict hf).monotone le, id⟩, h.ap⟩

end Ready

theorem Valid.smul {w} (h : Valid a F d w) (r : K) : Valid a (r • F) d w where
  page i := {
    lift := (LiftsOn.const r).smul (h.page i).lift
    deck t z v p := congrArg (r • ·) ((h.page i).deck t z v p)
    hol v p := (Hol.const r).smul ((h.page i).hol v p) }
  real _ _ _ := by simp only [Pi.smul_apply, KC.smul_im, h.real, mul_zero]
  period y v p := congrArg (r • ·) (h.period y v p)
  mean i v p := by
    simp only [zmean, Pi.smul_apply, integralZ_smul]
    exact (congrArg (r • ·) (h.mean i v p)).trans (smul_zero _)
  band {v p} ne := h.band (v := v) (fun e => ne (by simp only [Pi.smul_apply, e, smul_zero]))

theorem Ready.smul {t} (h : Ready a F d t) (r : K) : Ready a (r • F) d t where
  toValid := h.toValid.smul _
  ap {v p} ne := h.ap (v := v) (fun e => ne (by simp only [Pi.smul_apply, e, smul_zero]))

end AXJet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
