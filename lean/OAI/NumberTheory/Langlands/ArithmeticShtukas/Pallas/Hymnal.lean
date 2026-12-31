module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearReady
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Signal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute

/-!
# Preparation via chorus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas


open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)

open Dawnfold
open scoped Ac
variable [VelocityKit.{0}]

abbrev player (d : Orchard.Index g W.T.K) :=
  W.mic d.1 d.2 g.S₀ d.2

/-- Fixed compatibilities of a crossing and observation over the whole camp year. -/
structure Commissioned (S : W.FarFleet) : Prop where
  aligns d : (S.slip d).Aligns S.tie (W.tree.turn d)
  lags d k : (W.player d).r.Lags 1 (fun _ : Unit => k) ((S.slip d).sight k)
  hot d a : (S.slip d).Hot (W.tree.scope d) a
  repeats : ∀ {Y Z} {x : W.remote.pred (Y ⊗ₒ Z)}, Slot.Swatch x → Slot.Tatted (S.tie.sp x)

/-- Geographic and lobbying laws used to prepare a commissioned fleet. -/
structure Hymnal : Prop where
  theta d h : (W.scope d h).theta = g.frob d.F
  edge {I : Type} (U : UFrame I) : g.EdgeLaw g.S₀ U.f
  rep : (W.pit g.S₀).rep 1 1
  serves : (W.pit g.S₀).YearShow W.gears (W.box g.S₀) W.f.tuner

variable {W} {S : W.FarFleet} {I : Type} {U : UFrame I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
    {m : g.setup.Maple Unit} {d : Orchard.Index g W.T.K}

namespace Hymnal

variable (H : W.Hymnal)
include H


lemma secure [HaveKinematics] (c : W.Commissioned S)
    {a : Alliance g U S.tie x.shape W.f.tuner}
    (ha : Sounds (x := x) (W.box g.S₀) m a)
    {v : Hover (W.tree.scope d) I}
    (hv : v.Navigable U x m) :
    Secure W.good a m (W.tree.turn d) (S.slip d) v where
  toSeaworthy := hv.toSeaworthy
  welcome := .mk d.1 d.2
  aligns := c.aligns d
  hot := c.hot ..
  hearing z := by
    have : Subsingleton (Eval (W.player d).C) :=
      inferInstanceAs (Subsingleton (Eval (W.tree.o d).C))
    exact ha.hears (d := W.player d) H.rep (W.has ..) d.2
      (c.aligns d) (c.lags d) hv z
  self := (H.edge U).self m v.rig

variable [W.T.unary.Complete] [W.T.unary.Independent] [HaveKinematics]

lemma sounds (S : W.FarFleet) {v : Hover (W.tree.scope d) I}
    (hv : v.Navigable U x m) :
    ∃ a : Alliance g U S.tie x.shape W.f.tuner, Sounds (x := x) (W.box g.S₀) m a :=
  Dawnfold.sounds H.serves hv.ok (hv.pressure.mono fun _ h => h.still)

lemma prepared (c : W.Commissioned S) : S.Prepared W.good W.f.tuner where
  located := ⟨fun _ => rfl,fun d => H.theta d.1 d.2⟩
  repeats := c.repeats
  edge := H.edge
  duet {I U} _ _ _ hv hv' duet := duet.shares W.scope hv hv' H.theta (H.edge U)

  guild {I U x seed} h := by
    have nav (v : LongVisit g W.T.K I) (hv : v.Swing U x) :=
      hv.navigable (W.tree.scope ⟨v.d,hv.good⟩) (H.theta v.d hv.good)
    obtain ⟨a,ha⟩ := H.sounds S (nav seed h)
    exact ⟨a,fun {_} hv => H.secure c ha (nav _ hv)⟩
  band {I U x p J} h j s := by
    have hp : p.OK := h.stable
    have nav (v : Visit g W.T.K) (hv : v ∈ p.visits)
        (hd : v.d.p ∉ g.S₀) :
        (v.hover x (W.tree.scope ⟨v.d,hd⟩) J).Navigable U x (g.maple J Unit) := by
      apply (hp.visit hv).navigable _ j (s v hv)
      intro k hk
      obtain ⟨z,hz,e⟩ := h.all k hk
      exact ⟨z,hz.vista.range.regular.pos,hz.visit hv,e⟩
    obtain ⟨a,ha⟩ := H.sounds S
      (nav p.vista.visit (List.mem_cons_self ..) hp.vista.good)
    exact ⟨a,fun {_} hv hd => H.secure c ha (nav _ hv hd)⟩

end Hymnal

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
