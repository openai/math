module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros

/-!
# Columns and projection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W : WX C}

/-- Source: bare wire. -/
def wire (W : WX C) [Airy W] : Sheet W :=
  .ofForest [] ⟨[],0,.nil⟩

abbrev plus {I} (Y : Primary) (i : I) (c : ℝ) : Wrd I :=
  WW.atom (.plus Y) (i,c)

namespace Sheet

variable (p : Sheet W) (i : W.I) (t : W.T) (c : ℝ)
  {Y Z : Primary} (f : Y.obj ⟶ Z.obj)

def mapPlus :
    p.sec t (plus Y i c) ⟶ p.sec t (plus Z i c) :=
  p.read t fun s => readCoeff s.sense _ _ _ f.matrix

include p in
lemma has_plus_bare :
    W.station.Has [] 0 (fun _ => coeffOp (plus Y i c) (plus Z i c) f.matrix) :=
  (Station.Basic.geo (WW.atom (.plus Y) ()) (WW.atom (.plus Z) ())
    i (.const W.b.u c) f.geo (p.solid _).valid (p.solid _).valid).has

lemma has_plus : p.Has 0 (coeffOp (plus Y i c) (plus Z i c) f.matrix) :=
  (p.has_plus_bare i c f).qslot (p.solid _) (p.solid _)

lemma lift_mapPlus :
    (p.rig t (plus Y i c)).Lift (p.rig t (plus Z i c)) (p.mapPlus i t c f) :=
  lift_read (p.has_plus i c f) _

end Sheet

namespace Msg

variable (m : Msg)


section Ops

variable (p : Sheet W) (i : W.I) (t : W.T) (c : ℝ)

def tx (d : ℕ) :
    p.sec t 1 ⟶ p.sec t (m.word i c) :=
  p.read t fun s => m.send s.sense _ i c d

abbrev ToUnit.π {m : Msg} (a : m.ToUnit) (p : Sheet W) (i : W.I) (t : W.T) (c : ℝ) :
    p.sec t (m.word i c) ⟶ p.sec t (lamp i c) :=
  p.mapPlus i t c a.projection

def cut (b : ℝ) :
    p.sec t (m.word i c) ⟶ p.sec t (m.word i b) :=
  p.read t fun s => readCoeff s.sense _ _ _ m.cutMatrix

lemma has_cut {b} (l : c ≤ b) : p.Has 0 (m.cutOp i c b) :=
  (Station.Ports.cutoff (.plus m.A) i (fun _ => c) (fun _ => b)
    (fun _ => l) (p.solid _).valid (p.solid _).valid).has.qslot (p.solid _) (p.solid _)

lemma has_bulb (d) : p.Has 0 (bulbOp i c d) :=
  (Station.Basic.geo (1 : WW Unit) (WW.atom (.plus beacon) ())
    i (.const W.b.u c)
    (Coeff.Hom.geo ⟨bulbMatrix d, fun _ _ =>
      (Matrix.one_mul _).trans (Matrix.mul_one _).symm⟩)
    (p.solid _).valid (p.solid _).valid).has.qslot (p.solid _) (p.solid _)

@[simp] lemma cut_self : m.cut p i t c c = 𝟙 _ := by
  funext s
  have e : readCoeff s.sense (p.page s).ps (m.word i c) (m.word i c) m.cutMatrix = 𝟙 _ := by
    apply Visible.eq (bare_accurate _)
      (Visible.coeff (m.cutAvail i le_rfl) (.inl rfl)) .id
    intro g _
    exact Matrix.castInt_one _
  exact (congrArg ((p.page s).read _) e).trans (Page.read_id ..)

lemma lift_cut {b} (l : c ≤ b) : (p.rig t (m.word i c)).Lift (p.rig t (m.word i b))
    (m.cut p i t c b) :=
  Sheet.lift_read (m.has_cut p i c l) _

lemma ToUnit.lift_π {m : Msg} (a : m.ToUnit) (p : Sheet W) (i : W.I) (t : W.T) (c : ℝ) :
    (p.rig t (m.word i c)).Lift (p.rig t (lamp i c)) (a.π p i t c) :=
  p.lift_mapPlus i t c _

/-- Sheet tuned to the pin i of width s. -/
abbrev DialsAll (s : Cut ℝ) :=
  ∀ w : W.Probe, m.Dials w.sense (p.page w).ps i s

variable {m p i c} {d : ℕ} {s : Cut ℝ}

@[reassoc]
lemma tx_cut (l : m.DialsAll p i s) (g : m.Loaded s c d)
    {b} (h : c ≤ b) :
    m.tx p i t c d ≫ m.cut p i t c b = m.tx p i t b d :=
  funext fun w => (Page.read_read ..).trans (congrArg _ (send_cut g (l w) h))

lemma ToUnit.txπ (a : m.ToUnit) (t : W.T) (l : m.DialsAll p i s) (g : m.Loaded s c d) :
    (p.rig t 1).Lift (p.rig t (lamp i c)) (m.tx p i t c d ≫ a.π p i t c) :=
  (Sheet.lift_read (has_bulb p i c d) t).congr (funext fun w =>
    ((Page.read_read ..).trans (congrArg _ (a.send_π g (l w)))).symm)

variable {q r : Sheet W}

@[reassoc]
lemma tx_edge (l : m.DialsAll p i s) (g : m.Loaded s c d) (e : p.Edge q) :
    m.tx p i t c d ≫ (e.turn t).hom _ = (e.turn t).hom 1 ≫ m.tx q i t c d :=
  funext fun w => ((e.sense w).turn_read _ (res_send g (l w) (e w))).symm

variable {t} {u : W.T}

@[reassoc]
lemma tx_turn (l : m.DialsAll p i s) (k : m.DialsAll q i s)
    (g : m.Loaded s c d) (h : p.Turn t q u) :
    m.tx p i t c d ≫ h.hom _ = h.hom 1 ≫ m.tx q i u c d := by
  funext w
  let v : Page w.sense := ⟨(m.key i s).scuts w.p⟩
  have dials : m.Dials w.sense v.ps i s := w.sense.restr_self _
  exact ((h.sense w).hom_read (r := v) (l w) (k w)
    (res_send g dials _) (res_send g dials _)).symm

end Ops

variable [Airy W]

lemma base (p : Sheet W) : (wire W).Edge p := W.station.restr_nil

abbrev line (i : W.I) (s : Cut ℝ) : Sheet W :=
  .ofForest _ (m.forest W i s)

lemma dials_line (i : W.I) (s : Cut ℝ) : m.DialsAll (m.line i s) i s := by
  intro w
  have : ((m.line i s).page w).ps = _ := m.scuts_pin W i s w
  rw [this]
  exact w.sense.restr_self _

def fax (i : W.I) (s : Cut ℝ) (t : W.T) (c : ℝ) (d : ℕ) :=
  ((base (m.line i s)).turn t).hom 1 ≫ m.tx (m.line i s) i t c d

lemma dialsAll_iff (p : Sheet W) (i : W.I) (s : Cut ℝ) :
    m.DialsAll p i s ↔ (m.line i s).Edge p := by
  refine ⟨fun h w => ?_, fun h w => (m.dials_line i s w).trans (h w)⟩
  have : w.cuts W.dial (m.line i s).ps = _ := m.scuts_pin W i s w
  rw [this]
  exact h w

end Msg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
