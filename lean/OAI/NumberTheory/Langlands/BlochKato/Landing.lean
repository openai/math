module

public import OAI.NumberTheory.Langlands.MarkerBasic
import OAI.NumberTheory.Langlands.PortLen
import OAI.NumberTheory.Langlands.Port.Laws

/-!
# Landing registers
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Mark ArithmeticIntersections Packet
open scoped Ac Pointwise

variable {R : Arith} {W : Wires R} {M : Mega W}
  {r : Regs finiteKit.groupoid R}
  {A B : Lab finiteKit} {X Y : Word}

namespace BlochKato

variable {a : Mat}

namespace RawMarker

variable (m : RawMarker r W) (v : M.Valid)
include v

private theorem land_eq (p : Place A) (e : X.Placement) (f : Y.Placement) (he hf) :
    ((m.raw p e he).map M.m.bundleT).trans (M.land e) =
      ((m.raw p f hf).map M.m.bundleT).trans (M.land f) := by
  obtain ⟨Z,g,k,l,rfl,rfl⟩ := e.amalg f
  rw [v.land_pull, v.land_pull, ← Port.trans_assoc, ← Port.map_trans, m.raw_pull,
    ← Port.trans_assoc, ← Port.map_trans, m.raw_pull]

private theorem put_eq (p : Place A) (e : X.Placement) (f : Y.Placement) (he hf)
    (x : (r.bundle A).arrayPP.pred a) :
    M.put e ((m.raw p e he).arrayPP x) = M.put f ((m.raw p f hf).arrayPP x) := by
  obtain ⟨Z,g,k,l,rfl,rfl⟩ := e.amalg f
  rw [← v.put_port, ← v.put_port, ← Port.arrayPP_trans, ← Port.arrayPP_trans,
    m.raw_pull, m.raw_pull]

theorem exists_landing : ∃ l : MarkerLanding r M, l.toRawMarker = m := by
  choose X e h using fun {A : Lab finiteKit} (p : Place A) =>
    Word.Placement.exists_cover _ p.finite
  exact ⟨{
    toRawMarker := m
    valid := v
    land p := ((m.raw p (e p) (h p)).map M.m.bundleT).trans (M.land (e p))
    put p := (M.put (e p)).comp (m.raw p (e p) (h p)).arrayPP
    land_raw _ := fun _ _ => land_eq m v ..
    put_raw p := fun {_} e' h' {_} x => put_eq m v p e' (e p) h' (h p) x
  }, rfl⟩

end RawMarker

namespace MarkerLanding

variable (m : MarkerLanding r M)

theorem rep_put (p : Place A) (x : (r.bundle A).arrayPP.pred a) :
    M.rep (m.put p x) = (m.land p).arrayPP (M.m.arrayPP _ x) := by
  obtain ⟨X,e,h⟩ := Word.Placement.exists_cover _ p.finite
  erw [← m.put_raw p e h, m.valid.rep_put, M.m.arrayPP_port, ← Port.arrayPP_trans, m.land_raw]

theorem len_put (p : Place A) (x : (r.bundle A).arrayPP.pred a) :
    M.space.len (m.put p x) = (r.bundle A).arrayRank x := by
  obtain ⟨X,e,h⟩ := Word.Placement.exists_cover _ p.finite
  rw [← m.put_raw p e h, m.valid.len_put]
  have z := (m.raw p e h).arrayLen_arrayPP (W.pos_obj X) x
  change _ / (W.obj X).rank = _ / (r.bundle A).rank at z
  rwa [m.valid.rank_obj,r.rank_bundle,div_one,div_one] at z

theorem land_relabel (p : Place A) (f : A.Gate B) :
    ((Port.ofIso (r.bGate f)).map M.m.bundleT).trans (m.land (p.relabel f)) = m.land p := by
  obtain ⟨X,e,h⟩ := Word.Placement.exists_cover _ p.finite
  erw [← m.land_raw (p.relabel f) e h, ← Port.trans_assoc, ← Port.map_trans, m.raw_relabel, m.land_raw]

theorem put_trans {p : Place A} {q : Place B} {f : BPort (r.bundle A) (r.bundle B)}
    (hf : (f.map M.m.bundleT).trans (m.land q) = m.land p)
    (x : (r.bundle A).arrayPP.pred a) :
    m.put q (f.arrayPP x) = m.put p x := by
  apply m.valid.rep_injective
  erw [m.rep_put, m.rep_put, M.m.arrayPP_port, ← Port.arrayPP_trans, hf]

theorem put_relabel (p : Place A) (f : A.Gate B) (x : (r.bundle A).arrayPP.pred a) :
    m.put (p.relabel f) ((Port.ofIso (r.bGate f)).arrayPP x) = m.put p x :=
  m.put_trans (m.land_relabel p f) x

theorem put_le_put (p : Place A) {x y : (r.bundle A).arrayPP.pred a} :
    m.put p x ≤ m.put p y ↔ x ≤ y := by
  rw [← inf_eq_left, ← RawPP.Hom.app_inf, ← inf_eq_left (a := x)]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra hn
  have h := (r.bundle A).arrayRank_strict (lt_of_le_of_ne inf_le_left hn)
  rw [← m.len_put p, e, m.len_put] at h
  exact lt_irrefl _ h

theorem put_injective (p : Place A) :
    Function.Injective ((m.put p).app (X := a)) :=
  fun _ _ e => le_antisymm ((m.put_le_put p).mp e.le) ((m.put_le_put p).mp e.ge)

section
variable (p : Place A) (x y : (r.bundle A).Cut)

@[simp] theorem putCut_top : m.putCut p ⊤ = ⊤ :=
  (m.put p).app_top (X := Mat.one)

@[simp] theorem putCut_bot : m.putCut p ⊥ = ⊥ :=
  (m.put p).app_bot (X := Mat.one)

theorem putCut_sup : m.putCut p (x ⊔ y) = m.putCut p x ⊔ m.putCut p y :=
  (m.put p).app_sup (X := Mat.one) x y

theorem putCut_inf : m.putCut p (x ⊓ y) = m.putCut p x ⊓ m.putCut p y :=
  (m.put p).app_inf (X := Mat.one) x y

theorem putCut_le_putCut : m.putCut p x ≤ m.putCut p y ↔ x ≤ y :=
  m.put_le_put (a := Mat.one) p

theorem putCut_injective : Function.Injective (m.putCut p) :=
  m.put_injective (a := Mat.one) p

theorem repCut_putCut : M.repCut (m.putCut p x) = (m.land p).cut (M.m.g.sub x) := by
  refine (m.rep_put (a := Mat.one) p x).trans ?_
  erw [Port.arrayPP_cut, M.m.arrayPP_one]
  rfl

theorem len_putCut : M.space.len (m.putCut p x) = R.rank x.obj :=
  m.len_put (a := Mat.one) p x

end

theorem putCut_raw (p : Place A) (e : X.Placement) (h) (x : (r.bundle A).Cut) :
    M.putCut e ((m.raw p e h).cut x) = m.putCut p x := by
  erw [← Port.arrayPP_cut]
  exact m.put_raw p e h _

theorem putCut_trans {p : Place A} {q : Place B} {f : BPort (r.bundle A) (r.bundle B)}
    (hf : (f.map M.m.bundleT).trans (m.land q) = m.land p) (x : (r.bundle A).Cut) :
    m.putCut q (f.cut x) = m.putCut p x := by
  erw [← Port.arrayPP_cut]
  exact m.put_trans hf _

theorem putCut_relabel (p : Place A) (f : A.Gate B) (x : (r.bundle A).Cut) :
    m.putCut (p.relabel f) ((Port.ofIso (r.bGate f)).cut x) = m.putCut p x :=
  m.putCut_trans (m.land_relabel p f) x

end MarkerLanding

/-! ## Action on landed registers -/

namespace MarkerBridge

variable (m : MarkerBridge r M)

theorem repCut_act (c) (x : M.space.pred Mat.one) :
    M.repCut (m.actuator.act c x) = (Port.ofIso (m.gate c)).cut (M.repCut x) :=
  (m.rep_act c x).trans ((Port.ofIso _).arrayPP_cut _)

theorem act_put {p q : Place A} {c} (h : p.Sends q c)
    (x : (r.bundle A).arrayPP.pred a) :
    m.actuator.act c (m.put p x) = m.put q x := by
  apply m.valid.rep_injective
  rw [m.rep_act, m.rep_put, m.rep_put, ← Port.arrayPP_trans, m.gate_sends h]

theorem act_put_gate (p : Place A) (f : A.Gate A) (x : (r.bundle A).arrayPP.pred a) :
    m.actuator.act (p.gate f.toEquiv) (m.put p x) =
      m.put p ((Port.ofIso (r.bGate f)).arrayPP x) := by
  nth_rw 1 [← m.put_relabel p f]
  apply m.act_put
  refine ⟨p.read_gate _, ?_⟩
  intro y z
  have h := (p.moves_gate f.toEquiv).off
  exact ⟨fun e => (h y).symm.trans (e.trans (h z)),
    fun e => (h y).trans (e.trans (h z).symm)⟩

theorem act_putCut {p q : Place A} {c} (h : p.Sends q c) (x : (r.bundle A).Cut) :
    m.actuator.act c (m.putCut p x) = m.putCut q x :=
  m.act_put h _

theorem act_putCut_gate (p : Place A) (f : A.Gate A) (x : (r.bundle A).Cut) :
    m.actuator.act (p.gate f.toEquiv) (m.putCut p x) =
      m.putCut p ((Port.ofIso (r.bGate f)).cut x) := by
  erw [← Port.arrayPP_cut]
  exact m.act_put_gate p f _

end MarkerBridge
end BlochKato
end OAI.NumberTheory.Langlands
