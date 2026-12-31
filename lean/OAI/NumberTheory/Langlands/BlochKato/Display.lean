module

public import OAI.NumberTheory.Langlands.MarkerLaws
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
import OAI.NumberTheory.Langlands.Port.Laws

/-!
# Displaying a static rack in the constant marker space

Mount pass-through.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open GaloisReciprocity ArithmeticIntersections Packet Mark

variable {R : Arith} {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
  {A B : Alphabet} {S : Static}

/-- A valid mounting with the register family as parameter. -/
structure Mounting (S : Static) (r : Regs finiteKit.groupoid R) where
  showCut (A : Alphabet) : RankHom (S.Cut A) (r.bundle A).Cut
  scale (A : Alphabet) : (showCut A).scale = 1
  clear {A : Alphabet} (x : S.Cut A) : (r.bundle A).Clear (showCut A x)
  push {A B : Alphabet} (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x) : showCut B (S.push p x) = r.pass p (showCut A x)

namespace Mounting

def ofValid {u : Mount S R} (h : u.Valid) : Mounting S u.r where
  showCut := h.hom
  scale := h.hom_scale
  clear := h.clear
  push := h.push

variable (U : Mounting S r)

private theorem push_via {p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B} {k : BPort (r.bundle A) (r.bundle B)}
    (e : p.bind r.bus = k) (x : S.Cut A) :
    U.showCut B (S.push p x) = k.cut (U.showCut A x) := by
  rw [U.push, Regs.pass, e]
  exact (k.arrayPP_one _).symm.trans (k.arrayPP_cut _)

theorem show_gate (f : A.Gate B) (x : S.Cut A) :
    U.showCut B (S.push f.port x) = (Port.ofIso (r.bGate f)).cut (U.showCut A x) := by
  apply U.push_via
  rw [Port.bind_gate]; rfl

theorem show_left (B : Alphabet) (x : S.Cut A) :
    U.showCut _ (S.push (.left A B) x) = (r.bLeft A B).cut (U.showCut A x) := by
  apply U.push_via
  rw [Port.bind_left, Regs.bLeft, Port.inl_ofIso]; rfl

theorem show_right (A : Alphabet) (x : S.Cut B) :
    U.showCut _ (S.push (.right A B) x) = (r.bRight A B).cut (U.showCut B x) := by
  apply U.push_via
  rw [Port.bind_right, Regs.bRight, Port.inr, Port.trans_mk_ofIso]; rfl

end Mounting

namespace MarkerBridge

variable [R.Ambient] (m : MarkerBridge r M) (U : Mounting S r)
  {g : M.space.Gauge} (hg : M.Realizes g)

local notation "K" => M.space.const (singleton g)

/-- Display the static cuts on placed registers, in the fresh space. -/
def display (p : Place A) : RankHom (S.Cut A) ((K).space.pred Mat.one) where
  toFun x := (K).ofMem (m.putCut p (U.showCut A x)) (by
    rintro g' (rfl : g' = g)
    exact m.clear hg p (U.clear x))
  map_top' := by
    apply (K).emb.injective
    rw [(K).emb_ofMem, (K).emb.toHom.app_top, map_top, m.putCut_top]
  map_bot' := by
    apply (K).emb.injective
    rw [(K).emb_ofMem, (K).emb.toHom.app_bot, map_bot, m.putCut_bot]
  map_sup' x y := by
    apply (K).emb.injective
    simp only [(K).emb.toHom.app_sup, (K).emb_ofMem, map_sup, m.putCut_sup]
  map_inf' x y := by
    apply (K).emb.injective
    simp only [(K).emb.toHom.app_inf, (K).emb_ofMem, map_inf, m.putCut_inf]
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by
    rw [one_mul]
    change M.space.len (m.putCut p (U.showCut A x)) = _
    rw [m.len_putCut]
    change rk (U.showCut A x) = _
    rw [RankHom.rk_apply, U.scale]
    rw [one_mul]

@[simp] theorem display_scale (p : Place A) : (m.display U hg p).scale = 1 := rfl

theorem emb_display (p : Place A) (x : S.Cut A) :
    (K).emb (m.display U hg p x) = m.putCut p (U.showCut A x) := rfl

theorem display_left (p : Place A) (q : Place B) (d) (x : S.Cut A) :
    m.display U hg (p.times q d) (S.push (.left A B) x) = m.display U hg p x := by
  apply (K).emb.injective
  rw [emb_display, emb_display, U.show_left, m.putCut_left]

theorem display_right (p : Place A) (q : Place B) (d) (x : S.Cut B) :
    m.display U hg (p.times q d) (S.push (.right A B) x) = m.display U hg q x := by
  apply (K).emb.injective
  rw [emb_display, emb_display, U.show_right, m.putCut_right]

theorem display_relabel (p : Place A) (f : A.Gate B) (x : S.Cut A) :
    m.display U hg (p.relabel f) (S.push f.port x) = m.display U hg p x := by
  apply (K).emb.injective
  rw [emb_display, emb_display, U.show_gate, m.putCut_relabel]

theorem act_display {p q : Place A} {c} (hc : p.Sends q c) (x : S.Cut A) :
    (m.constActuator g hg).act c (m.display U hg p x) = m.display U hg q x := by
  apply (K).emb.injective
  rw [m.emb_act_constActuator, emb_display, emb_display, m.act_putCut hc]

theorem gate_display (p : Place A) (f : A.Gate A) (x : S.Cut A) :
    (m.constActuator g hg).act (p.gate f.toEquiv) (m.display U hg p x) =
      m.display U hg p (S.push f.port x) := by
  apply (K).emb.injective
  rw [m.emb_act_constActuator, emb_display, emb_display, U.show_gate, m.act_putCut_gate]

theorem smul_display (g' : Sym) (p : Place A) (x : S.Cut A) :
    g' • m.display U hg p x = m.display U hg (g' • p) x := by
  apply (K).emb.injective
  rw [(K).emb.app_smul, emb_display, emb_display, m.smul_putCut]

end MarkerBridge
end OAI.NumberTheory.Langlands.BlochKato
