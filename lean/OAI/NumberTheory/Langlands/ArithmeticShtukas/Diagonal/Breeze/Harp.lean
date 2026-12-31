module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Fan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.RelayDance

/-!
# A harp: given the passive readings and their horizontal compatibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open Filter
open scoped Ac Topology

variable [Wires.ExtensionKit.{0,0}]
variable [GenericKit.{0}]
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S} {M : PackOn B K}
  {P Q : WireSys K} {G H : Stock K.op S}
variable [Serre.Available.{0}] [Brew]
variable (b : Breeze M P)

open WireSys Amplifier

structure StringData (inc : Q.Emb P) {d : ℝ} (hd : 0 < d) where
  D : WireSys K
  u : WireSys.UL b.U (fun i => (b.site i).sys hd) D
  σ : P.Spec D
  e : Q.Emb D
  read {X} (p : P.pred X) : σ.sp p = u.cls (fun i => (b.site i).view d p)
  comm {X} (p : Q.pred X) : σ.sp (inc p) = e p

def breezeHop : S.Hom b.field.S :=
  hopUL (fun i => (b.site i).lamp.hop) b.U

def Harp (inc : Q.Emb P) := ∀ {d : ℝ} (hd : 0 < d), StringData b inc hd

variable {b} {inc : Q.Emb P} {d : ℝ}

namespace StringData

variable {hd : 0 < d} (s : StringData b inc hd)

def chord : s.D.op.Amplifier M.op (b.port hd).sys :=
  relay (opUL s.u) (b.lounge hd) (fun i => fan (b.site i) hd)

theorem chordDance : s.chord.Dances b.breezeHop (b.bus hd) :=
  relayDance (opUL s.u) (b.lounge hd) (fun i => fan (b.site i) hd)
    (fun i => (b.site i).lamp.hop) _ (b.lounge_move hd)
    (fun i => fanDance (b.site i) hd)

end StringData

variable (g : Console M.op P.op G) (h : Console M.op Q.op H)
variable (k : Harp b inc)

def air : b.Air G H where
  sp hd := g.full.liftSpec (k hd).chord (k hd).σ.op
  hor hd := h.full.liftEmb (k hd).chord (k hd).e.op

theorem air_cut (hd : 0 < d) {X} (p : Sb (G.F X)) :
    (air g h k).cut d p =
      (g.full.liftSpec (k hd).chord (k hd).σ.op).sp p :=
  (air g h k).cut_eq hd p

theorem horizontal (r : P.Spec Q) (hd : 0 < d) {X} (p : Sb (H.F X)) :
    ((air g h k).hor hd).sb p =
      (air g h k).cut d ((g.tie h r.op inc.op).inc.sb p) := by
  rw [air_cut g h k hd]
  change h.full.liftEmb _ _ p =
    (g.full.liftSpec _ _).sp (h.full.liftEmb g.amp inc.op p)
  obtain ⟨c, a, rfl⟩ := h.full p
  rw [liftEmb_close, liftEmb_close, liftSpec_close]
  apply congrArg
  exact ((k hd).comm a).symm

theorem air_move (m) : (air g h k).Move m (b.breezeHop.move m) := by
  intro d X p
  by_cases hd : 0 < d
  · rw [air_cut g h k hd, air_cut g h k hd]
    exact liftSpec_move g.full (k hd).σ.op g.dances (k hd).chordDance m p
  · rw [Weather.cut, dite_eq_right hd, Weather.cut, dite_eq_right hd, Wires.Running.moveSb_bot]

theorem air_support (a) : (air g h k).Supports a (b.breezeHop.region a) := by
  intro d X p hp
  by_cases hd : 0 < d
  · rw [air_cut g h k hd]
    exact liftSpec_support g.full (k hd).σ.op g.dances (k hd).chordDance hp
  · rw [Weather.cut, dite_eq_right hd]
    intro m n _
    rw [Wires.Running.moveSb_bot, Wires.Running.moveSb_bot]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
