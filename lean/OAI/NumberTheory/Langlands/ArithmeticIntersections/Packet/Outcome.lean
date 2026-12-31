module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stations.Schedule
public import OAI.NumberTheory.Langlands.Port.PortPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.RankPP.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height

/-!
# The outcome of arithmetic stabilization

Packet space, gauge height, equitable placement maps on all words, measured
windows for all schedules. Heights agree exactly (also on infinite-height cuts).

Existence API in `OutcomeAPI`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped ENNReal

variable {R : Arith}

/-- Output of arithmetic stabilization. -/
structure Outcome (S : Wires R) where
  space : Space
  gauge : space.Gauge
  put {X : Word} : X.Placement → (S.obj X).arrayPP.Hom space
  put_port {X Y : Word} (u : X.Ar Y) (e : Y.Placement) {a} (p : (S.obj X).arrayPP.pred a) :
    put e ((S.port u).arrayPP p) = put (e.pull u) p
  smul_put {X : Word} (g : Sym) (e : X.Placement) {a} (p : (S.obj X).arrayPP.pred a) :
    g • (put e p) = put (g • e) p
  len_put {X : Word} (e : X.Placement) {a} (p : (S.obj X).arrayPP.pred a) :
    space.len (put e p) = (S.obj X).arrayLen p

  gauge_put {X : Word} (e : X.Placement) {a} (p : (S.obj X).arrayPP.pred a) :
    gauge (put e p) = ((S.obj X).array a).height p / ENNReal.ofReal (S.obj X).rank
  dense {a} (p : space.pred a) :
    ∀ ε > 0, ∃ (X : Word) (e : X.Placement) (q : (S.obj X).arrayPP.pred a),
      dist p (put e q) < ε
  recover {a} (p : space.pred a) :
    ∀ ε > 0, ∀ c > gauge p,
      ∃ (X : Word) (e : X.Placement) (q : (S.obj X).arrayPP.pred a),
        dist p (put e q) < ε ∧ gauge (put e q) < c
  band {ι : Type} {D : Stations R ι} : D.Schedule → ℝ → space.Window
  scale_band {ι} {D : Stations R ι} (f : D.Schedule) (d : ℝ) :
    (band f d).scale = f.fee * max d 0
  gap_put {ι} {D : Stations R ι} (f : D.Schedule) (d : ℝ)
      {X : Word} (e : X.Placement) {a} (p q : (S.obj X).arrayPP.pred a) :
    (band f d).gap (put e p) (put e q) =
      f.gap d ((S.obj X).array a) p q / (S.obj X).rank
  rect {ι} {D : Stations R ι} (f : D.Schedule) (d : ℝ) : (band f d).Rect
  depth {ι} {D : Stations R ι} (f : D.Schedule) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (band f a).Depth (band f b) (band f (a + b))

  complete {ι} {D : Stations R ι} (f : D.Schedule) (d : ℝ) : (band f d).dst.Complete
  pays {ι} {D : Stations R ι} {κ : Type} [Fintype κ] (f : κ → D.Schedule) (d : κ → ℝ)
      (h : Pairwise fun i j => (f i).Apart (f j)) :
    gauge.Pays (fun _ => 1) (fun i => band (f i) (d i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
