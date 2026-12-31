module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Lantern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Console
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow
public import OAI.NumberTheory.Langlands.Opp
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.NumberTheory.Langlands.UFrame.SpoolMap
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.Trial

/-!
# Boosting a survey from raw passive windows

Internal ABI from low clouds to active weather.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter

variable [Wires.ExtensionKit.{0,0}]
    {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
    {M : PackOn B K} {G H : Stock K.op S} {P Q : WireSys K}

namespace Weather

def bare {X} (g : Console M.op P.op G) (p : P.pred X) : Sb (G.F X.op) :=
  g.amp.base (P.toOp X p)

def reverse (R : RawPP K.op) : RawPP K where
  pred X := (R.pred X.op)ᵒᵈ
  latt := inferInstance
  bound := inferInstance
  map f := R.pre f.op
  pre f := R.map f.op

variable {E : Cloud} {F : TFun K.op E.N}
  (g : Console M.op P.op G) (w : Weather G H E F)

/-- Predictions on passive cuts (AJ). The rank reads in the opposite orientation. -/
def trace {V : K → Type} {I : Type} {X}
    (d : ℝ) (t : PPTrial V I X) (x : ∀ {Y}, V Y → P.pred Y) (a : I → ℝ) : ℝ :=
  let p : Sb (E.W.eval d (F X.op)) :=
    t.read (S := reverse (F.toAF.seq (E.W.eval d)).rankPP.toRawPP)
      (fun i => w.cut d (bare g (x i))) (fun j => Depths.D (d - a j) _)
  len E.C (E.W.eval d (F X.op)) - (len E.C).sb p

end Weather

variable [GenericKit.{0}]

/-- A survey site. -/
structure Site (M : PackOn B K) (P : WireSys K) where
  C : Ac.{0}
  [abel : Abel C]
  [tau : TauDepth C]
  [measured : Measured C]
  [complete : LengthComplete C]
  [core : LocalCore C]
  [tensor : SemTensor C]
  [tail : TailTensor C]
  [scalar : Subsingleton (Eval C)]
  V : TFun K (FB C)
  lamp : Lantern M V
  picked {X} (x : P.pred X) : Sb (gen C (V X))
  scale : ℝ
  pos : 0 < scale
  mass (X) : lamp.raw.W.rank (lamp.F X) = P.mass X

namespace Site

attribute [instance] abel tau measured complete core tensor tail scalar

variable (s : Site M P)

def view (d : ℝ) {X} (p : P.pred X) : Sb (win (s.scale*d) (s.V X)) :=
  genRed _ (s.picked p)

def val {V : K → Type} {I : Type} {X}
    (d : ℝ) (t : PPTrial V I X) (x : ∀ {Y}, V Y → P.pred Y) (a : I → ℝ) : ℝ :=
  (len s.C).sb
    (t.read (S := (s.V.toAF.seq (win (s.scale*d))).rankPP.toRawPP)
      (fun i => s.view d (x i))
      (fun j => (Tau.tau (s.scale*a j) _).range)) /
  s.scale

def dif (d : ℝ) {X} (p q : P.pred X) :=
  dist (s.view d p) (s.view d q) / s.scale

abbrev sys {d : ℝ} (hd : 0 < d) :=
  (Low.port s.V (mul_pos s.pos hd)).sys

abbrev room := s.lamp.raw.op.scale s.scale s.pos

abbrev route : TFun K.op s.room.N := s.lamp.F.op

def bare {d : ℝ} (hd : 0 < d) {X : K.op} (p : P.op.pred X) :
    Sb (s.room.W.eval d (s.route X)) :=
  (s.lamp.bare (mul_pos s.pos hd)
    (s.view d ((P.toOp X.unop).symm p))).op

def chart {d : ℝ} (hd : 0 < d) {X : K.op} (c)
    (p : P.op.pred (M.op.bat c ⊗ₒ X)) :
    Sb (s.room.W.eval d (s.route X)) :=
  let q := (P.toOp (M.bat c ⊗ₒ X.unop)).symm p
  let a : Sb (s.lamp.raw.W.eval (s.scale*d) (s.lamp.F X.unop)) :=
    (s.lamp.amp (mul_pos s.pos hd)).close c (s.view d q)
  a.op

def live (g : Console M.op P.op G) (d : ℝ) {X : K.op} (p : Sb (G.F X)) :
    Sb (s.room.W.eval d (s.route X)) :=
  if hd : 0 < d then g.expose (s.bare hd) (s.chart hd) p else ⊥

end Site

/-- A low-cloud survey via a net of picked poses and scaled windows. -/
structure Breeze (M : PackOn B K) (P : WireSys K) where
  I : Type
  U : UFrame I
  site : I → Site M P

namespace Breeze

variable (b : Breeze M P)

def dif (d : ℝ) {X} (p q : P.pred X) : ℝ :=
  limUnder b.U.f (fun i => (b.site i).dif d p q)

/-- Passive-window properties required before amplification. -/
structure Reads (r : P.Spec Q) (inc : Q.Emb P) : Prop where
  specializes {d} (hd : 0 < d) {D} (u : WireSys.UL b.U (fun i => (b.site i).sys hd) D) :
    ∃ σ : P.Spec D, ∃ e : Q.Emb D,
      (∀ {X} (p : P.pred X), σ.sp p = u.cls (fun i => (b.site i).view d p)) ∧
      (∀ {X} (p : Q.pred X), σ.sp (inc p) = e p)
  short {X} (p : P.pred X) :
    Tendsto (fun d => b.dif d p (inc (r.sp p)) / d) (𝓝[>] 0) (𝓝 0)

def Long : Prop :=
  ∀ {X} (p q : P.pred X), Tendsto (fun d => b.dif d p q / d) atTop (𝓝 (rdist p q))

variable [Serre.Available.{0}] [Brew]

abbrev rooms := fun i => (b.site i).room
abbrev field := b.U.brew b.rooms

@[instance_reducible] def route : TFun K.op b.field.N :=
  b.U.toSpool (fun i => (b.rooms i).wireMass)
    (fun i => (b.site i).route) fun X =>
      ⟨P.mass X.unop, Eventually.of_forall fun i => ((b.site i).mass X.unop).le⟩

abbrev Air (G H : Stock K.op S) := Weather G H b.field b.route

/-- Boosted forecasts. -/
structure Forecast
    (g : Console M.op P.op G) (h : Console M.op Q.op H)
    (r : P.Spec Q) (inc : Q.Emb P) (w : b.Air G H) : Prop where
  laws : w.Laws (g.tie h r.op inc.op)
  long : b.Long → w.Long
  move (m : S.Move) :
    w.Move m (b.U.cls fun i => (b.site i).lamp.hop.move m)
  supports (a : S.Region) :
    w.Supports a (b.U.cls fun i => (b.site i).lamp.hop.region a)
  cut (d) {X} (p : Sb (G.F X)) :
    w.cut d p =
      b.U.bsub b.rooms d (b.route X) (fun i => (b.site i).live g d p)
  trace {V : K → Type} {I : Type} {X} {d : ℝ} (hd : 0 < d)
      (t : PPTrial V I X) (x : ∀ {Y}, V Y → P.pred Y) (a : I → ℝ) :
    Tendsto (fun i => (b.site i).val d t x a) b.U.f (𝓝 (w.trace g d t x a))

end Breeze

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

class BreezeKit : Prop where
  boost [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
      {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
      {M : PackOn B K} {G H : Stock K.op S} [G.Sound] [H.Sound]
      {P Q : WireSys K} (g : Console M.op P.op G) (h : Console M.op Q.op H)
      {r : P.Spec Q} {inc : Q.Emb P} {b : Breeze M P}
      (hb : b.Reads r inc) :
    ∃ w, b.Forecast g h r inc w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
