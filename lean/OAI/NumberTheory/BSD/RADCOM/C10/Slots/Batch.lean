module
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Pressure
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ProgEval
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Seated
public import OAI.NumberTheory.BSD.RADCOM.C10.Spectator.Quad
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Ready
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Reached

/-!
# Cursor quadrature

A `Row` evaluates one slot program, with a quadrature, at exact
pressure (for the finite quadrature itself). The replay ticket is uniform
over the family of rows as mesh goes to zero; this is crucial to pass
its RHS to a stage quantity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Diag Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

variable {s : Kit} {Ω : Samples}

namespace Stage

variable {C D ι : Type} {a : D → C} (S : Stage s Ω a)

/-- Root normalized integrands (before the integral). -/
def runρ (T : S.Tpl) (ω : Ω) : ℝ := T.rk (S.cov 0 ω) / S.r

variable [Fintype D]

/-- Normalized bound-reached at one sample. -/
def hit (x : QCol D) (T : S.Tpl) (ω : Ω) (c : ℝ) : Prop :=
  T.BReached (S.cov 0 ω) (S.B * x) (c * S.r)

variable [Fintype ι]

def runW (x : QCol D) (p : Pens ι S.Tpl) (t : ℝ) (ω : Ω) : ℝ :=
  s.W (S.cov 0 ω) (S.B * x) p t / S.r

/-- Normalized pressure with extra distance penalty at one sample. -/
def runPay (x : QCol D) (p : Pens ι S.Tpl) (t m : ℝ) (T : S.Tpl) (ω : Ω) : ℝ :=
  S.runW x ((p.push m T).push m T) (t+m) ω - m * S.runρ T ω

end Stage

abbrev Prog.allStage (g : Prog s Ω) (C : Type) [Fintype C] (Y : s.N.Ob) :
    Stage s (Ω.power C) (fun i : C => i) :=
  g.stage (.refl C) Y

/-- The target lower bound in `CanReplay`. -/
def dueReplay {X ι : Type*} [Min X] [Len X] [Fintype ι]
    (h v : Deg X ℝ) (p : Pens ι X) (t m : ℝ) (c : X) : ℝ :=
  h.clamped p t c c m + v.clamped p t c c m -
    (v.P p (t+m) + v.P p (t-m)) / 2

variable {κ : Type} [UPTheory] {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Strict] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {Φ : s.N.Map D.G}

/-- Arithmetic data computed in a row. -/
structure Row (G : QGroup) (F : W.Strong V) (L : Joint U V D)
    (Φ : s.N.Map D.G) (g : Prog s Ω) where
  quad : Quad Ω
  M : D.G.Ob
  r : Realize G F L ℍ
  eval : g.Eval Φ

variable {g : Prog s Ω}
open Cfg

namespace Row
variable (b : Row G F L Φ g) (ext : Φ.Link → Pack F L)

def δ {C : Type} [Fintype C] (c : C → Cfg G κ) (y) :=
  D.D (b.r.letterObj c (ext y))

structure Law [Φ.PP] [Φ.Sym] (N : Rig F L ρ) : Prop where
  valid : b.r.Valid b.M
  rk : b.M.rk = 1
  H_zero : (b.r.H 0).Same b.r.blank
  V_zero (z) : b.r.V 0 z = b.r.blank.tgt
  ready : b.r.Ready N
  neutral (c : Cfg G κ) : D.Neutral (b.r.obj c)
  natural : b.eval.Natural b.M
  len (C : Type) [Fintype C] [Nonempty C] (y : Φ.Link) (T) :
    len (b.eval.atWord C y T) = (b.quad.pi C).avg ((g.allStage C y.src).runρ T)
  pressure {C : Type} [Fintype C] [Nonempty C] (y : Φ.Link)
      (c : C → Cfg G κ) {ι : Type} [Fintype ι] {p : Pens ι (g.Tpl C y.src)} :
    p.Nonneg → ∀ t, (b.δ ext c y).P (p.map (b.eval.atWord C y)) t =
      (b.quad.pi C).avg ((g.allStage C y.src).runW (probe U c) p t)
  price {C : Type} [Fintype C] [Nonempty C] (y : Φ.Link)
      {x : QCol C} {T} {f : (C → Ω) → ℝ} :
    (∀ ω, (g.allStage C y.src).hit x T ω (f ω)) →
      (b.r.letterPack (allH x) (ext y)).Price (b.eval.atWord C y T) ((b.quad.pi C).avg f)

end Row

structure Batch [Φ.PP] [Φ.Sym] (ext : Φ.Link → Pack F L) (N : Rig F L ρ)
    (g : Prog s Ω) where
  row : ℕ → Row G F L Φ g
  mesh (k) : (row k).quad.Mesh (1 / (k + 1 : ℝ))
  law (k) : (row k).Law ext N
  /-- Replay ticket. One `T` at an extension, valid simultaneously for all
  rows for this program. -/
  ticket {C : Type} [Fintype C] [Nonempty C] (y : Φ.Link) (x : QCol C)
      {ι : Type} [Fintype ι] {p : Pens ι (g.Tpl C y.src)} {t m : ℝ} :
    p.Nonneg → 0 < m → m < t →
    ∃ S, ∃ e : (g.allStage C y.src).Ext S, ∃ T : S.Tpl, ∀ k c,
      let b := row k
      (b.r.letterPack (C := C) 0 (ext y)).Wit c →
        dueReplay (b.δ ext (allH x) y) (b.δ ext (allV x) y)
          (p.map (b.eval.atWord C y)) t m c ≤
          (b.quad.pi C).avg (S.runPay x (p.map e.lift) t m T)

end OAI.NumberTheory.BSD.RADCOM.C10
