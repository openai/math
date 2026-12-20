module

public import OAI.NumberTheory.EllipticRank.XTR.Sector

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR

open NSA HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj}

/-- Accounting on the actual identity arrow. Slack is measured with
payment scaling already incorporated. -/
structure Band (G : Scale) (V : E.Obj) where
  slack : V.Sector → H.R
  legal_slack : Legal slack
  /-- Any negative part of slack is coarse negligible. -/
  sl_nn (a : V.Sector) : G.Tiny (min (slack a) 0).val
  sl_inf_sup (a b : V.Sector) :
    slack (a ⊓ b) + slack (a ⊔ b) ≤ slack a + slack b
  south : V.Sector
  north : V.Sector
  ord : south ≤ north
  sl_south : G.Tiny (slack south).val
  sl_north : G.Tiny (slack north).val

attribute [legal] Band.legal_slack

def Band.Tight (b : Band G V) (a : V.Sector) : Prop :=
  b.south ≤ a ∧ a ≤ b.north ∧ G.Tiny (b.slack a).val

/-- Compilation map on tight cuts; width comparisons only on nested pairs.
`D`: scale for polynomial controls ("d"). `G`: compiled. `H`: actual. -/
structure Vertical (D : Scale) (V : E.Obj) (O : C.Obj) extends Band G V where
  coarse : D ≤ G
  fine : G ≤ H
  pass : V.Sector → O.Sub
  pass_legal {I : NSA.Obj.{0}} [Testable I] {x : I → V.Sector}
      (leg : Legal x) (tight : ∀ i, toBand.Tight (x i)) :
      Legal (fun i => pass (x i))
  pass_inf {a b} (ha : toBand.Tight a) (hb : toBand.Tight b) :
      pass (a ⊓ b) = pass a ⊓ pass b
  pass_sup {a b} (ha : toBand.Tight a) (hb : toBand.Tight b) :
      pass (a ⊔ b) = pass a ⊔ pass b
  onto {I : NSA.Obj.{0}} [Testable I] {y : I → O.Sub} (leg : Legal y) :
      ∃ x : I → V.Sector, Legal x ∧ (∀ i, toBand.Tight (x i)) ∧
        ∀ i, pass (x i) = y i
  unit : H.R
  unit_pos : 0 < unit
  bound : D.Mod ((north.lo.leak south.hi) / unit).val
  width {a b} (ha : toBand.Tight a) (hb : toBand.Tight b) (h : a ≤ b) :
      G.Tiny (max 0
        (((pass b).dim - (pass a).dim).val - ((b.lo.leak a.hi) / unit).val))


namespace Vertical

/-- Positive-flux interval, desired output. -/
structure Window (v : Vertical D V O) where
  L : V.Sector
  H : V.Sector
  tight_L : v.Tight L
  tight_H : v.Tight H
  ord : L ≤ H
  large : ¬ D.Tiny ((v.pass H).dim - (v.pass L).dim).val

variable {v : Vertical D V O}

/-- Through-object. -/
def Window.obj (w : v.Window) : E.Obj := (w.L.through w.H).obj

/-- Cut obtained as vertical image from a tight intermediate. -/
def Window.Live (w : v.Window) (x : w.obj.Sub) : Prop :=
  ∃ a, v.Tight a ∧ w.L ≤ a ∧ a ≤ w.H ∧
    a.lo ⊔ w.L.hi = (w.L.through w.H).up x

end Vertical
end OAI.NumberTheory.RankCircuits.XTR
