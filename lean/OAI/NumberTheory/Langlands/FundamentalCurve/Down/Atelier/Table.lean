module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LocalData
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col

/-! # Modeled columns and interval claims

Low dependency API for Reactor Pay. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Atelier

open scoped Ac
open Spindle ED

variable {G : Ac.{0}} [Abel G] {J : Type} (S : Atelier G J) {X Y : G}

/-- Model on direct copies. -/
structure Tray {ι : Type} [Fintype ι] (x : S.M X) (p : Pack X Y ι) (y : S.M Y) : Prop where
  inc (i) : S.Sound x y (p.inc i)
  proj (i) : S.Sound y x (p.proj i)

/-- Model `y` occurs strictly on this interval of `x`. -/
def Tile (x : S.M X) (U V : Sb X) (y : S.M Y) : Prop :=
  ∃ q : Sq X Y, (S.proto S.tr).Sat x y q ∧ q.lo = U ∧ q.hi = V

/-- Model on a column. -/
def col : (c : Col) → S.M X → S.M (c.eval X)
  | .zero, _ => S.nil
  | .one, x => x
  | .plus c d, x => S.plus (col c x) (col d x)

variable [Division] {d : Type} [Fintype d]

/-- All-width models (with strict pencils). -/
structure Table (A : Diagram d G) where
  m (W) : S.M (A W)
  sec {W V} (f : Division.Arrow W V) : S.Sound (m W) (m V) (A.map f)
  sub (W u) : S.Sub S.tr (m W) (S.plus (m (W + twice u)) (m (W + twice u))) (pinc A W u)
  qu (W u) : S.Qu S.tr (S.plus (m W) (m W)) (m (W + twice u)) (pquo A W u)

variable {S} {A : Diagram d G}

/-- `n` copies of width model occur on this interval. -/
def Table.Sale (T : S.Table A) (W : Width d) (n : ℕ)
    (x : S.M X) (U V : Sb X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : G) (y : S.M Y) (p : Pack (A W) Y ι),
    Fintype.card ι = n ∧ S.Tray (T.m W) p y ∧ S.Tile x U V y

end Atelier
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
