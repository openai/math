module

public import OAI.NumberTheory.BSD.C02.Compare.Arrow
public import OAI.NumberTheory.BSD.C02.Compare.Canvas
public import OAI.NumberTheory.BSD.C02.Compare.Average
public import OAI.NumberTheory.BSD.C02.Spray.Prize
public import OAI.NumberTheory.BSD.C02.Mark.Voucher

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Filter Topology
open scoped RankCircuits

variable {B : Bench} {R : Run B} {v : B.V} {l : Gear} {I : Type 1}
variable {A : Row Time} {D : Catalog Arena2} {d : Rack D}

def Run.Tuned (R : Run B) (p : Backdrop) : Prop :=
  ∀ v l s, (R.cv v l s).Tuned p

abbrev Run.canvases (R : Run B) (l : Gear) (m : R.All) := R.cv m.1 l m.2

/-- Ordinary origin price, at a single index.
Zero default (the left input will be nonvanishing along the trial). -/
def Canvas.rentAt {K : Type} [Field K] (c : Canvas I K) {A : Row I}
    (j : ℝ) (x : Stream K 1 A) (i : I) : ℝ :=
  let y := Spray.origin K 1 (A i)
  (c.score i (Spray.field j (x i) y) (Spit.contract j (x i) y)).unbotD 0

@[implicit_reducible]
def Trial.voucher (T : Trial R v l I) (d : Rack D) (x : Duo B A)
    (m : Reed (A * fun _ => d.slot)) (J L : ℝ) : Voucher T.cv d where
  tile := Stream.pairTile d (J * L) (T.left x L) (T.reed m)
  cost := Cost.mk T.cv.U (T.cv.rentAt (J * L) (T.left x L))

structure Pattern (P : Album B) (d : Rack D) where
  row : Row Time
  duo : Duo B row
  fee : ℝ
  plays : P.plays duo fee
  reed : Reed (row * fun _ => d.slot)
  neat : reed.Neat

abbrev Pattern.voucher {P : Album B} (p : Pattern P d)
    (T : Trial R v l I) (J L : ℝ) :=
  T.voucher d p.duo p.reed J L

structure Album.Comp (P : Album B) (R : Run B) where
  bill {D : Catalog Arena2} {d : Rack D} (p : Pattern P d) : ℝ → ℝ
  bill_lim {D : Catalog Arena2} {d : Rack D} (p : Pattern P d) :
    Tendsto (bill p) atTop (𝓝 p.fee)
  valid {D : Catalog Arena2} {d : Rack D} (p : Pattern P d) :
    ∃ b : ℝ, ∀ {v l I} (T : Trial R v l I) {J L}, 0 < J → 0 < L →
      (p.voucher T J L).Valid b
  edge {D : Catalog Arena2} {a J : ℝ} (ha : 0 < a) (hJ : 2 ≤ J)
      (l₁ l₂ : Gear) (v : B.V) (s : R.sample v) :
    ∃ e : Registry.Edge D a R.allMean (R.canvases l₂) (R.cv v l₁ s),
      ∀ {d : Rack D} (p : Pattern P d),
        e.ask (p.voucher (R.trial v l₁ s) J (J^5))
          (fun m => p.voucher (R.trial m.1 l₂ m.2) J (J^3/128))
          ((l₂ : ℝ) * bill p J / B.W / J)

end OAI.NumberTheory.BSD.C02
