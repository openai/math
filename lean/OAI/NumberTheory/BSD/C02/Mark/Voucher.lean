module

public import OAI.NumberTheory.BSD.C02.Mark.Canvas
public import OAI.NumberTheory.BSD.C02.Compare.Comb
public import OAI.NumberTheory.RankCircuits.Mean

@[expose] public noncomputable section
open Filter
open scoped Classical

namespace OAI.NumberTheory.BSD.C02

abbrev Backdrop := HeckeWeil.T.Price Arena2 (.cold ℚ)

universe u
variable {I : Type u} {K : Type} [Field K] {D : Catalog Arena2}

def Canvas.Tuned [CharZero K] (C : Canvas I K) (P : Backdrop) : Prop :=
  ∀ (F : Format Arena2) (t : F → ℚ),
    Cost.mkB C.U (fun i => C.score i F (fun x => ↑(t x))) =
      WithBot.map (Cost.real C.U) (P.score F.view F.score t)

structure Voucher (C : Canvas I K) (R : Rack D) where
  tile : Tile I K R
  cost : Cost C.U

namespace Voucher

variable {C : Canvas I K} {R S : Rack D}

def prod (v : Voucher C R) (w : Voucher C S) : Voucher C (R*S) where
  tile := v.tile.prod w.tile
  cost := v.cost + w.cost

def pi {J : Type} [Fintype J] [DecidableEq J] {r : J → Rack D} (v : ∀ j, Voucher C (r j)) :
    Voucher C (Rack.pi r) where
  tile := Tile.pi (fun j => (v j).tile)
  cost := ∑ j, (v j).cost

variable (v : Voucher C R)

def phi (a : ℝ) : ℝ :=
  (Cost.stB (U := C.U) ((C.orig D).d a v.tile + ↑(-v.cost))).toReal

def adjust (p : Ink C D) : ℝ :=
  (Cost.stB (U := C.U) (p.val v.tile + ↑(-v.cost - p.fee R))).toReal

/-- Placement bound and finite ordinary residual in a given real interval. -/
def Valid (B : ℝ) : Prop :=
  v.tile.Near C.U ∧
  ↑(v.cost - Cost.real C.U B) ≤ (C.orig D).val v.tile ∧
  (C.orig D).val v.tile ≤ ↑(v.cost + Cost.real C.U B)

end Voucher

structure Pin (B : Slot) where
  row : Slot
  comb : Comb ℤ (row * B)

structure Park (R : Rack D) where
  row : Slot
  H : ℝ
  pos : 0 < H
  comb : Comb ℤ (row * R.slot)

namespace Pin

/-- One such comparison tensor for each kind. -/
abbrev Family (D : Catalog Arena2) := ∀ k : D.kind, Pin (D.alphabet k)

def spot (seed : Family D) (k : D.kind) {a : ℝ} (ha : 0 < a) :
    Park (Rack.single k) :=
  ⟨(seed k).row, a, ha, (seed k).comb⟩

end Pin

namespace Park

variable {R : Rack D} (x : Park R)

@[implicit_reducible]
def fmt : Format Arena2 :=
  Format.atom (wall x.H) x.row * Format.atom 0 x.comb.col x.comb.score

@[implicit_reducible]
def tile (I : Type u) (K : Type) [Field K] : Tile I K R where
  fmt _ := x.fmt
  data _ t r := ↑(x.comb.mat (t.1, r) t.2)

def rent : ℝ := x.H * Real.log (Fintype.card x.row)

def voucher (C : Canvas I K) : Voucher C R where
  tile := x.tile I K
  cost := Cost.real C.U x.rent

end Park

structure Registry (D : Catalog Arena2) where
  /-- Reserved residual (marked price minus voucher cost). -/
  rate : ℝ → ∀ {R : Rack D}, Park R → ℝ
  /-- Reserved fee. -/
  fee : ℝ → Rack D → ℝ
  /-- Fee and valid-voucher error budget. Independent of `a > 0`. -/
  slack : Rack D → ℝ

namespace Registry

/-- Tracked marked prices. -/
structure Track (reg : Registry D) (a : ℝ) {C : Canvas I K} (p : Ink C D) : Prop where
  sharp : p.Sharp a
  cover : p.Cover (C.orig D) a
  fee (R : Rack D) : p.fee R = Cost.real C.U (reg.fee a R)
  fee_bd (R : Rack D) : |reg.fee a R| ≤ reg.slack R
  park {R : Rack D} (x : Park R) :
    p.val (x.tile I K) = ↑(Cost.real C.U (x.rent + reg.rate a x))
  /-- The totalized definition of adjusted price gives the actual value. -/
  adjust {R : Rack D} (v : Voucher C R) {B : ℝ} (h : v.Valid B) :
    p.val v.tile =
      ↑(v.cost + p.fee R + Cost.real C.U (v.adjust p))
  adjust_bd {R : Rack D} (v : Voucher C R) {B : ℝ} (h : v.Valid B) :
    |v.adjust p| ≤ B + reg.slack R
  phi {R : Rack D} (v : Voucher C R) {B : ℝ} (h : v.Valid B) :
    (C.orig D).d a v.tile =
      ↑(v.cost + Cost.real C.U (v.phi a))
  phi_bd {R : Rack D} (v : Voucher C R) {B : ℝ} (h : v.Valid B) :
    |v.phi a| ≤ B + reg.slack R

structure Edge (D : Catalog Arena2) (a : ℝ)
    {M : Type 1} (avg : RankCircuits.Mean M)
    {Ip : M → Type 1} {Kp : M → Type} [∀ m, Field (Kp m)]
    (parent : ∀ m, Canvas (Ip m) (Kp m))
    (child : Canvas I K) where
  ask : ∀ {R : Rack D}, Voucher child R → (∀ m, Voucher (parent m) R) → ℝ → Prop
  valid : ∀ {R : Rack D} {v : Voucher child R} {vp toll},
    ask v vp toll → ∃ B, v.Valid B ∧ ∀ m, (vp m).Valid B
  compare {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
      {R : J → Rack D} {S : L → Rack D}
      (v : ∀ j, Voucher child (R j))
      (vp : ∀ j m, Voucher (parent m) (R j))
      (toll : J → ℝ) (h : ∀ j, ask (v j) (vp j) (toll j))
      (xs : ∀ l, Park (S l)) :
    ((Voucher.pi v).prod (Voucher.pi fun l => (xs l).voucher child)).phi a ≤
      avg.avg (fun m =>
        ((Voucher.pi fun j => vp j m).prod (Voucher.pi fun l =>
          (xs l).voucher (parent m))).phi a) + ∑ j, toll j

structure Life (reg : Registry D) (P : Backdrop) (seed : Pin.Family D) : Prop where
  start {a : ℝ} (ha : 0 < a)
      {I : Type 1} {K : Type} [Field K] [CharZero K]
      {C : Canvas I K} (hC : C.Tuned P) :
    ∃ p : Ink C D, reg.Track a p
  contact {a : ℝ} (ha : 0 < a)
      {I : Type 1} {K : Type} [Field K] [CharZero K]
      {C : Canvas I K} (hC : C.Tuned P) {p : Ink C D}
      (hp : reg.Track a p) (k : D.kind) :
    p.val ((Pin.spot seed k ha).tile I K) =
      (C.orig D).val ((Pin.spot seed k ha).tile I K)
  step {a : ℝ} (ha : 0 < a) {M : Type 1} {avg : RankCircuits.Mean M}
      {Ip : M → Type 1} {Kp : M → Type} [∀ m, Field (Kp m)]
      {parent : ∀ m, Canvas (Ip m) (Kp m)}
      {I : Type 1} {K : Type} [Field K] [CharZero K]
      {C : Canvas I K} (hC : C.Tuned P)
      (e : Edge D a avg parent C)
      (p : ∀ m, Ink (parent m) D) (hp : ∀ m, reg.Track a (p m)) :
    ∃ q : Ink C D, reg.Track a q ∧
      ∀ {R : Rack D} (v : Voucher C R)
        (vp : ∀ m, Voucher (parent m) R) (toll : ℝ),
        e.ask v vp toll →
        v.adjust q ≤ avg.avg (fun m => (vp m).adjust (p m)) + toll

class TransferAPI : Prop where
  create (P : Backdrop) {D : Catalog Arena2} (seed : Pin.Family D) :
    ∃ reg : Registry D, reg.Life P seed

end Registry
end OAI.NumberTheory.BSD.C02
