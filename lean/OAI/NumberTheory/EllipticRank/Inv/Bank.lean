module

public import OAI.NumberTheory.EllipticRank.Inv.Wallet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

/-- Batch many splits into one split. -/
@[implicit_reducible] def Bundle.fuse {g : Grid} {C : Catalog g} {ι : Type} [Fintype ι] {K I : ι → Shape g}
    (b : ∀ j, Bundle C ((K j).prod (I j))) : Bundle C ((Shape.pi K).prod (Shape.pi I)) :=
  (Bundle.pi b).turn {
    toFun v := (fun j => (v j).1, fun j => (v j).2)
    invFun v j := (v.1 j, v.2 j)
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

@[implicit_reducible] def Block.copies {W : Type*} {α : W → Type} {P : Ports}
    (A : Block α P) (n : ℕ) :=
  Block.pi fun _ : Fin n => A

end OAI.NumberTheory.EllipticRank.Gems

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Wallet

variable {K I : Shape P.g}

/-- The production block for kernel or image. -/
@[implicit_reducible] def blueprint (x : Bundle P.W (K.prod I)) (img : Bool) : Cold P :=
  x.proj (if img then -1 else 0) (if img then 0 else 1)

/-- Shortfall for last two copies in a batch (`n ≥ 2`):
price contribution compared with twice the single price. -/
def loss (w : P.Wallet) (A : Cold P) (n : ℕ) : ℝ := max 0
  (w.cold (A.copies (n-2)) + 2 * w.cold A - w.cold (A.copies n))

/-- Production error budget before fees. -/
def fines (w : P.Wallet) (x : Bundle P.W (K.prod I)) (img : Bool) (n : ℕ) : ℝ :=
  (P.s.G : ℝ) * (w.loss (blueprint x img) n + we x + P.s.dust)

/-- Production specification. Consume copies of split input and mint copies
at kernel (`img = false`) or image (`true`). Give rate in terms of pre-move prices;
after move, correlate output with a further input copy. -/
structure Production (w : P.Wallet) (x : Bundle P.W (K.prod I)) (img : Bool) (n : ℕ)
    (w' : P.Wallet) (s : P.Stamp) : Prop where
  move : w.Move ((blueprint x img).copies n).slots w'
  mint : w.Mint w' ⟨if img then I else K,s⟩ false n
  rate : s.rate = if img then w.q.proj x else wr x - w.q.proj x
  err : s.err ≤ w.fines x img n
  kernel (h : img = false) :
    w'.q.minusK x (s.one K) ≤ wr x + w.fines x img n + P.s.G * P.s.fee (K.prod I).vol
  image (h : img = true) :
    w'.q.minusI (s.one I) x ≤ s.rate + w.fines x img n + P.s.G * P.s.fee (K.prod I).vol
  wire (h : img = true) :
    w'.wire x (s.one I) ≤ s.rate + w.fines x img n + P.s.G * P.s.fee (K.prod I).vol

/-- Execute a split, consuming `a`, earning its rebate up to fees and
minting one position on the same shape. Compare against reference split with
input `b`, kernel `k` and image `i`. Bound how output mismatch can grow from
input mismatch; comparison uses one alternative move. -/
structure Execution (w : P.Wallet) (a b : Bundle P.W (K.prod I))
    (k : Bundle P.W K) (i : Bundle P.W I) (w' alt : P.Wallet) (s : P.Stamp) : Prop where
  move : w.Move a.slots w'
  mint : w.Mint w' ⟨K.prod I, s⟩ true 1
  rate : s.rate = wr a
  err : s.err ≤ we a + P.s.G * P.s.fee (K.prod I).vol
  spent :
    w'.spent ≤ w.spent + a.slots.total toll - w.q.rebate P.s.B a +
      P.s.G * P.s.fee (K.prod I).vol
  second : w.Move (a.slots.prod (k.prod i).slots) alt
  diff :
    w'.q.diff (s.one (K.prod I)) (k.prod i) ≤
    w.q.diff a b + (w.q.minusK b k - wr b) + w.wire b i - alt.q.proj b +
    P.s.G * (we a + we b + we k + we i + P.s.fee (K.prod I).vol)

end Wallet

open Wallet

/-- Laws at one wallet. -/
structure Wallet.Sound (E : P.Extra) (w : P.Wallet) : Prop where
  spent : 0 ≤ w.spent
  ink : 0 ≤ w.ink
  invariant : w.q.Invariant
  core (c : Ctx P.W.Sym) (hc : w.Has c.toSlotList) : w.q.LocalCore c
  noop (v : Option P.K.V) (A : Block P.W.Sym (P.K.ports v)) (c : Ctx P.W.Sym)
      (h : w.Has (A.prod (.noop c)).slots) :
    w.q.cost v (A.prod (.noop c)) = w.q.cost v A
  rate (s : P.W.Slot) (hs : w.Has (.single s)) (t : ℝ) (ht : |t| ≤ 1) :
    w.cold ⟨.single P.W.Sym s, fun _ => t, 0⟩ ≤ t * wrate s + werr s
  cap (t : P.Port) (h : w.Has (.single (.key t))) : w.q.rkey t ≤ t.shape.vol

  /-- Diagonal absorption bound (entropy of difference of two copies at most rate + errors). -/
  diag (t : P.Port) (h : t.stamp.hero = false) (v : t.shape.vol ≤ P.s.M)
      (has : w.Has (.ofFamily fun _ : Fin 3 => .key t)) :
    w.q.diff (.single P.W t) (.single P.W t) ≤
    t.stamp.rate + P.s.G * (t.stamp.err + P.s.fee t.shape.vol)

  wire_nil {K : Shape P.g} (b : Bundle P.W (K.prod (.empty _))) (h : w.Has b.slots) :
    w.wire b (.nil _) ≤ 0

  wire_pi {J : Type} [Fintype J] {K I : J → Shape P.g}
      (b : ∀ j, Bundle P.W ((K j).prod (I j))) (i : ∀ j, Bundle P.W (I j))
      (h : w.Has ((Bundle.fuse b).slots.prod (Bundle.pi i).slots)) :
    w.wire (.fuse b) (.pi i) ≤ ∑ j, w.wire (b j) (i j)

  /-- Global cash conservation at a target with no fresh ports. -/
  cash (b : P.Bill) (length : (b.coupons.size : ℝ) ≤ P.s.H) (ink : w.ink ≤ P.s.H)
      (held : b.target.l.All fun k => ¬ k.Native) (has : w.Has b.target.slots) :
    P.s.L * w.q.full b.target -
    2 * P.s.L * b.ticket.ask P.supply w.q b.target - b.ticket.S - b.fee ≤ w.spent

  /-- Extra price laws must hold when quotes agree, say with one active arena.
  This can be used to carry realization and evaluation data. -/
  honors (m : P.Menu) (μ : P.Mask) (ws : Warm P) (p : P.Table) (ink : w.ink ≤ P.s.H)
      (small : ∀ v, ((ws v).slots.size : ℝ) ≤ P.s.H)
      (has : ∀ v l, m.fits l →
        w.Has ((back ws v).slots.prod (l.map μ.play.slot)))
      (agrees : ∀ v (A : Block _ _), m.fits A.slots →
        p.cost v A = w.quotes ws μ v A) : p ∈ E m

/-- Bank interface: wallet laws and local existence of moves within good states.
Peel (cold price bound); produce reference stocks for a split; execute a split. -/
structure Bank (E : P.Extra) where
  good : P.Wallet → Prop
  start : ∃ w, good w ∧ w.ink = 0 ∧ w.spent = 0
  sound {w} : good w → Sound E w
  /-- Peel `A`; exposes cold prices after conditioning on that block. -/
  peel {w} (hw : good w) (A B : Cold P) (h : w.Has (A.prod B).slots) :
    ∃ w', good w' ∧ w.Move A.slots w' ∧
      w.cold A + w'.cold B ≤ w.cold (A.prod B)
  produce {w} (hw : good w) {K I : Shape P.g} (x : Bundle P.W (K.prod I))
      (img : Bool) (n : ℕ) (hn : 2 ≤ n)
      (size : (K.prod I).vol ≤ P.s.M)
      (nh : x.l.All fun t => t.stamp.hero = false)
      (has : w.Has ((blueprint x img).copies (n+2)).slots) :
    ∃ w' s, good w' ∧ Production w x img n w' s
  execute {w} (hw : good w) {K I : Shape P.g} (a b : Bundle P.W (K.prod I))
      (k : Bundle P.W K) (i : Bundle P.W I) (size : (K.prod I).vol ≤ P.s.H / 4)
      (has : w.Has ((a.prod (k.prod i)).slots.prod b.slots)) :
    ∃ w' alt s, good w' ∧ good alt ∧ Execution w a b k i w' alt s

/- Inventory deliverable is `Contract E` from a `Bank E`. -/

end OAI.NumberTheory.EllipticRank.Inv.Palette
