module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Has
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Prim
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols

/-! # The graph data after transport into a category -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph
open OAI.NumberTheory.HeckeWeil AR G
open Sheet Filter
open scoped Topology


/-- Graphs as cuts. The contract is placed immediately across the metric/categorical
boundary, so constructing a primitive matrix supply from it requires no stages. -/
structure Stencil (W : Coh) (F : NF) where
  /-- Realize powers of one generator. -/
  B : W.C.Ob
  rank : W.r B = 1
  neutral (n : ℕ) (I : Slots) : W.Neutral ((B^n).cols I)

  U : Ultrafilter ℕ
  fine : (U : Filter ℕ) ≤ divFilter
  cut {I n} (c : Code F I n) : W.G.Cut
  reg {I n} (c : Code F I n) : W.Reg ((B^n).cols I) (cut c)
  cost {I n} (c : Code F I n) :
    -W.deg ((B^n).cols I) (cut c) ≤ Fintype.card I * c.price 1
  lim {I n} (c d : Code F I n) :
    Tendsto (fun D => Fintype.card I * c.overlap d D) U (𝓝 (len (cut c ⊓ cut d)))

  axis {I n} (c : Code F I n) (hm : ∀ D, c.mat D = 0) :
    let X := W.η.ob (B^n)
    cut c = (X.colsStack I).box fun i => if c.src i then X.full else ⊥
  sum {J I L : Slots} {n} {e : (J × I) ≃ L}
      {c : J → Code F I n} {u : Code F L n} (h : Code.Sum e c u) (x : L → W.G.El) :
    let X := W.η.ob (B^n)
    (X.colsStack L).pack x ∈ cut u ↔
      ∀ j, (X.colsStack I).pack (fun i => x (e (j,i))) ∈ cut (c j)
  cyl {I n m k} {h : n + m = k} {c : Code F I n} {u : Code F I k} :
    Code.Cyl n m k h c u →
    cut u = ((W.η.ob (B^n)).tensorJoinRight (W.η.ob (B^m)) I).map
      (cut c * (W.η.ob (B^m)).full)
  swap {n m k} {h : n + m = k} {c : Code F .two k} :
    Code.Swap n m k h c →
    let σ := (W.η.ob (B^n)).swap (W.η.ob (B^m))
    let s := (W.η.ob (B^k)).colsStack Slots.two
    ∀ x ∈ (W.η.ob (B^k)).full, s.pack (fun b => if b then σ x else x) ∈ cut c

variable {W : Coh} {F : NF}

def Stencil.Spec (S : Stencil W F) (v : F → ℝ) (q : W.Place) : Prop :=
  ∀ {I n} (c d : Code F I n) {s t : ℝ}, Code.Close v s c d → 0 < t → t < s →
    q.spec t ((S.B^n).cols I) (S.cut c) = q.spec t ((S.B^n).cols I) (S.cut d)

/-- Construct a primitive matrix supply from categorical graphs. -/
class DecodeStencil : Prop where
  get {W : Coh} [W.Strict] {F : NF} (S : Stencil W F) :
    ∃ π : W.Prim F, ∀ (p : Nat.Primes) (w : Abs (some p)) (q : W.Place),
      S.Spec (fun x => w.abs x) q → π.ScaleReads w q

end OAI.NumberTheory.BSD.RADCOM.Graph
