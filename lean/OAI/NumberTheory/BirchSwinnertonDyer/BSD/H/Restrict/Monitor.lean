module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector.District
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Provider
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Blocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Realized
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Cut

/-!
# Interfaces for arithmetic realization of microscope lattices

* **Checked** tests at the primary: use the actual cost bound,
  and actual reduction comparisons.
* **Glass** is for the secondary at a given index and zoom factor:
  a realization of its cut geometry, permitting later restrictions
  and tensoring. This is where we plug in H5 component realization.
* **Monitor** is for a film: a realization at the final secondary
  lattice. It applies to cuts of finite price (witnessed on
  representatives); it computes misses in the arithmetic category by
  the microscope formulas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology

namespace BSD.H.Restrict
open P2 P2.H SharedCat

/-- Weights on local places. -/
abbrev shares (F : Level) (v : FPlace F) : ℝ := F.mass (.finite v)

namespace Body
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]

/-- Aggregated reduction gap (triple gap), at a duration. -/
def miss {V : Type} {wt : V → ℝ} (B : Body Y wt) (S : Finset V)
    (t : ℝ) (k a b : Y) : ℝ :=
  ∑ v ∈ S, wt v * H2.gap (B.red v t a ⊓ B.red v t b) (B.red v t k)

variable {F : Level} (B : Body Y (shares F))

open OrderDual

/-- Primary tests suffice for the actual criteria. -/
structure Checked (L : LocTests Yᵒᵈ) : Prop where
  cost {x c} : L.costLe (toDual x) c → B.cost x ≤ ↑c
  span {s} (hs : Sector.Here s F) {k a b}
    (h : L.span s (toDual k) (toDual a) (toDual b)) :
    ∀ v ∈ s.district F, ∀ t, 0 ≤ t →
      B.red v t a ⊓ B.red v t b ≤ B.red v t k
  le {s} (hs : Sector.Here s F) {d} (hd : 0 < d) {a b}
    (h : L.le s d (toDual a) (toDual b)) :
    ∀ v ∈ s.district F, B.red v d b ≤ B.red v d a

/-- Realization of cuts in zoom units (one depth unit corresponds to Δ
raw duration units). `cast` relates cuts to rational cuts of a neutral
bundle T; order reversed. Partial; we only need to realize finite-cost
cuts and to calculate local reduction gaps there. -/
structure Glass (Δ : ℝ) where
  A : Arith.{0}
  depth : Pole → Depth A
  qualities : Qualities A
  field : Mat.Data depth F
  T : A.C
  [neutral : Neutral T]
  cast : Y → Cut T → Prop
  clone : ∃ d : Clone.Desk (Gauss.TensorCat.of A.G),
    d.Covers (A.η.obj T) (fun U => ∃ y, cast y U)
  rank : RoomLink (fun y => cast (ofDual y))
  empty : cast ⊥ ⊤
  rational {y K} : cast y K → Rational K
  sells {y c} (h : B.cost y ≤ ((c * Δ : ℝ) : WithTop ℝ)) :
    ∃ K, cast y K ∧ -cutDeg K ≤ c
  gap {k a b K U V} (hk : cast k K) (ha : cast a U) (hb : cast b V)
    {s} (hs : Sector.Here s F) {t : ℝ} (ht : 0 ≤ t) :
    (depth (t • s.pole)).miss K U V = B.miss (s.district F) (t * Δ) k a b / Δ

attribute [instance] Glass.neutral

def Acceptable : Prop := ∀ Δ, 0 < Δ → Nonempty (B.Glass Δ)

end Body

namespace Microscope

variable {u : Ultrafilter ℕ} {p : Plate u}
variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] (M : Microscope Y p)

/-- Representatives of cuts. -/
abbrev Cuts := ∀ i, M.Piece i

variable [∀ n, MetricSpace (Y n)] [∀ n, LengthLattice (Y n)]
  {F : ℕ → Level}
  (B : ∀ n, Body (Y n) (shares (F n)))

abbrev priced (x : M.Cuts) (c : ℝ) : Prop :=
  M.CostLE (fun n => (B n).cost) x c

def miss (s : Sector) (t : ℝ) (k a b : M.Cuts) (i) :=
  (M.row i).w * ((B (p.n i)).miss (s.district (F (p.n i))) (t * (M.row i).Δ)
    (k i) (a i) (b i) / (M.row i).Δ)

namespace Film
variable {M} (R : M.Film)
open OrderDual

/-- A microscope realization. -/
structure Monitor where
  A : Arith.{0}
  [shifts : Shifts A]
  provider : Provider A
  T : A.C
  neutral : Neutral T
  cast : R.T → Cut T → Prop
  clone : ∃ d : Clone.Desk (Gauss.TensorCat.of A.G),
    d.Covers (A.η.obj T) (fun U => ∃ y, cast y U)
  pick : R.T → Cut T
  rank : RoomLink (fun y => cast (ofDual y))
  empty : cast ⊥ ⊤
  sells {x c} (h : M.priced B x c) :
    cast (R.q x) (pick (R.q x)) ∧
    (cutTests T).costLe (pick (R.q x)) c
  gap {k a b ck ca cb}
    (hk : M.priced B k ck) (ha : M.priced B a ca) (hb : M.priced B b cb)
    (s) {t} (ht : 0 ≤ t) :
    Tendsto (M.miss B s t k a b) ↑p.v
      (𝓝 ((A.sector s t).miss (pick (R.q k)) (pick (R.q a)) (pick (R.q b))))

attribute [instance] Monitor.shifts

end Film
end Microscope
end BSD.H.Restrict

end OAI.NumberTheory.BirchSwinnertonDyer
