module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PairMap
public import OAI.NumberTheory.Langlands.BlochKato.Price.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Pads

/-!
# Compatible realizations and path interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac

variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K]
  {T : Set ℝ}

/-- Compatible-realization data except for prices. -/
structure Route (C : Venue O) (P : Pre O K T) where
  A (i : T) : (∃ a : T, a < i) → TFun C (P.venue i)
  B (i : T) : (∃ b : T, i < b) → TFun C.ac.op (P.venue i)
  linearA (i h) : VLinear (A i h)
  linearB (i h) : VLinear (C := C.op) (B i h)
  pair {i j : T} (h : i < j) : PairMap P i j (B i ⟨_, h⟩) (A j ⟨_, h⟩)
  cap (m : T) : (∃ a : T, a < m) → (∃ b : T, m < b) → C → (P.S m).R
  cap_fits (m l r X) :
    (P.S m).e * cap m l r X = cap m l r X ∧
    cap m l r X * (P.S m).t (spot (A m l X)) (spot (B m r X.op)) = cap m l r X
  contract {i m j : T} (h : i < m) (g : m < j) (X : C) :
    P.act m (cap m ⟨_, h⟩ ⟨_, g⟩ X)
      (P.t ((pair h).val (aid X)) ((pair g).val (aid X))) =
    P.pads i j (spot (B i ⟨_, h⟩ X.op)) (spot (A j ⟨_, g⟩ X)) ((pair (h.trans g)).val (aid X))

variable {C : Venue O} {P : Pre O K T}

/-- Prices on identities on each pair, and on all arrows on the long pair. -/
structure Route.Extends (R : Route C P) (q : Charge P) (r : Rank C) (s : ℝ) : Prop where
  dim {i j : T} (h : i < j) (X : C) :
    q.h ((R.pair h).val (aid X)) = (r.dim X : ℝ) ^ (s * ((j : ℝ) - i))
  long (h0 : 0 ∈ T) (h1 : 1 ∈ T) {X Y : C} (f : Mor X Y) :
    q.h ((R.pair (show (⟨0, h0⟩ : T) < ⟨1, h1⟩ from Subtype.mk_lt_mk.mpr zero_lt_one)).val f) =
      (r.val f : ℝ) ^ s

class PathAPI : Prop where
  finite {O : Type} [CommRing O] (C : Venue O) (r : Rank C)
      {T : Set ℝ} (hsub : T ⊆ Set.Icc 0 1) (h0 : 0 ∈ T) (h1 : 1 ∈ T) (hfin : T.Finite) :
    ∃ (P : Pre O O T) (q : Charge P) (R : Route C P), R.Extends q r 1
  ground {k : Type} [NormedField k] [IsUltrametricDist k]
      (C : Venue (o k)) (r : Rank C)
      {s : ℝ} (hs : 0 < s) (hp : r.Pays s)
      {T : Set ℝ} (hsub : T ⊆ Set.Icc 0 1) (h0 : 0 ∈ T) (h1 : 1 ∈ T) :
    ∃ (D : Room k T) (R : Route C D.toPre), R.Extends D.charge r s

namespace Route

variable {D : Venue O}

def before (R : Route C P) (F : TFun D C) (l : VLinear F) : Route D P where
  A i h := F.seq (R.A i h)
  B i h := F.op.seq (R.B i h)
  linearA _ _ := l.seq (R.linearA _ _)
  linearB _ _ := l.op.seq (R.linearB _ _)
  pair h := (R.pair h).before F
  cap m a b X := R.cap m a b (F X)
  cap_fits m a b X := R.cap_fits m a b (F X)
  contract h g X := by
    rw [PairMap.val_before, PairMap.val_before, PairMap.val_before, AF.map_aid]
    exact R.contract h g (F X)

lemma before_val (R : Route C P) (F : TFun D C) (l : VLinear F)
    {i j : T} (h : i < j) {X Y : D} (f : Mor X Y) :
    ((R.before F l).pair h).val f = (R.pair h).val (F.map f) := rfl

lemma Extends.before {R : Route C P} {q r s} (e : R.Extends q r s)
    (F : TFun D C) (l : VLinear F) {t : Rank D} (keeps : t.Keeps r F) :
    (R.before F l).Extends q t s where
  dim h X := by rw [before_val, AF.map_aid, e.dim, keeps.dim]
  long h0 h1 _ _ f := by rw [before_val, e.long, keeps]

end Route

namespace Route

variable (R : Route C P) (q : Charge P)

/-- Price law on a pair. -/
def Shows {i j : T} (h : i < j) (r : Rank C) (d : ℝ) : Prop :=
  ∀ ⦃X Y : C⦄ (f : Mor X Y), q.h ((R.pair h).val f) = (r.val f : ℝ) ^ d

def Prices (r : ℝ → ℝ → Rank C) (s : ℝ) : Prop :=
  ∀ ⦃i j : T⦄ (h : i < j), R.Shows q h (r i j) (s * ((j : ℝ) - i))

end Route

/-- The room admits the compatible realization data. -/
def Room.Hosts {k : Type} [NormedField k] [IsUltrametricDist k]
    (D : Room k T) (C : Venue (o k)) (r : ℝ → ℝ → Rank C) (s : ℝ) : Prop :=
  ∃ R : Route C D.toPre, R.Prices D.charge r s

structure Knots (T : Set ℝ) : Prop where
  sub : T ⊆ Set.Icc 0 1
  zero : 0 ∈ T
  one : 1 ∈ T

end OAI.NumberTheory.Langlands.BlochKato.Price
