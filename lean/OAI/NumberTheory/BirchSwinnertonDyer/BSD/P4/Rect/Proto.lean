module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Hdr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Multiknot.Multiknot


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

/-- Pool axes apart from a footprint. -/
structure FreshZone (P : Pool C) (s : Set ℝ) : Prop where
  axes : s ⊆ C.model.axes
  free : Disjoint P.active s

/-- A scalar tower. -/
structure Stem (C : Context) where
  z : ℕ → Raw C.R.A
  res : ∀ {n k}, k ≤ n → ((z n).rational ⟶ (z k).rational)

namespace Stem

variable (S T : Stem C) (P : Pool C) (Y : Primary)

abbrev q (n : ℕ) := (S.z n).rational

structure Alive (s : Set ℝ) : Prop where
  over {n} : 0 < n → (S.z n).over (C.inBlock s)
  res_over {n k} (hk : 0 < k) (l : k ≤ n) : (S.res l).over (C.inBlockQ s)
  id {n} (hn : 0 < n) : S.res (le_refl n) = 𝟙 _
  comp {n j k} (hk : 0 < k) (l : j ≤ n) (m : k ≤ j) :
    S.res l ≫ S.res m = S.res (m.trans l)

lemma Alive.mono {S : Stem C} {s t} (i : s ⊆ t) (a : S.Alive s) : S.Alive t :=
  { a with
    over := fun h _ _ => C.inBlock_mono i (a.over h ..)
    res_over := fun h l _ _ => C.inBlockQ_mono i (a.res_over h l ..) }

def hold (X : Raw C.R.A) : Stem C := ⟨fun _ => X, fun _ => 𝟙 _⟩

def down (n k : ℕ) : S.q n ⟶ S.q k :=
  if h : k ≤ n then S.res h else 0

/-- Summands numbered by positive grades. -/
abbrev Index := ↥(Finset.Icc 1 Y.height)

lemma pos {Y : Primary} (j : Index Y) : 0 < (j : ℕ) := (Finset.mem_Icc.mp j.2).1
lemma high {Y : Primary} (j : Index Y) : (j : ℕ) ≤ Y.height := (Finset.mem_Icc.mp j.2).2

/-- Integral prototype. Depends only on `S.z`. -/
def reed : Raw C.R.A :=
  Multiknot.sum (fun i : Index Y => S.z i) (fun i => P.chip Y i)

abbrev prototype := (S.reed P Y).rational

def bladeZ (i : Index Y) : Knot (S.z i) (P.D Y) (S.reed P Y) :=
  Multiknot.blade (fun i : Index Y => S.z i) (fun i => P.chip Y i) i

def blade (i : Index Y) : Knot (S.q i) (P.D Y).rational (S.prototype P Y) :=
  (S.bladeZ P Y i).push _

abbrev bladeF (p : Nat.Primes) (i : Index Y) :
    Knot ((S.q i).toFinite p) ((P.D Y).finite p) ((S.prototype P Y).toFinite p) :=
  (S.blade P Y i).push _

def listen (p : Nat.Primes) (k : ℕ)
    (u : (P.D Y).finite p ⟶ (Raw.unit C.R.A).finite p) :
    (S.prototype P Y).toFinite p ⟶ (S.q k).toFinite p :=
  ∑ i, (S.bladeF P Y p i).map (Knot.waist _ _) ((S.down i k).toFinite p) u

/-- Reading at a positive grade against a row killing lower filtration steps. -/
def row (p : Nat.Primes) (k : ℕ) (u : Module.Dual ℚ_[p] (Y.dR p)) :=
  S.listen P Y p k ((P.jetD Y p).row u)

section shot
variable {n : ℕ} {M : Raw C.R.AQ}

/-- A column landing in prototype. -/
def pour {A : Raw C.R.AQ} (H : Knot (S.q n) A M) (u : A ⟶ (P.D Y).rational) :
    M ⟶ S.prototype P Y :=
  ∑ j, H.map (S.blade P Y j) (S.down n j) u

variable (H : Knot (S.q n) (P.D Y).rational M)

/-- Projection from full jets at adequate thickness, in knot coordinates. -/
def shot : M ⟶ S.prototype P Y := S.pour P Y H (𝟙 _)

abbrev Hooks (n : ℕ) := ∀ {k}, k ≤ n → (S.q k ⟶ S.q n)

/-- Section to `shot` using scalar sections. -/
def rack (h : Y.height ≤ n) (v : S.Hooks n) : S.prototype P Y ⟶ M :=
  ∑ j, (S.blade P Y j).map H (v ((high j).trans h)) (𝟙 _)

end shot

abbrev Links := ∀ j, S.q j ⟶ T.q j

/-- Diagonal action. -/
def link (f : S.Links T) : S.prototype P Y ⟶ T.prototype P Y :=
  ∑ j, (S.blade P Y j).map (T.blade P Y j) (f j) (𝟙 _)

variable {Y} {V : Primary}

def tread (f : P.D V ⟶ P.D Y) : S.prototype P V ⟶ S.prototype P Y :=
  ∑ i, S.pour P Y (S.blade P V i) f.rational

/-- Coefficient change. -/
def hand (g : V ⟶ Y) := S.tread P (P.mapD g)

end Stem
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
