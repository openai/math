module

public import OAI.NumberTheory.Langlands.Requests
public import OAI.NumberTheory.Langlands.BsRows
public import OAI.NumberTheory.Langlands.Degree.HN2
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLMS
public import OAI.NumberTheory.Langlands.LabelSize

/-!
# Realizing a finite measurement scene by a strong arithmetic extension

Sufficiency, Paper 1 Q:realize.
`QAPI` says any good `QProblem` has a solution (`QAPI.all`). Also
a size-bounded solution covering any given small data (`QAPI.small`).

`QExtendAPI`: simpler auxiliary for Q:eval, extending one old local
by any embedding, without requests. Separate class for dependency minimization.

Closure theorems: see QClosure for `qAPI`, QExtendClosure for `qExtendAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Cardinal

/-- Infinitely many pairwise coprime places; no choice or disjointness
from the measured places needed. Preserved by extensions. -/
def Arith.Abounds (R : Arith) : Prop :=
  ∃ v : ℕ → R.Place, Pairwise fun i j => (v i).Coprime (v j)

section
variable [LMS.CompletionTheory.{0}]
  {R S : Arith} [Full R] [BsClosed R]
  {G : SG.{0, 0}} (L : LabelCat R.Bs G) [L.Law]
  {I : Type} (v : I → R.Place)

/-- Extension problem at places v, sensor label category L.
Example: use as M the Tits system of T, then e is induced by old.
The budget only involves M, e, sun and HN on Bs, see Requests. -/
structure QProblem where
  T : I → LMS L.cat
  M : I → LMS L.cat
  old (i) : ((v i).system.pull R.bs.inclR).Embedding ((T i).pull L.inclR)
  e (i) : (R.generic.pull R.bs.inclR).Embedding ((M i).pull L.inclR)
  sun (i) : (M i).Solar (T i)
  q : Requests L M

namespace QProblem

variable {L v} (P : QProblem L v)

structure Good [HaveCanSpec] [Fintype I] : Prop where
  weight (i) : (v i).weight = 1
  coprime : Pairwise fun i j => (v i).Coprime (v j)
  cone (i) : (P.M i).Cone
  agrees (i) {A} (x : (R.generic.pull R.bs.inclR) A) :
    P.sun i (P.e i x) = P.old i ((v i).canSun x)
  budget : P.q.Budget P.e (fun A => A.asB.ofScore A.asB.bdl.degree.hn2) P.sun

/-- Solution in extension m (strength, coverage and fulfillment separate).
The `over` isomorphism compares the labelled row functor to the one induced
by m on old rows, in that order. At the measured places, an isometric
relation (possibly partial), agreeing on old points via `over`. -/
structure Solution (m : Map R S) where
  F : RowFun L.cat S.B
  neutral (s : G) : (F.row (L.sensorRow s)).bdl.Neutral
  over : TI (L.inclR.seq F).toTFun (R.bs.inclR.seq m.bundleR).toTFun
  loc (i) : (P.T i).Rel ((m.place (v i)).system.pull F)
  isometric (i) : (loc i).Isometric
  old (i) {A} (x : ((v i).system.pull R.bs.inclR) A) :
    (loc i).has (P.old i x) <| (m.place (v i)).system.act
      ((L.inclR.seq F).bridge _ over (RowFun.grade_unique_bdl ..) A).symm (m.loc rfl x)

namespace Solution

variable {P} {m : Map R S} (σ : P.Solution m) (i : I) {A : Row L.cat}

def Covers (x : P.T i A) : Prop :=
  ∃ y, (σ.loc i).has x y

/-- Denote the realized point when covered. -/
def point (x : P.T i A) : ((m.place (v i)).system.pull σ.F) A :=
  Classical.epsilon ((σ.loc i).has x)

variable {i}

theorem has {x : P.T i A} (h : σ.Covers i x) : (σ.loc i).has x (σ.point i x) :=
  Classical.epsilon_spec h

theorem point_eq {x : P.T i A} {y} (h : (σ.loc i).has x y) :
    σ.point i x = y :=
  dist_eq_zero.mp <| (σ.isometric i (σ.has ⟨_, h⟩) h).symm.trans (dist_self _)

variable [HaveCanSpec] [Full S]

/-- The point X can be realized by a single flag with cost ≤ c.
Every nonnegative time covered and mapped by loc. -/
def Realizes {s : G} (X : ∀ i, P.M i (L.sensorRow s)) (c : ℝ) : Prop :=
  ∃ x : S.generic (σ.F.row (L.sensorRow s)), S.rowCost x ≤ c ∧
    ∀ i t, 0 ≤ t → (σ.loc i).has (P.sun i (dilate t (X i)))
      ((m.place (v i)).canSun (dilate t x))

end Solution
end QProblem
end

class QAPI : Prop where
  all [LMS.CompletionTheory.{0}] [HaveCanSpec]
    {R : Arith} [Full R] [Trimmed R] [BsClosed R]
    {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
    {I : Type} [Fintype I] [Nonempty I] {v : I → R.Place}
    (hr : R.Abounds) {P : QProblem L v} (hp : P.Good) :
    ∃ S : Arith, ∃ _ : Full S, Trimmed S ∧
      ∃ m : Map R S, m.Strong ∧ ∃ σ : P.Solution m,
        (∀ i A x, σ.Covers i (x : P.T i A)) ∧
        ∀ s X c, P.q.cap s X c → σ.Realizes X c
  small [LMS.CompletionTheory.{0}] [HaveCanSpec]
    {R : Arith} [Full R] [Trimmed R] [BsClosed R]
    {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
    {I : Type} [Fintype I] [Nonempty I] {v : I → R.Place}
    (hr : R.Abounds) {P : QProblem L v} (hp : P.Good)
    {κ} (hk : LargeCard κ) (hR : R.SizeLE κ) (hG : G.SizeLE κ)
    (sites : ∀ i A, Set (P.T i A)) (req : ∀ s : G, Set (∀ i, P.M i (L.sensorRow s)))
    (hs : ∀ i A, #(sites i A) ≤ κ) (hq : ∀ s, #(req s) ≤ κ) :
    ∃ S : Arith, ∃ _ : Full S, Trimmed S ∧ S.SizeLE κ ∧
      ∃ m : Map R S, m.Strong ∧ ∃ σ : P.Solution m,
        (∀ i A x, x ∈ sites i A → σ.Covers i x) ∧
        ∀ s X c, X ∈ req s → P.q.cap s X c → σ.Realizes X c

class QExtendAPI : Prop where
  extend [LMS.CompletionTheory.{0}]
    {R : Arith} [Full R] [Trimmed R] [BsClosed R] (hr : R.Abounds)
    {v : R.Place} {T : LMS R.Bs} (e : (v.system.pull R.bs.inclR).Embedding T) :
    ∃ S : Arith, ∃ _ : Full S, Trimmed S ∧
      ∃ m : Map R S, m.Strong ∧
      ∃ f : T.Embedding ((m.place v).system.pull (R.bs.inclR.seq m.bundleR)),
        ∀ A (x : (v.system.pull R.bs.inclR) A), f (e x) = m.loc rfl x

end OAI.NumberTheory.Langlands.ArithmeticIntersections
