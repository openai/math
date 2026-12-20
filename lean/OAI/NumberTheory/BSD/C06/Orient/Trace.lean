module
public import Mathlib.Analysis.Quaternion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06

open scoped Quaternion RealInnerProductSpace

universe u

/-- Paired-arrow table. Composition order: `comp a b` means `b` followed by `a`.
No strict categorical structure assumed. -/
structure TraceActs (Tag : Type) where
  /-- Arrows. -/
  Arr : Tag → Tag → Type u
  /-- Identity arrow. -/
  one (i : Tag) : Arr i i
  /-- Compose right-to-left. -/
  comp {i j k : Tag} (a : Arr j k) (b : Arr i j) : Arr i k
  /-- Reverse. -/
  rev {i j : Tag} (a : Arr i j) : Arr j i
  /-- Pairing (half trace convention). -/
  ip {i j : Tag} (a b : Arr i j) : ℝ
  ip_comm {i j : Tag} (a b : Arr i j) : ip a b = ip b a
  ip_rev_rev {i j : Tag} (a b : Arr i j) : ip (rev a) (rev b) = ip a b
  ip_rev {i j : Tag} (a : Arr i j) (b : Arr j i) : ip (rev a) b = ip a (rev b)
  ip_comp {i j k : Tag} (a : Arr j k) (b : Arr i j) (c : Arr i k) :
    ip (comp a b) c = ip b (comp (rev a) c)
  ip_rev_comp {i j k : Tag} (a : Arr j k) (b : Arr i j) (c : Arr k i) :
    ip (rev (comp a b)) c = ip (comp (rev b) (rev a)) c
  ip_assoc {i j k l : Tag} (a : Arr k l) (b : Arr j k) (c : Arr i j) (d : Arr i l) :
    ip (comp (comp a b) c) d = ip (comp a (comp b c)) d
  ip_one_comp {i j : Tag} (a b : Arr i j) : ip (comp (one j) a) b = ip a b
  ip_rev_one {i : Tag} (a : Arr i i) : ip (rev (one i)) a = ip (one i) a
  ip_one_one (i : Tag) : ip (one i) (one i) = 1
  skein {i : Tag} (a b : Arr i i) :
    ip a b + ip a (rev b) = 2 * ip a (one i) * ip b (one i)

namespace TraceActs

/-- Coordinate i. -/
def qi : ℍ := ⟨0, 1, 0, 0⟩

variable {Tag : Type} (T : TraceActs.{u} Tag)

/-- A quaternion realization of the table. -/
structure Rep where
  /-- Value on each arrow. -/
  val {i j : Tag} : T.Arr i j → ℍ
  map_comp {i j k : Tag} (a : T.Arr j k) (b : T.Arr i j) :
    val (T.comp a b) = val a * val b
  map_one (i : Tag) : val (T.one i) = 1
  map_rev {i j : Tag} (a : T.Arr i j) : val (T.rev a) = star (val a)
  inner_val {i j : Tag} (a b : T.Arr i j) : ⟪val a, val b⟫ = T.ip a b

variable {E M : Tag}

/-- Live data in a trace table. In application the tag pair E, M is distinct
and exhaustive; the hypotheses on arrows are listed separately here. -/
structure Live (X : T.Arr E M) (B I : T.Arr M M) : Prop where
  ipX : T.ip X X = 1
  ipB : T.ip B B = 1
  ipI : T.ip I I = 1
  pure : T.ip I (T.one M) = 0
  live : T.ip (T.comp (T.comp I B) (T.rev I)) B < 1

variable {T}

/-- Normalization fixing the three live arrows. -/
structure Rep.Normal (r : T.Rep) (X : T.Arr E M) (B I : T.Arr M M) : Prop where
  valX : r.val X = 1
  valI : r.val I = qi
  pos : 0 < (r.val B).imJ
  zero : (r.val B).imK = 0

/-- Interface of quaternion recovery for live arrows. -/
def Recovery : Prop :=
  ∀ (Tag : Type) (T : TraceActs.{u} Tag) (E M : Tag), E ≠ M → (∀ i, i = E ∨ i = M) →
    ∀ (X : T.Arr E M) (B I : T.Arr M M), T.Live X B I →
      ∃ r : T.Rep, r.Normal X B I

end TraceActs

end OAI.NumberTheory.BSD.C06
