module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Chimes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HT

/-!
Transferring ring identities for the window windings.

A finite family of (cuffed) letters on finite windows of log time. A Tune
interprets them and batch scalars in some ring. Goal: all identities
true on *chiming* tuples should hold here. A sufficient condition:
additive signals, generating the rectangular pieces, and intertwining
the operators with evaluations on such tuples.

The proof only uses the class of identities natural with respect to
bridges (subrings of product), which includes all ring expressions.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Scale Studio Pixel Filter

structure Tune (I : ℕ → Type) (J L B : Type) where
  cash : Aqp I → B
  key : J → L → B

variable {I : ℕ → Type} {J L : Type} {A B : Type} [Ring A] [Ring B]

namespace Tune

def map (t : Tune I J L A) (f : A →+* B) : Tune I J L B where
  cash a := f (t.cash a)
  key j i := f (t.key j i)

structure Related (r : Bridge A B) (s : Tune I J L A) (t : Tune I J L B) : Prop where
  cash a : r.rel (s.cash a) (t.cash a)
  key j i : r.rel (s.key j i) (t.key j i)

abbrev Form (I : ℕ → Type) (J L : Type) :=
  ⦃A : Type⦄ → [Ring A] → Tune I J L A → A

def Natural (P : Form I J L) : Prop :=
  ∀ ⦃A B : Type⦄ [Ring A] [Ring B] (r : Bridge A B) ⦃s t⦄,
    Related r s t → r.rel (P s) (P t)

lemma Natural.map {P : Form I J L} (h : Natural P)
    (s : Tune I J L A) (f : A →+* B) :
    f (P s) = P (s.map f) :=
  h (Bridge.graph f) ⟨fun _ => rfl, fun _ _ => rfl⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable (l : LieQuotient K) (q : RowSeq I Nat.Primes)
    (c : J → HT I) (α : L → TimeGroup K → ℝ)

def model (n) (i : I n) (z : J → TimeGroup K) : Tune I J L ℝ where
  cash a := a.1 n i
  key j k := cuffed (reps (c j) n i) (α k) (z j)

structure Identity (P Q : Form I J L) : Prop where
  left : Natural P
  right : Natural Q
  holds : ∀ᶠ n in uf.f, ∀ i z, Chimes l (q n i) (fun j => reps (c j) n i) z →
    P (model c α n i z) = Q (model c α n i z)

def RingsTrue (t : Tune I J L B) : Prop :=
  ∀ P Q, Identity l q c α P Q → P t = Q t

variable {l q c α}

lemma RingsTrue.map {t : Tune I J L A} (h : RingsTrue l q c α t) (f : A →+* B) :
    RingsTrue l q c α (t.map f) := by
  intro P Q id
  rw [← id.left.map, ← id.right.map, h P Q id]

end Tune

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
