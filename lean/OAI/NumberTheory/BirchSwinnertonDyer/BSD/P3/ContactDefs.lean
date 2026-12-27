module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WindowActions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Read

/-!
Contact estimates: interface to seam comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P2
open scoped ENNReal NNReal


variable {I P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

variable [Finite I] [LinearOrder I]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)
variable {i j : I}
variable (p : Nat.Primes) (ij : Twins i j)

def edgeProjection (X : Sh I T C) (p : Nat.Primes) (i j : I)
    (E : Cut Seam) (s : ℝ≥0) :
    QSlot X [seamCut i j E] ⟶ QSlot X (contactCuts p i j E s) :=
  QSlot.res X _ _ <| by
    simp only [List.mem_singleton]
    rintro _ rfl
    exact QSlot.killed _ (by simp [contactCuts])

def Sounder.fromEdge (hij : i ≠ j) (E : Cut Seam) (s : ℝ≥0) (d : T) :
    S.read [seamCut i j E] (S.regular _) d ⟶ S.contact p hij E s d :=
  (S.gauge _ (S.regular _) _).map _ ((Γmap (edgeProjection X p i j E s)).app d)

/-- Increase is an isomorphism on this contact. -/
def ContactIso (X : Sh I T C) (p : Nat.Primes) (i j : I)
    (E : Cut Seam) (s : ℝ≥0) (u : Cut T) : Prop :=
  ∀ d, IsIso (QSlot.inc (QSlot X (contactCuts p i j E s)) u d)

variable [Q.Additive]

local notation "Op" => TowerEnd X (pairAxes p i j)

/-- Contact properties independent of the Witt action. -/
structure CleanContact : Prop where
  concentrated {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : T) :
    Concentrated (QSlot X (contactCuts p i j E s)) d
  length {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : T) :
    len (S.contact p ij.ne E s d) = c * (s * Real.log p.val) * mass (rev E.val)
  budget {E : Cut Seam} (hE : E.val.Compact) (fee d : T) :
    ∃ (u : Cut T) (B : ℝ), ∀ s : ℝ≥0, ContactIso X p i j E s u ∧
      let D := d + u.val + (window p i s : Cut T).val
      Epi (S.fromEdge p ij.ne E s D) ∧
      Epi (S.fromEdge p ij.ne E s (D + fee)) ∧
      len (kernel (S.fromEdge p ij.ne E s (D + fee))) ≤ B
  rowRank_inc {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : T)
      {κ : Type} [Finite κ] (a : κ → Op)
      (u : Cut T) (hu : ContactIso X p i j E s u) :
    S.rowRank p ij.ne hE s (d + u.val) a = S.rowRank p ij.ne hE s d a
  rank_inc {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : T)
      (a : Op) (u : Cut T) (hu : ContactIso X p i j E s u) :
    S.rank p ij.ne hE s (d + u.val) a = S.rank p ij.ne hE s d a
  rank_edge_add {E F G : Cut Seam} (hE : E.val.Compact) (hF : F.val.Compact)
      (hG : G.val.Compact) (h : E = F + G) (s : ℝ≥0) (d : T)
      (e : Op) (he : IsIdempotentElem e) :
    S.rank p ij.ne hE s d e = S.rank p ij.ne hF s d e +
      S.rank p ij.ne hG s (d - (seamCut i j F : Cut T).val) e
  iso_apart {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0)
      (k : I) (u : Cut P) (hu : apart (windowPole P p 1).val u.val) :
    ContactIso X p i j E s (unaryCut k u)

open Common.Hodge TopologicalSpace

structure WindowActions.Calm {p : Nat.Primes} {R : Type*} [Ring R]
    (W : WindowActions p R) (e : R) : Prop where
  t (x) : Commute (W.t x) e
  time (B) : Commute (W.time B) e

/-- Shift and depth comparison with both axes. The arguments here are
the widened window actions (to reduce verbosity in the resulting laws). -/
structure ShiftContact (L R : WindowActions p Op) : Prop where
  rowRank_shift {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : T)
      {κ : Type} [Finite κ] (a : κ → Op) (ha : ∀ k, L.Calm (a k)) (u : ℝ≥0) :
    S.rowRank p ij.ne hE s (d + (window p i u : Cut T).val) a =
      S.rowRank p ij.ne hE s d a
  rank_shift {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : T)
      (a : Op) (ha : L.Calm a) (u : ℝ≥0) :
    S.rank p ij.ne hE s (d + (window p i u : Cut T).val) a = S.rank p ij.ne hE s d a
  rowRank_nsmul {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : T)
      {κ : Type} [Finite κ] (a : κ → Op) (ha : ∀ k, L.Calm (a k)) (n : ℕ) :
    n * S.rowRank p ij.ne hE s d a ≤ S.rowRank p ij.ne hE (n • s) d a
  rank_nsmul {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : T)
      (e : Op) (he : IsIdempotentElem e) (h : L.Calm e) (n : ℕ) :
    S.rank p ij.ne hE (n • s) d e = n * S.rank p ij.ne hE s d e
  rank_left {E : Cut Seam} (hE : E.val.Compact) (s u : ℝ≥0) (d : T)
      (e : Op) (h : L.Calm e) (B : Set ℝ) (hB : L.time B * e = e)
      (a : TiltInt p) (ha : ∀ t ∈ B, Tilt.v (a : Tilt p) ≤ ↑((u : ℝ) * Real.exp t)) :
    S.rank p ij.ne hE s d e ≤
      S.rank p ij.ne hE (s + u) d (L.t (AInf.teich a) * e)
  rank_right {E : Cut Seam} (hE : E.val.Compact) (s u v : ℝ≥0) (d : T)
      (huv : FrameRule (seamCut j i (revCut E) : Cut T) (window p j v) (window p i u))
      (e : Op) (h : L.Calm e) (h' : R.Calm e) (B : Set ℝ) (hB : R.time B * e = e)
      (a : TiltInt p) (ha : ∀ t ∈ B, Tilt.v (a : Tilt p) ≤ ↑((v : ℝ) * Real.exp t)) :
    S.rank p ij.ne hE s d e ≤
      S.rank p ij.ne hE (s + u) d (R.t (AInf.teich a) * e)
  place {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : T)
      (U V : Clopens (PhasePlace p))
      (h : ∀ x, 0 < E.val x → ∀ u v : PhasePlace p,
        x.g • v.val = u.val → u ∈ U → v ∉ V) :
    S.wire p ij.ne hE s d (L.place U * R.place V) = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
