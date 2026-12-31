module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Chamber

/-!
# Shuttle: a third seat connecting both ends of a chamber

We need this rank only to equate **limits** of opposite capacities viewed two
ways. One opposite has a kernel in the shuttle seat and a bond with it; the
other opposite has a different kernel and the other bond. These limits don't
require the shuttle cut to be transportable under any action.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

open Ctx

/-- Room with two extra seats. For opposite-query expressions the last seat will
be the shuttle u. -/
abbrev Porch (T : Room R) (x u : Slot s) := (T.pair x.room).pair u.room

/-- Swap second and fourth positions. -/
def swing (T X U Y : Room R) :
    Iso (((T.pair X).pair U).pair Y) (((T.pair Y).pair U).pair X) :=
  ((rotate T X U).pair (.refl Y)).trans <|
    (rotate (T.pair U) X Y).trans ((rotate T U Y).pair (.refl X))

/-- Bond on the two extra seats, from the first into the second. -/
abbrev tail (T : Room R) (x u : Slot s) (H : LProfile G) :
    (Porch T x u).space.Cut :=
  bond (mid T x _) (rear _ u) H

namespace Chamber

variable {T V : Room R} (C : Chamber s T)
  (x u : Slot s) (F H : LProfile G)

/-- Opposite with the shuttle, when querying y. Chamber always takes common
profile zero. F on y → u, H on x → u. -/
def tandem (z : TimeGroup G) : (Porch T x u).space.Cut :=
  (C.opp x 0 z).tensor (u.kernel (F.right z)) ⊓ tail T x u H

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]

def shuttle : Wing s (Porch T x u) :=
  (((C.wing x 0).map (.inl ..)).merge (.demand (rear _ u) F)).merge
    (.single (.off ⟨tail T x u H, bond_rational ..⟩))

lemma opp_shuttle (z : TimeGroup G) :
    (C.shuttle x u F H).opp z = C.tandem x u F H z := by
  simp [shuttle, Atom.opp, opp_wing, tandem, tensor_cyl, rear]

lemma eval_shuttle (a : (Porch T x u).Emb V) (g : Guest s V) :
    (C.shuttle x u F H).eval a g =
      let h := (mid T x _).map a
      let k := (rear _ u).map a
      C.eval ((base ..).trans a) g h 0 ⊓ bond g k F ⊓ bond h k H := by
  simp [shuttle, eval_wing, Atom.eval, tail, cyl_bond]
  rfl

lemma shuttle_flip (y : Slot s) :
    rk ((C.flip.shuttle y u H F).cut x) = rk ((C.shuttle x u F H).cut y) := by
  rw [← rk_cyl_iso (swing T y.room u.room x.room), Wing.cut, Wing.cyl_eval,
    Wing.cut, eval_shuttle, eval_shuttle]
  dsimp only
  have hh {V : Room R} (a : T.Emb V) (g h : Guest s V) :
      C.flip.eval a g h 0 = C.eval a h g 0 := by
    simpa using C.eval_flip a g h 0
  rw [hh, inf_right_comm]
  rfl

section
variable (D : Chamber s T) (M : Source s) (a b : ℝ)
  (v : Slot s) (P Q : LProfile G)

/-- Common query result. -/
def toll : ℝ :=
  rk ((D.shuttle (M.seat b) v P Q).cut (M.seat a)) / M.k.mult

variable [HighAPI]

lemma front_toll (hn : T.Neutral) :
    Tendsto (fun z => cap z (Porch T (M.seat b) v).space
      (D.tandem (M.seat b) v P Q z) a)
      (high G) (𝓝 (D.toll M a b v P Q)) := by
  simpa only [opp_shuttle] using! (laws s).query
    ((hn.pair (M.seat b).neutral).pair v.neutral) (D.shuttle _ _ P Q) (M.seat a)

lemma back_toll (hn : T.Neutral) :
    Tendsto (fun z => cap z (Porch T (M.seat a) v).space
      (D.flip.tandem (M.seat a) v Q P z) b)
      (high G) (𝓝 (D.toll M a b v P Q)) := by
  simpa only [toll, shuttle_flip] using D.flip.front_toll M b a v Q P hn

end

lemma tandem_base (z : TimeGroup G) :
    C.tandem x u 0 H z =
      cyl (.inl ..) (C.opp x 0 z) ⊓ tail T x u H := by
  simp [tandem, tensor_cyl, show LProfile.right 0 z = 0 by ext; rfl]

lemma tandem_free (z : TimeGroup G) :
    C.tandem x u F 0 z = (C.opp x 0 z).tensor (u.kernel (F.right z)) := by
  simp [tandem, tail]

end Chamber

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
