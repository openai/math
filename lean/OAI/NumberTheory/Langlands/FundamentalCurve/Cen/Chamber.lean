module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Rim
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Cap

/-!
# Two active seats

On freezing all but two vertices we get two independent wings and the pair rim.
Here are the rank `val` and its high-query formula. Both active seats will use
the distinguished tape M.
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

structure Chamber (s : Sample p G) (T : Room R) where
  y : Wing s T
  x : Wing s T
  E : Finset (Pattern G T)

/-- Activate a seat at an actual width. -/
abbrev Source.seat (M : Source s) (a : ℝ) : Slot s := ⟨M,a⟩

open Ctx

def rotate (T U V : Room R) : Iso ((T.pair U).pair V) ((T.pair V).pair U) :=
  (Iso.assoc ..).trans (((Iso.refl T).pair (.braid U V)).trans (Iso.assoc ..).symm)

variable {T U V : Room R}

abbrev base (T U V : Room R) : T.Emb ((T.pair U).pair V) :=
  (Emb.inl ..).trans (.inl ..)

abbrev mid (T : Room R) (x : Slot s) (V : Room R) : Guest s ((T.pair x.room).pair V) :=
  (rear T x).map (.inl ..)

namespace Chamber

variable (C : Chamber s T)

def flip : Chamber s T := ⟨C.x,C.y,Rim.flip C.E⟩

def eval (a : T.Emb U) (g h : Guest s U) (P : LProfile G) : U.space.Cut :=
  C.y.eval a g ⊓ C.x.eval a h ⊓ rimCut a g h C.E P

lemma cyl_eval (a : T.Emb U) (g h : Guest s U) (P : LProfile G) (b : U.Emb V) :
    cyl b (C.eval a g h P) = C.eval (a.trans b) (g.map b) (h.map b) P := by
  simp [eval, Wing.cyl_eval, Rim.cyl_cut]

def cut (y x : Slot s) (P : LProfile G) :
    ((T.pair x.room).pair y.room).space.Cut :=
  C.eval (base ..) (rear _ y) (mid T x _) P

/-- Rank divided by **one** multiplier. -/
def val (M : Source s) (a b : ℝ) (P : LProfile G) : ℝ :=
  rk (C.cut (M.seat a) (M.seat b) P) / M.k.mult

lemma nonneg (M : Source s) (a b : ℝ) (P : LProfile G) :
    0 ≤ C.val M a b P :=
  div_nonneg (rk_nonneg _) M.mu_pos.le

/-- Part of the opposite cut independent of rim. -/
def core (x : Slot s) (z : TimeGroup G) : (T.pair x.room).space.Cut :=
  cyl (.inl ..) (C.y.opp z) ⊓ C.x.cut x

def opp (x : Slot s) (P : LProfile G) (z : TimeGroup G) :
    (T.pair x.room).space.Cut :=
  C.core x z ⊓
    (cyl (.inr ..) (x.kernel (P.right z)) ⊓
      C.E.inf (fun q => q.mask.val.boxPlus (x.kernel ((P + q.Q).right z))))

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]

lemma eval_flip (a : T.Emb U) (g h : Guest s U) (P : LProfile G) :
    C.flip.eval a g h P.rev = C.eval a h g P := by
  simp only [eval, flip, Rim.cut_flip]
  rw [inf_comm (C.x.eval a g) (C.y.eval a h)]

lemma val_flip (M : Source s) (a b : ℝ) (P : LProfile G) :
    C.flip.val M a b P.rev = C.val M b a P := by
  rw [val, val, cut, eval_flip, ← rk_cyl_iso (rotate T (M.seat b).room (M.seat a).room),
    cyl_eval]
  rfl

def wing (x : Slot s) (P : LProfile G) : Wing s (T.pair x.room) :=
  ((C.y.map (.inl ..)).merge (.single (.off ⟨_,C.x.cut_rat x⟩))).merge
    (.rim _ (rear T x) (Emb.disjoint_inl_inr _ _) C.E P)

lemma eval_wing (x : Slot s) (P : LProfile G)
    (a : (T.pair x.room).Emb U) (g : Guest s U) :
    (C.wing x P).eval a g =
      C.eval ((Emb.inl ..).trans a) g ((rear T x).map a) P := by
  simp [wing, eval, Atom.eval, Wing.cut, Wing.cyl_eval]

lemma cut_wing (y x : Slot s) (P : LProfile G) :
    (C.wing x P).cut y = C.cut y x P :=
  C.eval_wing ..

lemma opp_wing (x : Slot s) (P : LProfile G) (z : TimeGroup G) :
    (C.wing x P).opp z = C.opp x P z := by
  have bs (X : T.space.Cut) (Y : x.space.Cut) :
      X.boxPlus Y = cyl (.inr ..) Y ⊔ cyl (.inl ..) X := by rw [box_cyl, sup_comm]
  simp [wing, Wing.opp_rim, Atom.opp, rear, opp, core, bs]

variable [HighAPI]
  (hn : T.Neutral) (M : Source s) (a b : ℝ) (P : LProfile G)
include hn

lemma query :
    Tendsto (fun z => cap z (T.pair (M.seat b).room).space (C.opp (M.seat b) P z) a)
      (high G) (𝓝 (C.val M a b P)) := by
  simpa only [opp_wing, cut_wing] using!
    (laws s).query (hn.pair (M.seat b).neutral) (C.wing _ P) (M.seat a)

lemma back :
    Tendsto (fun z => cap z (T.pair (M.seat a).room).space
        (C.flip.opp (M.seat a) P.rev z) b) (high G) (𝓝 (C.val M a b P)) := by
  simpa only [val_flip] using C.flip.query hn M b a P.rev

end Chamber

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
