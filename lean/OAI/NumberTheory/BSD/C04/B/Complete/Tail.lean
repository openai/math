module

public import OAI.NumberTheory.BSD.C04.RF.Defs
public import OAI.NumberTheory.BSD.C03.LimitComplete.Defs
public import OAI.NumberTheory.BSD.C03.LocalStage

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04

/-- Proposed evaluation kernels on the tape from width `B.m` onward
(values below this range ignored), satisfying rank, compatibility,
degree, and local period, crossing and radix-depth conditions. -/
structure IsTail {A : AC} [A.Tensor] {pr : Set Nat.Primes}
    (V : PlaceEnv A pr) (C : ℝ) (T : RadDiag A pr)
    (K : Box → ∀ w, (T.obj w).Cut) : Prop where
  tape : T.IsTape
  good (B : Box) {w} (hw : B.m ≤ w) : (T.obj w).Good (K B w)
  rank (B : Box) {w} (hw : B.m ≤ w) :
    (T.obj w).rank - len (K B w) = (T.obj 1).rank * B.m
  mono {B D : Box} (h : D ≤ B) {w} (hw : B.m ≤ w) : K B w ≤ K D w
  rad (B : Box) (p : pr) {a b} (ha : B.m ≤ a) (hab : a ≤ b) :
    (T.rad p hab).fiber.map (K B a) ≤ K B b
  price (B : Box) {w} (hw : B.m ≤ w) :
    -(T.obj w).price (K B w) ≤ (T.obj 1).rank * B.budget C w
  period (p : pr) {s : Finset Band} (hs : (s : Set Band).Pairwise Band.Apart)
      (fits : ∃ x, ∀ I ∈ s, x ≤ I.lo ∧ I.hi ≤ x + logp p)
      {h : ℝ} (hh : 0 < h) {w : ℝ} (hw : h * logp p ≤ w) {t : ℝ} (ht : 0 < t) :
    Finset.univ.SupIndep fun i : s => OrderDual.toDual
      ((V.place p).specL t (T.obj w) (K ⟨i,h,hh⟩ w))
  cross (p : pr) {B D : Box} {t : ℝ} (ht : 0 < t) (h : CrossSpec p t B D) :
    ∀ᶠ w in atTop, (V.place p).spec t (T.obj w) (K B w) ≤
      (V.place p).spec t (T.obj w) (K D w)
  lower (p : pr) (B : Box) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
      (hd : B.h * logp p < b - a) :
    (V.place p).spec (B.depthLo p (b-a)) (T.obj b) (T.rad p hab).fiber.range ≤
      (V.place p).spec (B.depthLo p (b-a)) (T.obj b) (K B b)

/-- Data to add to a tape to make a restriction diagram. -/
structure Completion {A : AC} {pr : Set Nat.Primes} (T : RadDiag A pr) where
  row : Box → RadDiag A pr
  eval (B : Box) (w : ℝ) : T.obj w ⟶ᵦ (row B).obj w
  res {B D : Box} (h : D ≤ B) (w : ℝ) : (row B).obj w ⟶ᵦ (row D).obj w

@[implicit_reducible]
def Completion.diag {A : AC} {pr : Set Nat.Primes} {T : RadDiag A pr}
    (S : Completion T) : RDiag A pr :=
  RDiag.mk T S.row S.eval S.res

class CompletionAPI : Prop where
  complete {A : AC} [A.Tensor] [A.ChainComplete] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {C : ℝ} {T : RadDiag A pr}
      {K : Box → ∀ w, (T.obj w).Cut} (H : IsTail V C T K) :
    ∃ S : Completion T, S.diag.Full V ∧ S.diag.DegreeBound C ∧
      ∀ (B : Box) (w : ℝ), B.m ≤ w → (S.eval B w).fiber.ker = K B w

end OAI.NumberTheory.BSD.C04
