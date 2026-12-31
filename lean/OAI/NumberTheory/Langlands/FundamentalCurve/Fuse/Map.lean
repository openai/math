module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Laws

/-!
# Morphisms and composites on thin fusion quotients

Needed to compare systems of quotients (including e.g. array or biproduct tapes).
Also the compatibility for a composite of two reverse transitions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

variable {A B A' B' : Tape P L}

/-- A linear map between tapes, compatible with evaluation and radices.
Widths subject to the usual validity conventions; all primes in use. -/
structure Map (A A' : Tape P L) where
  tape (u : ℝ) : Mor (A.T u).obj (A'.T u).obj
  slot (X : Box L) (u : ℝ) : Mor (A.S X u).obj (A'.S X u).obj
  ev (X : Box L) {u} : 0 ≤ u →
    tape u ≫ₐ A'.ev X u = A.ev X u ≫ₐ slot X u
  radT (p) {u u'} : 0 ≤ u → u ≤ u' →
    tape u ≫ₐ A'.radT p u u' = A.radT p u u' ≫ₐ tape u'
  radS (p X) {u u'} : u ≤ u' →
    slot X u ≫ₐ A'.radS p X u u' = A.radS p X u u' ≫ₐ slot X u'

def Map.id (A : Tape P L) : Map A A where
  tape _ := aid _
  slot _ _ := aid _
  ev _ _ := by simp
  radT _ _ _ := by simp
  radS _ _ _ := by simp

def chMap (α : Map A A') (β : Map B B') (D X : Box L) (u v : ℝ) :
    Mor (Q A B D X u v).obj (Q A' B' D X u v).obj :=
  desc (q A B D X u v) (β.tape v ⊗ₐ α.slot X u ≫ₐ q A' B' D X u v)

structure ChangeLaws (α : Map A A') (β : Map B B') : Prop where
  ch_q {D : Box L} (X u) {v} (hv : D.mass < v) :
    q A B D X u v ≫ₐ chMap α β D X u v =
      β.tape v ⊗ₐ α.slot X u ≫ₐ q A' B' D X u v
  ch_radA {D : Box L} (p X) {u u' v} (hle : u ≤ u') (hv : D.mass < v) :
    radA A B D p X u u' v ≫ₐ chMap α β D X u' v =
      chMap α β D X u v ≫ₐ radA A' B' D p X u u' v
  ch_radB {D : Box L} (p X u) {v v'} (hv : D.mass < v) (hle : v ≤ v') :
    radB A B D p X u v v' ≫ₐ chMap α β D X u v' =
      chMap α β D X u v ≫ₐ radB A' B' D p X u v v'
  ch_tr {D E X Z} (hd : DualLe D E) (hm : Margin X D Z)
      {u v} (hu : E.mass < u) (hv : D.mass < v) :
    tr A B D E X Z u v ≫ₐ chMap α β D X u v =
      chMap β α E Z v u ≫ₐ tr A' B' D E X Z u v

class CompareAPI : Prop extends BridgeAPI where
  changeMap {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
    {A B A' B' : Tape P L} :
    Ready A → Ready B → Ready A' → Ready B' →
    ∀ (α : Map A A') (β : Map B B'), ChangeLaws α β
  comp {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
    {A B : Tape P L} (hA : Ready A) (hB : Ready B)
    {D E F X Y Z} (hd : DualLe D E) (he : DualLe E F)
    (hx : Margin X D Y) (hy : Margin Y E Z) (hle : X ≤ Z)
    {u v} (hu : E.mass < u) (hv : D.mass < v) (hv' : F.mass < v) :
    q A B F Z u v ≫ₐ Fuse.tr B A E F Y Z v u ≫ₐ Fuse.tr A B D E X Y u v =
      (B.T v).obj ◁ₐ A.res Z X u ≫ₐ q A B D X u v

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
