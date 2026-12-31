module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.Sq.SqBasic
import OAI.NumberTheory.Langlands.Sq.SqLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AFExact

/-! # Tiny API for strict subquotient diagrams -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac
variable {R S : Arith}

structure WindowSpan (X Y : R.Bundle) where
  V : R.Bundle
  a : Mor V.obj X.obj
  b : Mor V.obj Y.obj
  mono : a.SatMono
  epi : b.Epic

namespace WindowSpan

variable {X Y : R.Bundle} (w : WindowSpan X Y)

def map (m : AddMap R S) : WindowSpan (m.bundle X) (m.bundle Y) where
  V := m.bundle w.V
  a := m.c.map w.a
  b := m.c.map w.b
  mono := by
    have := w.mono.bundle
    have := m.isBundle (X := w.a.range.quot)
    exact (m.exactC ⟨w.mono.monic, w.a.exact_range, w.a.range.proj_epic⟩).satMono
  epi := m.exactC.map_epic w.epi

def tensor (Z : R.Bundle) : WindowSpan (X.tensor Z) (Y.tensor Z) where
  V := w.V.tensor Z
  a := w.a ▷ₐ _
  b := w.b ▷ₐ _
  mono := by exact w.mono.whiskerRight _
  epi := (R.exact_right Z.obj).map_epic w.epi

abbrev left := w.V.map X w.a
abbrev right := w.V.map Y w.b

theorem monic : w.left.Monic := (w.V.monic_map_iff X _).mpr w.mono.monic

theorem epic : w.right.Epic := w.V.epic_map Y w.epi

def q : Sq X.gen Y.gen := Sq.span _ _ w.monic w.epic

theorem pull (x : Y.Cut) :
    w.q.pull x = w.left.push (w.right.pull x) := Sq.span_pull ..

theorem degree (x : Y.Cut) :
    X.d (w.q.pull x) = Y.d x + ↑(w.V.deg - Y.deg) := by
  rw [w.pull, w.V.d_push X w.mono, w.V.d_pull Y w.epi, add_comm]
  congr 1
  have h := w.V.d_pull Y w.epi ⊤
  rw [Mor.pull_top, Bundle.d_top, Bundle.d_top] at h
  rw [EReal.coe_sub, h, add_comm, EReal.add_sub_cancel_left]

theorem lo : R.rank w.q.lo.obj = w.V.rank - Y.rank := by
  rw [eq_sub_iff_add_eq, add_comm]
  have e : w.q.hi = w.left.range := Sq.span_hi ..
  exact w.q.rk_hi.symm.trans ((congrArg rk e).trans ((len R.G).rk_monic w.monic))

theorem rank (x : Y.Cut) :
    R.rank (w.q.pull x).obj = R.rank x.obj + (w.V.rank - Y.rank) := by
  rw [← w.lo]
  exact w.q.rk_pull x

theorem nonneg : 0 ≤ w.V.rank - Y.rank := by
  rw [← w.lo]; exact R.rank_nonneg _

theorem map_left (m : AddMap R S) :
    (w.map m).left = m.g.map w.left :=
  m.bundle_map _ _ _

theorem map_right (m : AddMap R S) :
    (w.map m).right = m.g.map w.right :=
  m.bundle_map _ _ _

theorem fiber_right (X Y Z : R.Bundle) (f : Mor X.obj Y.obj) :
    (X.tensor Z).map (Y.tensor Z) (f ▷ₐ _) = X.map Y f ▷ₐ Z.gen := by
  rw [show (f ▷ₐ Z.obj) = f ⊗ₐ aid _ from rfl, Bundle.map_tensor, Bundle.map_aid]

theorem tensor_left (Z : R.Bundle) :
    (w.tensor Z).left = w.left ▷ₐ Z.gen :=
  fiber_right _ _ _ _

theorem tensor_right (Z : R.Bundle) :
    (w.tensor Z).right = w.right ▷ₐ Z.gen :=
  fiber_right _ _ _ _

end WindowSpan
end OAI.NumberTheory.Langlands.ED.Mix
