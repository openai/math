module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.OpenBar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
# Regular separation for frame compatibility

Dictionary for applying toric return. The width-zero cell price condition
of `fc:component:transfer` (written here for the quotient complementary to
the cell, in primal orientation) suffices for regular separation.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Tape Label Filter
open scoped Topology

variable {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}

theorem separation_of_price (ht : t.Valid) (hl : l.Valid) (C : ℝ)
    (price : ∀ (B : Box L) (D : Set G), IsOpen D →
      let A := t.S B 0
      let U := l.cell B 0 Dᶜ
      A.Rational U ∧
      (A.deg - (A.d U).toReal) / t.mult ≤
        B.moment * (C * B.age * Real.log (2 / B.band.len))) :
    l.Separation := by
  intro K D _ h sub
  refine ⟨L, ht.pos, fun x _ _ => ?_⟩
  let c (b : ℝ) := (Real.exp x - 1) * (C * b * Real.log (2 / x))
  have lim : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have k : Continuous c := by unfold c; fun_prop
    simpa [c] using (k.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨c, lim, fun B hx => ?_⟩
  obtain ⟨r, p⟩ := price B D h
  have m := h.measurableSet
  have reg : l.Regular (B.bar m) :=
    hl.regular_of_fit ht (Box.bar_le_profile (B := B) m) (w := 0)
      (by rwa [hl.slot_bar_self ht])
  have ae := B.openBar_ae_eq m
  refine ⟨B.openBar m, reg.congr hl ht ae.symm, B.openBar_lsc m h, B.interiorBar_mono sub,
    le_rfl, ?_⟩
  rw [qdeg, (hl.slot_laws ht B 0).of_ae_eq ae, hl.slot_bar_self ht]
  apply p.trans
  have shape : B.band.upper = Real.exp x * B.band.lower := by
    rw [← hx, FBand.len, FBand.lower, ← Real.exp_add, sub_add_cancel]
    rfl
  rw [hx, Box.moment, FBand.moment, shape]
  unfold c
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
