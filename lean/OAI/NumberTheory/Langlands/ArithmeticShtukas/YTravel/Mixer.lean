module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Catalog
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Collinear short-origin mixer

A suitable lot to redeem the row via exchange. The added pair uses *zero*
lag (at `p`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
open LatticeModifications Aero Windrose

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {q p : Pole g K} {b : Spark g} {a : Pilot q p}

lemma site_zero (h : a.Ok) : p.Site 0 a.v where
  fresh := h.right.fresh
  nonneg := le_rfl
  mono := monotone_const
  margin j := by
    have n : 0 ≤ p.lag a.s.k j := by
      cases j with
      | inl i => simp [Pole.lag]
      | inr i =>
        have hn : 0 ≤ a.s.k i := h.right.nonneg i
        exact mul_nonneg (show (0:ℝ) ≤ a.s.k i by exact_mod_cast hn) (Real.log_nonneg
          (by exact_mod_cast p.d.p.property.one_lt.le))
    have e : p.lag 0 j = 0 := by simp [Pole.lag]
    exact (add_le_add (le_refl _) (e.le.trans n)).trans (h.right.margin j)

lemma atLag_zero (p : Pole g K) (x : Spark g) :
    p.atLag 0 x = x := by
  simp [Pole.atLag,Pole.lag]

structure Stop (a : Pilot q p) (b x : Spark g) (w : Coord g) : Prop where
  wider : lot b a w
  pair : Nonempty w.Collimation
  fresh : Fresh b x
  fits : Coord.home x ≤ w

lemma exists_mixer (h : a.Valid b) : ∃ x w, Stop a b x w := by
  obtain ⟨x,f⟩ := exists_fresh h.short
  have por := porch_all (site_zero h.toOk) f.short
  rw [atLag_zero] at por
  obtain ⟨_,l,m,n⟩ := Coord.insert_pair (porch_box h) por f.slot f.disjoint.symm
  exact ⟨x,_,l,m,f,n⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
