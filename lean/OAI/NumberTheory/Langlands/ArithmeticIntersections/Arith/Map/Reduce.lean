module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.RankHomLimit
import OAI.NumberTheory.Langlands.EquivExact

/-!
# When all rational cuts lift

See also Slice for the case where all coherent and generic cuts lift.
Here we record results for weaker assumptions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R S T : Arith}

namespace Map

open scoped NNReal

variable (m : Map R S)

theorem bonus_sub (A : R.Bundle) (J : List (ℝ≥0 × A.Cut)) (x : ℝ) (X : A.Cut) :
    (m.bundle A).bonus (J.map fun p => (p.1, m.g.sub p.2)) x (m.g.sub X) = A.bonus J x X := by
  induction J with
  | nil => simp [m.rank_g_sub]
  | cons p J ih =>
    rw [List.map_cons, Bundle.bonus_cons, ih, Bundle.bonus_cons, ← m.exactG.sub_inf,
      m.rank_g_sub]


def RationalSurj : Prop :=
  ∀ A : R.Bundle, ∀ Y : (m.bundle A).Cut, (m.bundle A).Rational Y →
    ∃ X : A.Cut, A.Rational X ∧ m.g.sub X = Y

theorem rationalSurj (h : m.c.IsEquiv) : m.RationalSurj := by
  rintro A _ ⟨U,rfl⟩
  obtain ⟨V,rfl⟩ := h.sub_surjective U
  exact ⟨A.fiber V, ⟨_,rfl⟩, (m.fiber_sub A V).symm⟩

variable {m}

theorem CutExact.rationalSurj (hd : m.CutExact) (h : m.g.IsEquiv) : m.RationalSurj := by
  intro A Y hy
  obtain ⟨X,rfl⟩ := h.sub_surjective Y
  refine ⟨X, Bundle.d_ne_bot.mp ?_, rfl⟩
  rw [← hd]
  exact Bundle.d_ne_bot.mpr hy


theorem RationalSurj.cutExact (h : m.RationalSurj) : m.CutExact := by
  intro A X
  refine le_antisymm ?_ (m.d_le_subCut A X)
  by_cases hy : (m.bundle A).Rational (m.g.sub X)
  · obtain ⟨Z,hz,e⟩ := h A _ hy
    cases m.isometry_g_sub.injective e
    rw [← m.subCmp_refl A, m.dilates.d_subCmp _ _ _ hz, EReal.coe_one, one_mul]
  · exact (Bundle.d_eq_bot.mpr hy).le.trans bot_le

theorem RationalSurj.strong (h : m.RationalSurj) : m.Strong := by
  intro A J x
  rw [Bundle.tiltSup_eq_bonus, Bundle.tiltSup_eq_bonus]
  apply le_antisymm
  · refine iSup_le fun Y => ?_
    by_cases hy : (m.bundle A).Rational Y
    · obtain ⟨X,_,rfl⟩ := h A Y hy
      rw [h.cutExact,m.bonus_sub]
      exact le_iSup (fun X => A.d X + A.bonus J x X) _
    · rw [Bundle.d_eq_bot.mpr hy,EReal.bot_add]
      exact bot_le
  · exact iSup_le fun X => le_iSup_of_le (m.g.sub X) (by rw [h.cutExact,m.bonus_sub])


theorem CutExact.coherent [LengthComplete R.G] [Coherent S] (h : m.CutExact) :
    Coherent R where
  bounded A :=
    let ⟨c,hc⟩ := Coherent.bounded (m.bundle A)
    ⟨c,fun X => (h A X).ge.trans (hc _)⟩
  usc A := by
    rw [← show (m.bundle A).d ∘ m.g.sub = A.d from funext (h A)]
    exact (Coherent.usc _).comp m.isometry_g_sub.continuous

theorem RationalSurj.isDense (h : m.RationalSurj) [IsDense S] : IsDense R where
  dense A := by
    intro X
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨Y,hy,d⟩ := Metric.mem_closure_iff.mp ((m.bundle A).dense (m.g.sub X)) ε hε
    obtain ⟨Z,hz,rfl⟩ := h A Y hy
    exact ⟨Z,hz,by rwa [m.dist_g_sub] at d⟩

variable (m)

theorem reflect_complete [Complete S] (same : m.c.IsEquiv) : Complete R where
  complete_torsion X _ := by
    have : IsTorsion (m.c X) := ⟨(m.g.map_isZero (IsTorsion.zero (X := X))).of_iso
      (m.fiber.app X)⟩
    have iso : Isometry (m.c.sub (X := X)) := by
      rw [← funext m.c.subVia_refl]
      exact Isometry.of_dist_eq fun x y =>
        ((m.dilates.torsHom (.refl _)).dist_apply x y).trans (one_mul _)
    let e : Sb X ≃ᵢ Sb (m.c X) := ⟨(same.sub X).toEquiv, iso⟩
    exact e.completeSpace_iff.mpr inferInstance

theorem reflect_lengthComplete [LengthComplete S.G] (same : m.g.IsEquiv) :
    LengthComplete R.G :=
  lengthComplete_iff.mpr fun X =>
    let e : Sb X ≃ᵢ Sb (m.g X) := ⟨(same.sub X).toEquiv, m.isometry_g_sub⟩
    e.completeSpace_iff.mpr inferInstance

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
