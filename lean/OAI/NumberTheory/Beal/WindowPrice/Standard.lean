module

public import OAI.NumberTheory.Beal.WindowPrice.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- A uniform bound over all labs at a given place and temperature. -/
theorem Test.exists_ub (t : Test K A) (v : FinPlace K) (κ : ℝ) :
    ∃ c, ∀ (L : ScaledModel v κ) [L.WindowLaws], (t.read L).UB ⊥ (Asymptotic.const L.U c) := by
  induction t using Test.induct2 with
  | zero =>
    refine ⟨0, fun L _ => ?_⟩
    rw [map_zero, read_zero]
    exact Read.ub_refl _
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c+d, fun L _ => by simpa using (hc L).sup (hd L)⟩
  | tap x h =>
    refine ⟨x.cut.I.width (fun _ => max h 0) * Real.log (Set.range x.x).ncard,
      fun L _ => ?_⟩
    rw [read_tap]
    refine Read.UB.mono ?_ (x.read_le_tap L h) le_rfl
    simpa [Asymptotic.mk_const] using Read.tap_ub (A := fun _ => A) (L := L.series) (up h) 0
      (.of_forall fun _ => x.typed)
  | win w D h =>
    refine ⟨w.cut.J.mass * (D.len * max h 0 + max (w.slope v κ) 0 * D.width), fun L _ => ?_⟩
    rw [read_win]
    exact (w.read_ub_bot L (le_max_right h _) (le_max_right (w.slope v κ) _)).mono
      (w.read_mono L (le_max_left ..) (le_max_left ..)) le_rfl

end WindowPrice

namespace ScaledModel
open WindowPrice

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- Test prices really are the cost of the reading. -/
theorem const_testPrice (t : Test K A) :
    Asymptotic.const L.U (L.testPrice.cost t) = (t.read L).cost := by
  obtain ⟨c, hc⟩ := t.exists_ub v κ
  exact Asymptotic.const_st_of_nonneg (b := c) (t.read L).cost_nonneg
    (by simpa using (hc L).cost)

theorem testPrice_le {t t' : Test K A} (h : t.read L ≤ t'.read L) :
    L.testPrice.cost t ≤ L.testPrice.cost t' := by
  rw [← Asymptotic.const_le (u := L.U), const_testPrice, const_testPrice]
  exact Read.cost_mono h

omit [L.WindowLaws] in
theorem testPrice_congr {t t' : Test K A} (h : t.read L = t'.read L) :
    L.testPrice.cost t = L.testPrice.cost t' :=
  congrArg (fun r => Asymptotic.st (Read.cost r)) h

theorem testPrice_le_of_ub {t t' : Test K A} {c : ℝ}
    (h : (t.read L).UB (t'.read L) (Asymptotic.const L.U c)) :
    L.testPrice.cost t ≤ L.testPrice.cost t' + c := by
  rw [← Asymptotic.const_le (u := L.U), map_add, const_testPrice, const_testPrice]
  exact h.cost

end ScaledModel
end OAI.NumberTheory.Beal
