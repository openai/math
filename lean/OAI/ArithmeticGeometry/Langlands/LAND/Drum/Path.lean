module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Bundle

/-! # Routing row slots along an intermediate layer -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {F S R D C I A : Type} [Field F] [Fintype I]
variable [Finite R] [Finite D] [Finite C]

/-- Routed value: place the row leg in a variable format. -/
def path (g : Price S F) (z : S) (Y : Format S R) (d : Format S D)
    (X : Tri F R D C) : WithBot ℝ :=
  g.score (Y.prod (d.prod (.single z))) X.entries X.scores

omit [Field F] [Finite R] [Finite D] [Finite C] in
lemma path_local (z : S) (Y : Format S R) (d : Format S D) (X : Tri F R D C) :
    (Y.prod (d.prod (.single z))).LocalSum X.scores :=
  .site z fun _ _ h ↦ congrArg X.score ((Format.single_eqAt ..).mp h.2.2 rfl)

variable {g : Price S F} (law : g.ScoreLaw .trivial)

include law in
lemma path_swap (z : S) (Y T : Format S R) (d : Format S D) (X : Tri F R D C) :
    path g z Y d X ≤ conn g Y T + path g z T d X := by
  have h := law.contract rfl (A := Y) (C := T)
    (fun p ↦ if p.1 = p.2 then 1 else 0) X.entries X.scores
    (σ := fun _ ↦ 0) (.const _) (path_local z T d X)
    (by intro _ _ _ _; simp [Tri.scores])
  cases nonempty_fintype R
  simpa [law.const, finsum_eq_sum_of_fintype, conn, path] using h

include law in
lemma path_cable (z : S) (Y T : Format S R) (d : Format S D) (e : D × C ≃ R)
    (fit : FitTape (d.prod (.single z)) T e) :
    path g z Y d (cable F e) = conn g Y T := by
  rw [path, show (cable F e).scores = fun _ ↦ 0 from rfl, law.const,
    WithBot.coe_zero, add_zero]
  exact g.eval_equiv ((Equiv.refl R).prodCongr e)
    (fun _ _ _ ↦ and_congr Iff.rfl (fit ..)) (fun _ ↦ rfl)

-- base = pair of connectors (row to center, tape to center)
lemma path_base [ScoreAPI] (p : g.Law .trivial)
    (z : S) (Y : Format S R) (d : Format S D) :
    path g z Y d (Tri.base F R D) =
      conn g Y (.single z) + conn g d (.single z) := by
  rw [path, show (Tri.base F R D).scores = fun _ ↦ 0 from rfl, p.score.const,
    WithBot.coe_zero, add_zero, conn, conn, ← p.prod]
  refine g.eval_pad (fun (r,b,r',b') ↦ ((r,r'),(b,b'))) ?_ ?_ ?_
  · simp; tauto
  · rintro ⟨r,b,r',b'⟩
    by_cases h : b = b' <;> simp [Tri.entries, Tri.base,h]
  · rintro ⟨⟨r,r'⟩,b,b'⟩ h
    exact (h ⟨(r,b,r',b'),rfl⟩).elim

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
