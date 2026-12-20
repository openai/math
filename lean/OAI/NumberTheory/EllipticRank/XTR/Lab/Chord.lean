module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Fold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

def chord (X Y : E.Ray) := (X.d2 Y).sqrt
@[legal] theorem legal_chord : Legal (chord (E:=E)) := by unfold chord; legal

variable (X Y Z : E.Ray)

@[trop_trigger chord] theorem chord_spec : 0 ≤ X.chord Y ∧ X.chord Y ^ 2 = X.d2 Y := by
  simpa [chord,max_eq_left (X.d2_nonneg Y)] using (X.d2 Y).sqrt_props

theorem chord_triangle : X.chord Z ≤ X.chord Y + Y.chord Z := by
  have h : X.pair Y + Y.pair Z - X.pair Z - Y.pair Y ≤ X.chord Y * Y.chord Z :=
    le_of_sq_le_sq (by rw [mul_pow,(X.chord_spec Y).2,(Y.chord_spec Z).2]
                       exact X.quad_cs Y Y Z)
      (by trop)
  apply le_of_sq_le_sq _ (by trop)
  rw [add_sq,(X.chord_spec Y).2,(Y.chord_spec Z).2,(X.chord_spec Z).2,
    d2_formula,d2_formula,d2_formula]
  unfold energy; linarith

theorem chord_zip : (X + Z).chord (Y + Z) ≤ X.chord Y := by
  have : (X + Z).d2 (Y + Z) ≤ X.d2 Y := by
    pilot E; intro w; gcongr
    · exact Flag.d_nonneg ..
    · simpa using (X w).d_add (Y w) (Z w) (Z w)
  exact le_of_sq_le_sq (by trop) (by trop)

/-- Matching steps give matching paths by nonexpansion;
no system of beams needed. -/
theorem near_end {p : G.R} {n : ℕˢ} [G.Small (HFin n)]
    {f g : ℕˢ → E.Ray}
    (card : G.res (hcard (HFin n)) ≼ₐ[p] 1)
    (lf : Legal f) (lg : Legal g)
    (start : f 0 ≈ᵣ[p] g 0)
    (step : ∀ i : HFin n, ∃ A,
       f (hval i+1) ≈ᵣ[p] f (hval i) + A ∧ g (hval i+1) ≈ᵣ[p] g (hval i) + A) :
    f n ≈ᵣ[p] g n := by
  have : (f n).chord (g n) - (f 0).chord (g 0) ≤ₐ[p] 0 := by
    rw [← Legal.sum_step (f:=fun i => (f i).chord (g i)) (by legal)]
    focus_sum
    intro i
    obtain ⟨A,x,y⟩ := step i
    trop only [x,y.symm,(f (hval i+1)).chord_triangle (f (hval i)+A) (g (hval i+1)),
      (f (hval i)+A).chord_triangle (g (hval i)+A) (g (hval i+1)),
      (f (hval i)).chord_zip (g (hval i)) A]
  trop

end OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
