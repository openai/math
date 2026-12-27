module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.FobWet

/-!
# Cell grids in physical units: the pair boards
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Ramp P2

variable {p : Nat.Primes}

section

variable (R : Realization)

def paints {I : Type} (F : I → Fob p) : I → Wet R p := fun i => (F i).wet R

namespace Rim

theorem depth_roll_wet (X : Fob p) (s : Seg) :
    (roll (X.wet R) s).depth = (X.kappa R * s.w) • X.rate := by
  rw [depth_roll, X.wet_val, smul_smul, mul_comm]

theorem depth_roll_div (X : Fob p) (s : Seg) :
    (roll (X.wet R) (s.div _ (X.kappa_pos R))).depth = s.w • X.rate := by
  rw [depth_roll_wet, Seg.div_w, mul_div_cancel₀ _ (X.kappa_pos R).ne']

theorem pole_roll_div (X : Fob p) (s : Seg) :
    (roll (X.wet R) (s.div _ (X.kappa_pos R))).pole +
        RefinedPole.ofDuration (s.lo • X.rate) =
      (base R p).pole := by
  rw [pole_roll, Seg.div_lo, X.wet_val, neg_smul, smul_smul,
    div_mul_cancel₀ _ (X.kappa_pos R).ne', map_neg, neg_add_cancel_right]

end Rim

variable (F : Bool → Fob p)

/-- Convert a physical rectangle to the two normalized intervals. -/
def panel (Q : Quad) (i : Bool) : Seg :=
  (Q.ax i).div _ ((F i).kappa_pos R)

theorem panel_mono : Monotone (panel R F) :=
  fun _ _ h i => Seg.div_mono _ _ (Quad.ax_mono h i)

theorem panel_lo (Q : Quad) (i : Bool) :
    (panel R F Q i).lo = Q.lo i / (F i).kappa R := rfl
theorem panel_hi (Q : Quad) (i : Bool) :
    (panel R F Q i).hi = Q.hi i / (F i).kappa R := rfl

def pairState (Q : Quad) : State p Bool :=
  State.canvas (paints R F) (panel R F Q)

@[simp]
theorem pairState_live (Q : Quad) : (pairState R F Q).AllLive :=
  State.canvas_live _ _

theorem pairState_depth (Q : Quad) (i : Bool) :
    ((pairState R F Q).rim i).depth = (Q.ax i).w • (F i).rate :=
  Rim.depth_roll_div ..

theorem pairState_pole (Q : Quad) (i : Bool) :
    ((pairState R F Q).rim i).pole +
        RefinedPole.ofDuration (Q.lo i • (F i).rate) =
      (Rim.base R p).pole :=
  Rim.pole_roll_div ..

theorem pairState_seam (Q : Quad) : (pairState R F Q).seam = 0 := rfl

theorem pairBoard :
    Board (pairState R F) false true (F false).rate (F true).rate :=
  ⟨by decide, Fob.rate_nonneg _, Fob.rate_nonneg _,
    fun _ => pairState_live R F _ false, fun _ => pairState_live R F _ true,
    fun _ => pairState_depth R F _ false, fun _ => pairState_depth R F _ true,
    fun _ _ => (pairState_pole R F _ false).trans (pairState_pole R F _ false).symm,
    fun _ _ => (pairState_pole R F _ true).trans (pairState_pole R F _ true).symm,
    fun _ _ => (pairState_seam R F _).trans (pairState_seam R F _).symm,
    fun {i} h k => by cases i <;> contradiction⟩

end

section

variable (R : Realization) (c : Nat.Primes) (n : ℕ) (F : Bool → Fob p)

def pairDensity : ℝ :=
  cw c n / ((F false).kappa R * (F true).kappa R)

theorem pairBoard_factor :
    (pairBoard R F).factor R c n = pairDensity R c n F := by
  rw [(pairBoard R F).factor_eq R c n Board.tiny,
    show (Finset.univ.erase false).erase true = ∅ from by decide,
    Finset.prod_empty, mul_one, price, Fintype.card_bool,
    Fob.mass_rate, Fob.mass_rate, pairDensity, Fob.kappa, Fob.kappa]
  rw [div_mul_div_comm, div_div_eq_mul_div, pow_two]
  exact div_mul_eq_mul_div ..

end

namespace Drama

variable {R : Realization} {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable [R.World] (A : Drama R z c p n) (e : Bool ↪ Axis z) (F : Bool → Fob p)

def stage : WSys (Cinema R) :=
  A.windows (AxBlock.of e) _ (pairBoard R F).antitone

theorem stage_exact : (A.stage e F).Exact (pairDensity R c n F) := by
  rw [← pairBoard_factor]
  exact A.windows_exact _ (pairBoard R F)

end Drama
end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
