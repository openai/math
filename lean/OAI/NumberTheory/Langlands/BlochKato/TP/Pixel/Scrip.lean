module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Face
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Stock.Pile

/-!
# Pixel: billing a split

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


variable {B : Type} [Fintype B]

def scrip (R : Rates K) (l : LieQuotient K) (A T : ℝ) (Y : Pin) :=
  R.toll l A (2*(2*A*A)) (10*T) + Pin.width Y

namespace Stock

variable (s : Stock K B)

def Clear (v : Place ℚ) : Prop :=
  ∀ ⦃x y⦄, Alias v x y → 0 < s.P x → 0 < s.P y → s.f x = s.f y

def pay (R : Rates K) (Y : Pin) := scrip R s.l s.A s.T Y

/-- To pay for splits in this stock, the pin should cover a vessel,
except at clear places (aliases do not cross bins). The payer's
height bound and the span can be chosen independently of the stock's
radius and width bounds. This is crucial when the fee is prescribed. -/
structure Pays (R : Rates K) (side : Bool) (Y : Pin) : Prop where
  nn : 0 ≤ Y
  budget : ∃ d H, 1 ≤ d ∧ 0 ≤ H ∧
    (∀ a b, 0 < s.P a → 0 < s.P b → exp |a.1.toAdd - b.1.toAdd| ≤ d) ∧
    (∀ x, (face side s.P).dual x ≤ H) ∧
    ∀ x : PinPoint, s.Clear x.rational ∨ vessel R s.l d H (10*s.T) x ≤ Y x

variable {R : Rates K} {side : Bool} {Y : Pin} {F G : Profile K}

lemma width : Pin.width Y ≤ s.pay R Y :=
  le_add_of_nonneg_left (R.toll_nonneg (by have := s.bound.height_nonneg; positivity)
    (by linarith [s.one_le]))

lemma rate_at (y : 0 ≤ Y) (b : Bound s.l s.A s.A (s.L 0) F) :
    R.Rated F (s.pay R Y) := by
  have e : s.A ≤ 2*(2*s.A*s.A) := by
    linarith [area_le s.bound.one_le,s.bound.height_nonneg]
  rw [Gauge.L_zero] at b
  exact ((b.mono le_rfl e le_rfl).rated R).increase (le_add_of_nonneg_right
    (Pin.width_nonneg y))

lemma split [R.Valid] (p : s.Pays R side Y)
    (f : Bound s.l s.A s.A (s.L 0) F) (g : Bound s.l s.A s.A (s.L 0) G)
    (fp : F ≤ s.P) (gp : G ≤ s.P)
    (gap : ∀ x y, 0 < F x → 0 < G y → s.r 0 ≤ dist (s.f x) (s.f y)) :
    R.catalog.PulseGuard (F, 0) (G, 0)
      (0, Pi.single side (Pole.pin K Y)) (s.pay R Y) := by
  have fp' (x) (h : 0 < face side F x) : 0 < s.P (turn side x) :=
    ((face_pos side).mp h).trans_le (fp _)
  have gp' (x) (h : 0 < face side G x) : 0 < s.P (turn side x) :=
    ((face_pos side).mp h).trans_le (gp _)
  have gape (x y) (h : 0 < face side F x) (i : 0 < face side G y) :
      s.r 0 ≤ dist (s.f (turn side x)) (s.f (turn side y)) :=
    gap _ _ ((face_pos side).mp h) ((face_pos side).mp i)
  have dry : Dry (face side F) (face side G) := by
    intro x h i
    exact (s.r_pos 0).not_ge (by simpa using gape _ _ h i)

  apply face_pulse side
  refine PairBill.fork ?_ (face_bound side f) (face_bound side g) dry p.nn
    (by rw [Gauge.L_zero]; exact le_rfl)
  obtain ⟨d,H,hd,hH,rad,h,y⟩ := p.budget
  refine vessel_bill R (l := s.l) hd hH (s.L_one 0) ?_ ?_
  · refine .of_gap hd hH
      (fun x => (((Profile.dual_le_dual_iff _ _).mpr (face_mono side fp)) x).trans (h x))
      (fun x => (((Profile.dual_le_dual_iff _ _).mpr (face_mono side gp)) x).trans (h x))
      (fun a z i j => ?_) (fun a z i j X hx => ?_)
    · rw [← turn_span side a z]
      exact rad _ _ (fp' a i) (gp' _ j)
    · obtain ⟨X',st,norm⟩ := turn_step side _ a _ X hx
      apply s.out
      rw [← turn_span side a z, ← norm]
      exact (gape _ _ i j).trans (s.rate _ _ X' st (fp' _ i) (gp' _ j))
  · intro x c
    rw [Gauge.L_zero]
    rcases y x with cl|done
    · obtain ⟨a,b,o,i,j⟩ := contact_alias c
      have e := cl (o.turn side) (fp' _ i) (gp' _ j)
      exact ((s.r_pos 0).not_ge (by simpa [e] using gape _ _ i j)).elim
    exact done

end Stock

/-- A fee off v for towers. -/
def sail (R : Rates K) (l : LieQuotient K) (A T : ℝ) (v : Place ℚ) : Pin :=
  Pin.cut {w | w ≠ v} (vessel R l (A^2) A (10*T))

section
variable (R : Rates K) [R.Valid] (l : LieQuotient K) {A T : ℝ} (v : Place ℚ)

lemma sail_nn (a : 1 ≤ A) (t : 1 ≤ T) : 0 ≤ sail R l A T v :=
  cut_nn (vessel_nn R l (by linarith) (by linarith)) _

lemma sail_width (a : 1 ≤ A) (t : 1 ≤ T) :
    Pin.width (sail R l A T v) ≤
      2 * (max 1 (R.price l) * (A^2)^6 * A * (10*T)) := by
  have h : 0 ≤ A := zero_le_one.trans a
  have u : 1 ≤ 10*T := by linarith
  exact (Pin.width_mono (cut_le (vessel_nn R l h u) _)).trans
    (vessel_width R l (one_le_pow₀ a) h u)

lemma sail_off (x : PinPoint) (e : x.rational = v) :
    sail R l A T v x = 0 := by simp [sail,Pin.cut_apply,e]
end

lemma Stock.sail_pays (s : Stock K B) (R : Rates K) [R.Valid]
    {v : Place ℚ} (c : s.Clear v) :
    s.Pays R false (sail R s.l s.A s.T v) := by
  refine ⟨sail_nn R s.l v s.bound.one_le s.one_le,
    s.A^2, s.A, one_le_pow₀ s.bound.one_le, s.bound.height_nonneg, ?_, ?_, ?_⟩
  · intro a b i j
    refine (exp_le_exp.mpr (abs_sub ..)).trans ?_
    rw [exp_add,sq]
    exact mul_le_mul (s.bound.region a i) (s.bound.region b j) (exp_pos _).le
      s.bound.height_nonneg
  · simpa [face] using s.bound.height
  · intro x
    by_cases h : x.rational = v
    · left; rwa [h]
    · right; simp [sail, Pin.cut_apply,h]

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
