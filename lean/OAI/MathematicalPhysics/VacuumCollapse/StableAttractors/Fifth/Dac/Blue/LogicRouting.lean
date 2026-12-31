module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicBlueprint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelayCheck
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Planar

/-!
# Geometry of DAC logic

Label frame control using the three relay transmissions (Logic.1);
explicit axial smoothing geometry (Logic.3).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open scoped Entries
open Relay (dt model)

/-- Oriented label frame. -/
def Frame (A : Mat 3) : Prop := 0 < A.det

lemma Frame.det {A : Mat 3} (h : Frame A) : A.det ≠ 0 := ne_of_gt h

lemma Frame.mm {A B : Mat 3} (ha : Frame A) (hb : Frame B) :
    Frame (A.mm B) := by
  rw [Frame, Mat.det_mm]
  exact mul_pos ha hb

lemma Frame.inv {A : Mat 3} (ha : Frame A) : Frame A.inv := by
  rw [Frame, Mat.det_inv]
  exact inv_pos.mpr ha

lemma frame_unit : Frame unit := by simp [Frame, unit]

lemma dt_eq : dt = Pi.single 0 1 := by funext i; fin_cases i <;> rfl

lemma dt_dot (x : X 4) : dt ⬝ᵥ x = x 0 := by simp [dt_eq]

lemma dt_ray {L : Label} (h : L.Ok) : 0 < dt ⬝ᵥ L.ray := by
  rw [dt_dot]
  exact h.1

lemma spot_eq (P : Collision 3) (i : Fin 3) :
    spotFrame P i = (P.leaf i).proj.mm P.out.lift := by
  simp [spotFrame, dt_eq]

lemma frame_spot {P : Collision 3} (h : P.Ok) (i : Fin 3) :
    Frame (spotFrame P i) := by
  unfold spotFrame Frame
  rw [h.out.det_proj_screen (h.leaf i) (dt_ray h.out).ne']
  exact div_pos (dt_ray (h.leaf i)) (dt_ray h.out)

lemma model_ok : model.Ok := Relay.generic_model.toOk

lemma frame_model (i : Fin 3) : Frame (modelFrame i) := frame_spot model_ok i

lemma linear_ok {A : Mat 3} (h : Frame A) (hr : A 2 = unit 2) :
    (linear A).Ok := ⟨hr, h, by simp [linear, Mat.IsRot]⟩

lemma straight_ok : straight.Ok := linear_ok frame_unit rfl

private lemma last_mm {A B : Mat 3} (h : A 2 = B 2) (C : Mat 3) :
    A.mm C 2 = B.mm C 2 := by funext j; simp [Mat.mm, h]

private lemma last_factor {A B : Mat 3} (hB : Frame B) (h : A 2 = B 2) :
    A.mm B.inv 2 = unit 2 := by
  rw [last_mm h, Mat.mm_inv hB.det]
  rfl

private lemma linear_inv {A : Mat 3} (h : (linear A).Ok) :
    (linear A.inv).Ok := by
  have f : Frame A := h.2.1
  apply linear_ok f.inv
  simpa [unit] using (last_factor (A := unit) f h.1.symm)

/-! ## Model geometry -/

local macro "coordinates" : tactic =>
  `(tactic| entries (defs := [Label.lift, Label.proj, Label.cov, Label.ray,
    Label.freq, Label.dir, Label.e₁, Label.e₂, Collision.leaf, Collision.out, Relay.model, Axle.s]))

namespace Axle

lemma s_pos : 0 < s := Far.Planar.pos
lemma s_sq : s ^ 2 = 1/2 := Far.Planar.sq
lemma s_lt : s < 1 := Far.Planar.lt.trans (by norm_num)

lemma model_out_lift (x : X 3) :
    model.out.lift.mv x = ![0, x 0, x 1, x 2] := by
  coordinates

lemma leaf0 (z : X 4) :
    (model.leaf 0).proj.mv z =
      ![s*(z 1-z 3), z 2, s*(z 1+z 3)-z 0] := by
  coordinates

lemma leaf1 (z : X 4) :
    (model.leaf 1).proj.mv z =
      ![-s*(z 1-z 3), z 2, -s*(z 1+z 3)-z 0] := by
  coordinates

lemma leaf2 (z : X 4) :
    (model.leaf 2).proj.mv z =
      ![-z 1, z 2, -z 3 - z 0] := by
  coordinates

lemma out (z : X 4) :
    model.out.proj.mv z = ![z 1, z 2, z 3 - z 0] := by
  coordinates

lemma ray : model.out.ray = ![1, 0, 0, 1] := by
  coordinates

lemma rayAt (x : X 3) (t : ℝ) :
    model.out.rayAt x t = ![t, x 0, x 1, x 2 + t] := by
  rw [Label.rayAt, ray, model_out_lift]
  entries

lemma rot : modelFrame 0 = ![![s, 0, -s], ![0, 1, 0], ![s, 0, s]] := by
  apply Mat.ext_mv
  intro x
  rw [modelFrame, spot_eq, Mat.mm_mv, leaf0, model_out_lift]
  entries

end Axle

/-! ## Relay steering

Control using three steps. With R the straight pull (rotation) and H
ranging over inverse admissible wire matrices, `HRHRH` covers the
positive-determinant component. We just have to target a given nonzero
last row with `RHRH`.
-/

section steering
open Axle
local notation "ρ" => (modelFrame 0)
local infixl:70 " ◆ " => Mat.mm

private def across (a b c : ℝ) : Mat 3 :=
  ![![a, b, c], ![-b, a, 0], ![0, 0, 1]]

private lemma across_ok {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    (linear (across a b c)).Ok := by
  have e : (across a b c).det = a^2 + b^2 := by entries (defs := [across])
  apply linear_ok
  · rw [Frame, e]
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  · entries (defs := [across, unit])

private lemma target_row (t : X 3) (h : t ≠ 0) :
    ∃ A B, (linear A).Ok ∧ (linear B).Ok ∧ (ρ ◆ A ◆ ρ ◆ B) 2 = t := by
  by_cases hxy : t 0 = 0 ∧ t 1 = 0
  · -- axial target: already attained with RHR
    have hz : t 2 ≠ 0 := fun e => h (by entries [hxy, e])
    refine ⟨across (-t 2) 0 (t 2 - 1), unit, across_ok (.inl (neg_ne_zero.mpr hz)),
      straight_ok, ?_⟩
    rw [rot, unit, Mat.mm_one]
    entries (defs := [across]) [s_sq, hxy]
  -- Transverse: R² puts last row at e₀; give final H prescribed first row
  refine ⟨unit, across (t 0) (t 1) (t 2), straight_ok, across_ok (not_and_or.mp hxy), ?_⟩
  rw [rot, unit, Mat.mm_one]
  entries (defs := [across]) [s_sq]

private lemma cover (Q : Mat 3) (h : Frame Q) :
    ∃ A B C, (linear A).Ok ∧ (linear B).Ok ∧ (linear C).Ok ∧
      A ◆ (ρ ◆ B ◆ ρ ◆ C) = Q := by
  have hrow : Q 2 ≠ 0 := fun h0 => h.det (by
    simp [Mat.det, Matrix.det_fin_three, h0])
  obtain ⟨B, C, hb, hc, e⟩ := target_row _ hrow
  let P := ρ ◆ B ◆ ρ ◆ C
  have f : Frame P :=
    (((frame_model 0).mm hb.2.1).mm (frame_model 0)).mm hc.2.1
  refine ⟨Q.mm P.inv, B, C, linear_ok (h.mm f.inv) (last_factor f e.symm), hb, hc, ?_⟩
  change (Q.mm P.inv).mm P = Q
  rw [Mat.mm_assoc, Mat.inv_mm_self f.det, Mat.mm_one]

private lemma joins_three {F G} (h : Frame F) (g : Frame G) :
    ∃ w, Joins F G 3 w := by
  obtain ⟨A, B, C, ha, hb, hc, e⟩ := cover _ (((frame_model 0).inv.mm h).mm g.inv)
  refine ⟨fun j => if j = 0 then A.inv else if j = 1 then B.inv else C.inv, ?_, ?_⟩
  · intro j
    dsimp only
    split
    · exact linear_inv ha
    split
    · exact linear_inv hb
    · exact linear_inv hc
  simp only [pullPath, unit, Mat.one_mm]
  change ρ ◆ A.inv.inv ◆ (ρ ◆ B.inv.inv) ◆ (ρ ◆ C.inv.inv) ◆ G = F
  have a : Frame A := ha.2.1
  have b : Frame B := hb.2.1
  have c : Frame C := hc.2.1
  rw [Mat.inv_inv a.det, Mat.inv_inv b.det, Mat.inv_inv c.det]
  calc
    _ = ρ ◆ (A ◆ (ρ ◆ B ◆ ρ ◆ C)) ◆ G := by simp only [Mat.mm_assoc]
    _ = F := by
      rw [e, Mat.mm_assoc _ _ G, Mat.mm_assoc _ _ G, Mat.inv_mm_self g.det,
          Mat.mm_one, ← Mat.mm_assoc, Mat.mm_inv (frame_model 0).det, Mat.one_mm]

private lemma path_congr {w w' : ℕ → Mat 3} (n : ℕ)
    (h : ∀ j < n, w j = w' j) :
    pullPath w n = pullPath w' n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [pullPath, pullPath, ih (fun _ a => h _ (by omega)), h _ (by omega)]

/-- Route by a relay of length ≥3 between any two label frames.
With n hops the total label pull is the ordered product of n matrices `R H`.
Use cover for n=3; can pad with additional R's. This is existence with
standard parameters (`n`, frames, hence also steered matrices). -/
theorem steer_joins {F G} (h : Frame F) (g : Frame G) {n : ℕ} (hn : 3 ≤ n) :
    Joins F G n (steer F G n) := by
  apply Classical.epsilon_spec
  induction n, hn using Nat.le_induction generalizing G with
  | base => exact joins_three h g
  | succ j _ ih =>
    obtain ⟨w, hw, e⟩ := ih ((frame_model 0).mm g)
    refine ⟨Function.update w j unit, fun k => ?_, ?_⟩
    · by_cases hk : k = j
      · rw [hk, Function.update_self]
        exact straight_ok
      rw [Function.update_of_ne hk]; exact hw k
    · rw [pullPath, path_congr (w' := w) j (fun k hk => Function.update_of_ne hk.ne ..),
          Function.update_self, unit, Mat.inv_one, Mat.mm_one, Mat.mm_assoc]
      exact e

end steering

/-! ## Axles -/

namespace Axle

lemma denom : 0 < 1 - s := sub_pos.mpr s_lt

lemma shear_pos : 0 < shear :=
  div_pos (mul_pos (by norm_num) s_pos) denom

lemma reach_pos : 0 < reach := by have := s_pos; unfold reach; positivity

lemma slope_pos (j : ℕ) : 0 < slope j := by
  have := reach_pos
  unfold slope
  split <;> positivity

lemma b_pos (j : ℕ) : 0 < b j := div_pos (slope_pos _) denom

lemma frame_step : Frame step := by
  have e : step.det = reach * shear := by entries (defs := [step])
  rw [Frame, e]
  exact mul_pos reach_pos shear_pos

lemma tx_ok : tx.Ok := by
  unfold tx
  apply linear_ok
  · unfold Frame
    apply lt_of_lt_of_eq zero_lt_one
    entries
  · entries (defs := [unit])

lemma frame_frame (j : ℕ) : Frame (frame j) := by
  induction j with
  | zero => exact frame_unit
  | succ j ih => exact frame_step.inv.mm ih

/-- The smoothing axes in order. -/
def axis : ℕ → Fin 3
  | 0 => 2
  | 1 => 0
  | _ => 1

/-- Thin coordinate above the event. -/
def θ (z : X 4) : ℝ := (model.leaf 0).proj.mv z 2

lemma θ_rayAt (y : X 3) (t : ℝ) :
    θ (model.out.rayAt y t) = s*(y 0 + y 2) - (1-s)*t := by
  rw [θ, rayAt, leaf0]
  entries

def offset : X 3 := (2 / (1-s)) • Pi.single 2 1

private lemma signal_zero (z : X 4) :
    (model.leaf 2).proj.mv z = step.mv (tx.A.mv (model.out.proj.mv z)) +
      θ z • offset := by
  rw [leaf2, out, θ, leaf0]
  entries (defs := [offset, step, tx, Tx.A, linear, shear, reach]) [denom.ne', s_pos.ne']

/-- Label displacement on the signal leg, expressed via that on
the delivered side and via the thin coordinate at the event. -/
lemma signal (j : ℕ) (z : X 4) (y : X 3) :
    (model.leaf 2).proj.mv z - (frame j).mv y =
      step.mv (tx.A.mv (model.out.proj.mv z) - (frame (j+1)).mv y) + θ z • offset := by
  rw [signal_zero, Mat.mv_sub, show frame (j+1) = step.inv.mm (frame j) by rfl,
    Mat.mm_mv, Mat.mv_inv_mv frame_step.det, sub_add_eq_add_sub]

/-- At stage j the offset in signal coordinates is an axial
shift in logical coordinates (by b j per unit of θ). -/
lemma offset_frame {j : ℕ} (h : j < 3) :
    offset = (frame j).mv (b j • StableAttractors.axis (X 3) (axis j)) := by
  apply Mat.mv_injective (frame_frame j).inv.det
  rw [Mat.inv_mv_mv (frame_frame j).det]
  change _ = b j • Pi.single (axis j) 1
  interval_cases j <;>
    simp only [frame, unit, Mat.inv_one, Mat.inv_inv frame_step.det, Mat.inv_mm, b, slope] <;>
    entries (defs := [offset, step])

/-! ## Transversality through three steps -/

def branch : Far.Step := ⟨model.leaf 2, model.out⟩

def triple : Far.Triple := ⟨branch, branch, branch, tx, tx⟩

private lemma branch_v : branch.v = ![0, 0, -2] := by
  simp only [branch, Far.Step.v, leaf2, ray]
  entries

private lemma transverse (x : X 3) :
    (branch.A.mm tx.A.inv).mv x 0 = x 1 + reach * x 2 ∧
    (branch.A.mm tx.A.inv).mv x 1 = x 0 := by
  rw [Mat.mm_mv]
  generalize hy : tx.A.inv.mv x = y
  have hg : x = tx.A.mv y := by rw [← hy, Mat.mv_inv_mv tx_ok.2.1.ne']
  have hA : branch.A.mv y = ![-y 0, y 1, -y 2] := by
    simp [branch, Far.Step.A, Mat.mm_mv, leaf2, model_out_lift]
  rw [hA, hg]
  entries (defs := [tx, Tx.A, linear])

theorem triple_det : triple.det ≠ 0 := by
  simp [Far.Triple.det, Far.Triple.B, triple, Far.Triple.pqA, Far.Triple.qrA,
    Mat.det, Matrix.det_fin_three, branch_v, (transverse _).1, (transverse _).2, reach_pos.ne']

end Axle

lemma frame_flip : Frame flipFrame :=
  (frame_model 2).inv.mm (Axle.frame_frame 3)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
