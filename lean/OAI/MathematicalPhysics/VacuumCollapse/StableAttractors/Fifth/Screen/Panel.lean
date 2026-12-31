module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.PlateKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Plan
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

/-!
# Slice symbol and stencil calculus

The screen output will be read using slice stencil products (see
`PlateKit` for the setting). Here we check that screen symbols fit
the stencil calculus: stencil shifts are fine shifts, thus preserve
the region of interest; the sample formula carries plots through the
stencil product. This gives closure of `Pane`, and tools to work on a
single mode (symbol acting on a single-frequency amplitude). In `Tile`
we'll supply concrete panes and more plot results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open scoped Price

open Ep (K)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate

variable [Epoch] {c : Tint} {ι κ : Type}

/-! ## Play identities -/

section
variable [Cur] [Fintype ι] [Fintype κ]
variable (c : Tint) (k : X 3) (a : MatSym ι κ) (v v' : X 3 → κ → ℂ)

omit [Fintype ι] in
theorem prod_col {J : Type} (b : MatSym κ J) (x : X 3) (j : J) :
    ((scope c).plan.prod 1 a b (x, k)).col j =
      play c k a (fun y => (b (y, k)).col j) x := by
  ext i
  simp only [play, Plan.prod, Join.m_mat, Join.m_vec, Matrix.col_apply,
    Matrix.sum_apply, Finset.sum_apply]
  rfl

-- Apply stencil algebra (we have both indices finite to use its normed-space API).

theorem play_sub (x : X 3) :
    play c k a (v - v') x = play c k a v x - play c k a v' x :=
  Plan.prod_sub_right ..

theorem play_smul (r : ℂ) (x : X 3) :
    play c k a (r • v) x = r • play c k a v x :=
  Plan.prod_smul_right ..

theorem play_sum {J : Type} (s : Finset J) (f : J → X 3 → κ → ℂ) (x : X 3) :
    play c k a (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, play c k a (f j) x :=
  Plan.prod_sum_right (scope c).plan 1 a (x, k) s (fun j z => f j z.1)

end

variable {p : ℋ (Canvas c)} {d e : ℝ}
variable {m : PlotKind} {z y : ℋ Z3} {x k : ℋ (X 3)}

/-! ## Symbol conversion -/

private theorem cap_eq (c : Tint) :
    (fun i => K.val ^ c.cap i : ℋ (_ → ℝ)) =
      (Sum.elim (fun _ => K.val ^ c.h) (fun _ => K.val ^ (c.h - c.x)) : ℋ (_ → ℝ)) := by
  funext _ i
  cases i <;> rfl

private theorem plan_one (c : Tint) : (scope c).plan.K.Bd 0 (1 : ℋ ℝ) := K.const_bd _

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : ℋ (Z3 → E)}

theorem Pane.bound (ha : Pane p d a) (hz : Region p z) : K.Bd d (a z) :=
  .of_dom (ha.sym hz).val

theorem Pane.mono (ha : Pane p d a) (h : d ≤ e) : Pane p e a where
  sym hz := (ha.sym hz).mono ((K.pow_mag d).bd.mono h).dom
  plot := ha.plot

variable [Ladder]

private theorem slope_lt (c : Tint) : c.h < (scope c).plan.d := by
  change c.h < 0.7*c.r
  price only [gaps c]

private theorem freq_lt (c : Tint) : c.h - c.x < -((scope c).plan.d + 0) := by
  change c.h - c.x < -(0.7*c.r + 0)
  price only [gaps c]

theorem stencil_box (h : (scope c).plan.inBox 0 z y) : K.FineBox c.cap (y - z) := by
  refine box_mk (h.fst.fine ?_) (h.snd.fine ?_)
  · price only [slope_lt c]
  · price only [freq_lt c]

private theorem amp_S {v : ℋ (X 3 → E)}
    (hv : ∀ y : ℋ (X 3), K.Fine c.h (y - z.1) → K.Sym c.h d v y) :
    (scope c).plan.S 0 (fun y => v y.1) z c.h (c.h - c.x) d := by
  intro y hy
  exact (hv y.1 (box_fst (stencil_box hy) :)).liftLeft

/-- A pane fits the slice stencil symbol calculus. -/
theorem Pane.stencil [Ep.PrismWindow] (ha : Pane p d a) (hz : Region p z) :
    (scope c).plan.S 0 a z c.h (c.h - c.x) d := by
  intro y hy
  simpa only [Scale.ASym, cap_eq] using! ha.sym (hz.shift <| stencil_box hy)

end

variable [Ladder]

/-! ## Plots and pane product -/

section
variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]

omit [Epoch] in
private theorem plot_join {f : ℋ (ℝ → A)} {g : ℋ (ℝ → B)}
    (hf : K.Plot m f) (hg : K.Plot m g) :
    K.Plot m (fun t => Join.m (f t) (g t)) := by
  let L : A →L[ℂ] B →L[ℂ] C := Join.map
  simp only [← Join.map_apply]
  exact hf.bilin hg (L.bilinearRestrictScalars ℝ)

omit [Epoch] in
private theorem expect_plot {f : ℋ (ℝ → PS.Pair → C)}
    (hf : ∀ s t : ℋ (X 3), K.Bd 0 s → K.Bd 0 t → K.Plot m (fun r => f r (s, t))) :
    K.Plot m (fun r => expect K (f r)) := by
  have [Cur] : Nonempty (Fin (cloud K).card) := ⟨⟨0, cloud_card_pos K⟩⟩
  unfold expect
  refine Scale.Plot.hsum_dep (a := 0) ?_ ?_
  · simpa only [Finset.card_univ, Fintype.card_fin] using bd_card K
  intro i hi
  exact (Scale.Plot.const_bd (bd_wt K i)).smul (hf _ _ (bd_s K i) (bd_t K i))

private theorem stencil_plot {a : ℋ (ℝ → Z3 → A)} {b : ℋ (ℝ → Z3 → B)}
    {k : ℋ (ℝ → X 3)}
    (ha : ∀ v : ℋ (X 3), K.Fine (c.h - c.x) v → K.Plot m (fun t => a t (x, k t + v)))
    (hb : ∀ y : ℋ (X 3), K.Fine c.h (y - x) → K.Plot m (fun t => b t (y, k t))) :
    K.Plot m (fun t => (scope c).plan.prod 1 (a t) (b t) (x, k t)) := by
  simp only [Plan.prod_eq]
  let P := (scope c).plan
  apply expect_plot
  intro s t hs ht
  apply plot_join
  · refine ha ((P.K.val ^ P.d * 1) • t) ?_
    have h := box_snd (stencil_box (P.inBox_left (x, 0) (plan_one c) ht))
    simpa only [Plan.left, Prod.snd_sub, zero_add, sub_zero] using h
  · exact hb (P.right (x, 0) s).1 (box_fst (stencil_box (P.inBox_right 0 (x, 0) hs)) :)

variable [Ep.PrismWindow]

/-- Closure under the slice stencil product (e.g., matrix product). -/
theorem Pane.prod {a : ℋ (Z3 → A)} {b : ℋ (Z3 → B)}
    (ha : Pane p d a) (hb : Pane p e b) :
    Pane p (d + e) ((scope c).plan.prod 1 a b) where
  sym hz := by
    unfold Scale.ASym
    rw [cap_eq]
    exact ((ha.stencil hz).prod (hb.stencil hz) (plan_one c)).sym
  plot hk _ hx :=
    stencil_plot (a := fun _ => a) (b := fun _ => b)
      (fun _ hv => ha.plot (hk.shift hv) hx)
      (fun _ hy => hb.plot hk (Here.shift_fine hx hy))

end

/-! ## Play estimates -/

variable [Fintype ι] [Fintype κ]

/-- Carry plots through stencil action. The frequency can vary with no
assumption beyond the plot tests on the inputs with the indicated fine shifts. -/
theorem play_plot {k : ℋ (ℝ → X 3)} {a : ℋ (ℝ → MatSym ι κ)}
    {v : ℋ (ℝ → X 3 → κ → ℂ)}
    (ha : ∀ u : ℋ (X 3), K.Fine (c.h - c.x) u → K.Plot m (fun t => a t (x, k t + u)))
    (hv : ∀ y : ℋ (X 3), K.Fine c.h (y - x) → K.Plot m (fun t => v t y)) :
    K.Plot m (fun t => play c (k t) (a t) (v t) x) :=
  stencil_plot (b := fun t z => v t z.1) ha hv

variable {a a' : ℋ (MatSym ι κ)}
variable {v v' : ℋ (X 3 → κ → ℂ)}

theorem play_constant_left {u : ℋ (Matrix ι κ ℂ)} (hu : K.Modt u)
    (hv : ∀ y : ℋ (X 3), K.Fine c.h (y - x) → K.Sym c.h e v y) :
    K.Negl (play c k (fun _ => u) v x - u *ᵥ v x) :=
  (amp_S (z := (x, k)) hv).const_left (plan_one c) (slope_lt c) hu

variable [Ep.PrismWindow]

theorem play_bound (hk : Wide p k) (hx : Here x)
    (ha : ∀ z : ℋ Z3, Region p z → K.Bd d (a z))
    (hv : ∀ y : ℋ (X 3), K.Fine c.h (y - x) → K.Bd e (v y)) :
    K.Bd (d + e) (play c k a v x) :=
  let hz : Region p (x, k) := ⟨hx, hk⟩
  (scope c).plan.prod_bd (plan_one c) (fun y h => ha y (hz.shift (stencil_box h)))
    (fun y h => hv y.1 (box_fst (stencil_box h) :))

theorem play_congr_left (hk : Wide p k) (hx : Here x)
    (ha : ∀ z : ℋ Z3, Region p z → K.Negl (a z - a' z))
    (hv : ∀ y : ℋ (X 3), K.Fine c.h (y - x) → K.Bd e (v y)) :
    K.Negl (play c k a v x - play c k a' v x) := by
  unfold play
  simp_rw [← Plan.prod_sub_left]
  intro r
  simpa only [sub_add_cancel] using! play_bound (a := a - a') hk hx (fun z hz => ha z hz (r-e)) hv

namespace Pane

variable (ha : Pane p d a) (hk : Wide p k) (hx : Here x)
include ha hk hx

/-- Action on spatial amplitudes: cap estimate, costs add. -/
theorem play_sym (hv : ∀ y : ℋ (X 3), K.Fine c.h (y - x) → K.Sym c.h e v y) :
    K.Sym c.h (d + e) (play c k a v) x := by
  have hrs := ha.stencil (z := (x, k)) ⟨hx, hk⟩
  exact (hrs.prod (amp_S hv) (plan_one c)).sym.curryLeft (fun _ _ => trivial)

/-- Principal term (ordinary product). -/
theorem play_lead (hv : ∀ y : ℋ (X 3), K.Fine c.h (y - x) → K.Sym c.h e v y) :
    K.Bd (d + e - 0.9 * c.r) (play c k a v x - a (x, k) *ᵥ v x) :=
  ((ha.stencil (z := (x, k)) ⟨hx, hk⟩).leading (amp_S hv)
    (plan_one c) (slope_lt c) (freq_lt c)).bd.mono (by price only [gaps c])

theorem play_const {u : ℋ (κ → ℂ)} (hu : K.Modt u) :
    K.Negl (play c k a (fun _ => u) x - a (x, k) *ᵥ u) :=
  (ha.stencil (z := (x, k)) ⟨hx, hk⟩).const_right (plan_one c) (freq_lt c) hu

theorem play_congr
    (hv : ∀ y : ℋ (X 3), K.Fine c.h (y - x) → K.Negl (v y - v' y)) :
    K.Negl (play c k a v x - play c k a v' x) := by
  simp_rw [← play_sub]
  intro r
  simpa only [add_sub_cancel] using
    play_bound (v := v - v') hk hx (fun _ => ha.bound) (fun y h => hv y h (r-d))

end Pane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
