module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse

/-!
# Bookkeeping for the scene of a cut computation

Basic API independent of strong optical assumptions:
periodicity properties; adjacent cells have matching
tubes and endpoints; width computations.
See `Reach` for working with the geometry package.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section
public section

open Fifth

variable [Epoch]

/-! ## Epoch shift; shared cuts -/

section
variable [Cur]

theorem tube_shift (c : Cell) (p : Port) (n : ℤ) :
    (c.shift n).tube p = (c.tube p).shift (mark n) := by
  simp only [tube, birthEp_shift, duct_add_mark]

theorem loc_shift (c : Cell) (n : ℤ) :
    (c.shift n).loc = c.loc + X.cons (mark n) 0 :=
  event_add ..

theorem center_shift (c : Cell) (n : ℤ) :
    (c.shift n).center = c.center + mark n :=
  vertexTime_add ..

theorem clock_shift (c : Cell) (n : ℤ) (x : X 4) :
    (c.shift n).clock (x + X.cons (mark n) 0) = c.clock x + mark n :=
  vertexClock_add ..

theorem lo_shift (c : Cell) (n : ℤ) :
    (c.shift n).lo = c.lo + mark n := by
  simp only [lo, center_shift, show (c.shift n).leg = c.leg from rfl]
  split
  · exact add_sub_right_comm ..
  · exact add_right_comm ..

theorem next_shift (c : Cell) (n : ℤ) (i : Addr) :
    (c.shift n).next i = (c.next i).shift n := by
  rw [next, next, show (c.shift n).leg = c.leg from rfl, outEp_shift]
  cases c.leg <;> rfl

theorem hi_shift (c : Cell) (n : ℤ) :
    (c.shift n).hi = c.hi + mark n := by
  classical
  simp only [hi, next_shift, center_shift, tube_shift,
    show (c.shift n).leg = c.leg from rfl,
    show (c.shift n).slot = c.slot from rfl,
    show (c.shift n).Exits = c.Exits from rfl]
  cases c.leg
  · exact add_right_comm ..
  · dsimp only
    split
    · rfl
    · exact add_sub_right_comm ..

theorem aperture_shift (c : Cell) (n : ℤ) (p : Port) (r : ℝ) (x : X 4) :
    (c.shift n).Aperture p r (x + X.cons (mark n) 0) ↔ c.Aperture p r x := by
  simp only [Aperture, tube_shift, Duct.shift_back, Duct.shift_emb,
    Duct.shift_time, Duct.shift_labels, During, lo_shift, hi_shift,
    add_left_inj, add_sub_right_comm c.lo (mark n),
    add_right_comm c.hi (mark n), add_le_add_iff_right]

variable {c d : Cell} {i j : Addr}

theorem Edge.tube (h : Edge c i d j) :
    c.tube (c.port i) = d.tube (d.port j) := by
  unfold Cell.tube
  rw [h.birth, h.port]

theorem Edge.hi [CellNet] (h : Edge c i d j) : c.hi = d.lo := by
  rw [Cell.hi, lo]
  cases e : c.leg
  · rw [ite_eq_right (h.alternating.mp e), ← h.next, Cell.next, e]
    rfl
  · rename_i p
    have hl : c.leg ≠ none := by simp [e]
    have hd := not_not.mp (mt h.alternating.mpr hl)
    have hp : c.port i = p := Option.some.inj (((h.src.has h.slot).leg hl).symm.trans e)
    rw [ite_eq_left hd]
    dsimp only
    rw [ite_eq_right h.alive, ← hp, h.src.slot h.slot, h.next]

theorem Edge.cut [CellNet] (h : Edge c i d j) :
    c.outCut (c.port i) = d.inCut (d.port j) := by
  simp only [outCut, ite_eq_right h.alive, h.src.slot h.slot, h.next, inCut, h.birth, h.hi]
  rw [h.port]

end

variable {c : ℋ Cell} {p : ℋ Port} {x : ℋ (X 4)}

theorem near_shift (n : ℋ ℤ) :
    Near (c.shift n) p (x + X.cons (mark n) 0) ↔ Near c p x := by
  unfold Near
  simp only [aperture_shift]

theorem view_shift (n : ℋ ℤ) :
    (view (c.shift n)).has (x + X.cons (mark n) 0) ↔ (view c).has x := by
  simp only [view, near_shift]
  rfl

theorem Near.view (h : Near c p x) (hp : Ev (c.Has p)) : (Cell.view c).has x :=
  ⟨_, hp, h⟩

theorem view_rootView (hc : Ev c.Ok) : (view c).Sub (rootView c.vertex c.ep) :=
  fun _ h => ⟨⟨_, by evt [hc]; exact ⟨hc, rfl, rfl⟩, h⟩, .refl⟩

/-! ## Widths and apertures -/

section
open scoped Price

theorem width_mag (r : ℝ) : K.Mag (r*a) (H.val ^ r) := by
  refine (K.pow_mag (r*a)).congr ?_
  evt []
  rw [mul_comm, Real.rpow_mul K.pos.le]
  rfl

theorem cut_pos [Cur] : 0 < cutWidth := Real.rpow_pos_of_pos H.pos _

theorem cut_mag : K.Mag (-0.998*a) cutWidth := width_mag _

theorem clear_pos [Cur] : 0 < clearWidth := Real.rpow_pos_of_pos H.pos _

theorem clear_mag : K.Mag (-0.9994*a) clearWidth := width_mag _

omit [Epoch] in
theorem narrower {E : Type} [Norm E] {u : ℋ E} {b d r : ℝ}
    (hu : K.Bd b u) (hd : b < d) {w : ℋ ℝ} (hw : K.Lo d w)
    (wp : Ev (0 < w)) (hr : 0 < r) :
    Ev (‖u‖ ≤ r * w) := by
  have h := (K.const_mag hr.ne').lo.mul hw
  rw [zero_add] at h
  evt [wp, hu.ev_lt h hd] with hw hu
  exact (Real.norm_of_nonneg (mul_pos hr hw).le ▸ hu.le)

variable [Cur]

theorem During.mono {r r' t : ℝ} {c : Cell} (h : c.During r t)
    (hr : r ≤ r') : c.During r' t := by
  unfold During at *
  price [cut_pos]

theorem Wide.mono {r r' : ℝ} {y : X 3} (h : Wide r y)
    (hr : r ≤ r') : Wide r' y :=
  h.trans (by price [clear_pos])

theorem Aperture.mono {c : Cell} {p : Port} {r r' : ℝ} {x : X 4}
    (h : c.Aperture p r x) (hr : r ≤ r') : c.Aperture p r' x :=
  ⟨h.1, h.2.1.mono hr, h.2.2.mono hr⟩

theorem int_ends {c : Cell} (h : c.leg = none) :
    c.lo = c.center - cutWidth ∧ c.hi = c.center + cutWidth := by
  simp [lo, hi, h]

theorem lo_bounds (c : Cell) : c.lo ≤ c.center + cutWidth ∧ c.center - cutWidth ≤ c.lo := by
  unfold lo; split <;> price only [cut_pos]

end

theorem Near.aperture (hx : Near c p x) {r : ℝ} (hr : 1 ≤ r) :
    Ev (c.Aperture p r x) := by
  obtain ⟨s, hs, h⟩ := hx
  evt [h]
  exact h.mono (hs.le.trans hr)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
