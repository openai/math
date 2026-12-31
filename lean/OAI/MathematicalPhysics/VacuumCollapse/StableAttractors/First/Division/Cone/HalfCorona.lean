module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.HalfTurning
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Direction products at a fixed angle scale

Part of angular division.

* `inner`: on the cap at the limiting scale, the smallness of
  direction products is immediate with our test class.
* `outer`: on an annular angular piece at any admissible scale,
  divide these products by components of root-frequency sum (delta).
  This uses nondegeneracy of a quadratic restricted to the direction
  differences. We lift the divisor by a defect correction.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.Cone

set_option autoImplicit false

open Semi Parametrix
open Torus hiding Slow D
open scoped Accelerate
attribute [local instance] Run.curr
set_option synthInstance.maxSize 512 -- for the finite product spaces

variable [Run]

variable {b : Board}
open scoped Dominance Est
variable (c : Cone b)

/-! ### The divisor -/

omit [Run] in
private lemma chart_orth {e : Mat 4} {v : X 4} (h : Chart e v)
    (hz : e.inv.bil τ v = 0) :
    Root.q e v * e.inv 0 0 = -(speed e v ^ 2) := by
  have hs : speed e v = -(gap e v * e.inv 0 0) := by
    rw [← root_gap e v, Mat.bil_add_right, Mat.bil_smul_right, Mat.bil_axis_axis,
      Mat.bil_axis_left] at hz
    exact eq_neg_of_add_eq_zero_left hz
  rw [Mat.bil_axis_left] at hz
  rw [h.q_eq, divisor, show height e v = 0 from hz, hs]
  ring

lemma orth_lo {z : ℋ Desk} (h : Live z c.mask)
    {v : ℋ (X 4)} (hv : N.Mag 0 v.tail) (hz : Ev (b.pair z τ v = 0)) :
    N.Lo 0 (b.pair z v v) := by
  have t := (c.terrain h).banked b
  have hs : N.g.Dom (1 : ℋ ℝ) (speed (b.metric z) v) :=
    (show Beam.Path.Spot (b.metric z) v.tail from ⟨t, hv⟩).vlo
  have he : Ev (b.pair z v v * (b.metric z).inv 0 0 = -(speed (b.metric z) v ^ 2)) := by
    evt [t.temporal, hv.2.ne_zero, hz] with ht hn hz
    exact chart_orth ⟨ht, hn⟩ hz
  dominance only [hs, he, (((c.inverse_f z h).apply 0).apply 0).val]

section
variable [Cur]

def mass (q : Lift) := b.pair q.1 (c.opening q) (c.opening q)

def aperture (z : Desk) := (c.beat 1 z)⁻¹ + (c.beat 2 z)⁻¹

/-- Relation that vanishes on the graph, by spatial unit lengths. -/
def defect (q : Lift) :=
  c.aperture q.1 * (q.2 ⬝ᵥ q.2) - 2 * (q.2 ⬝ᵥ (c.opening q).tail)

def divisorSq (q : Lift) := c.mass q ^ 2 + c.defect q ^ 2

/-- Divide by mass on the graph, regularized using the defect
to keep a good divisor off the graph. -/
def counter (q : Lift) := c.mass q / c.divisorSq q

lemma Lit.defect_eq {c : Cone b} {z : Desk} (h : c.Lit z) (r : ℝ) :
    c.defect (z, r • c.turn z) = 0 := by
  rw [defect, h.opening_eq]
  change _ - 2 * (_ ⬝ᵥ (r • ((c.front 1 z).tail - (c.front 2 z).tail))) = _
  simp only [turn, h.front_tail, smul_dotProduct, sub_dotProduct, dotProduct_smul,
    dotProduct_sub, ← len_sq_dot, h.optic_unit, dotProduct_comm (c.optic 1 z),
    smul_eq_mul, aperture]
  ring

end

lemma aperture_f : c.Paint c.aperture := by
  intro z hz
  exact ((c.beat_f 1 z hz).inv (c.beat_lo hz 1)).add
    ((c.beat_f 2 z hz).inv (c.beat_lo hz 2))

lemma aperture_lo {z : ℋ Desk} (hz : Live z c.mask) : N.Lo 0 (c.aperture z) := by
  refine lo_sum (a := (c.beat 1 z)⁻¹) ?_ ((c.lit hz).mono fun h =>
    ⟨inv_nonneg.mpr (h.beat_pos 1).le, inv_nonneg.mpr (h.beat_pos 2).le⟩)
  dominance only [(c.beat_f 1 z hz).val, c.beat_lo hz 1]

namespace Surface
variable {c} {q : ℋ Lift} (h : c.Surface q) (hl : N.Lo 0 (len q.2))
include h hl

lemma divisor_lo : N.Lo 0 (c.divisorSq q) := by
  unfold divisorSq
  by_cases ha : N.Lo 0 (c.opening q).tail
  · have hm : N.Lo 0 (c.mass q) :=
      c.orth_lo h.base ⟨Scale.Bd.zero_iff.mpr h.opening_f.tail.val, ha⟩
        ((c.lit h.base).mono (Lit.opening_peak · q.2))
    dominance only [hm]
  obtain ⟨r, hr, hr'⟩ := Scale.not_lo_iff.mp ha
  have hd : N.Lo 0 (c.defect q) := by
    simp only [defect, ← len_sq_dot]
    simp only [sub_eq_add_neg]
    refine Scale.Lo.add ?_ (Scale.not_lo_iff.mpr ⟨r, hr, ?_⟩)
    · dominance only [hl, c.aperture_lo h.base]
    have hdot := (Scale.Bd.zero_iff.mpr h.mild).dot hr'
    apply Scale.Bd.neg
    have ht : N.Bd 0 (2 : ℋ ℝ) := by dominance only
    simpa using ht.mul hdot
  dominance only [hd]

lemma counter_f : Fresh q c.counter := by
  have hm := h.pair_f h.opening_f h.opening_f
  refine hm.div ((hm.pow 2).add (Fresh.pow (a := c.defect) ?_ 2)) (h.divisor_lo hl)
  unfold defect
  est [h.paint c.aperture_f, h.variable_f, h.opening_f]

end Surface

/-! ### The geometric identity -/

section
variable [Cur]

def impulse (i : Port) (z : Desk) := c.σ i * c.peak i z

def weight (i : Port) (z : Desk) := b.t i * c.impulse i z

def recoil (z : Desk) :=
  let x := fun i => ((b.t i / b.T) * c.impulse i z) • c.front i z
  x 0 - (x 1 + x 2)

def lever (n : D) (z : Desk) :=
  b.pair z (c.recoil z) (axis (X 4) n) / (c.impulse 1 z * c.impulse 2 z)

namespace Lit
variable {c} {z : Desk} (h : c.Lit z)
include h

lemma impulse_ne (i : Port) : c.impulse i z ≠ 0 :=
  mul_ne_zero (by unfold σ; cases c.signs i <;> simp [sign]) (h.peak_pos i).ne'

lemma delta_eq :
    c.delta z =
      c.weight 0 z • c.front 0 z +
      (c.weight 1 z • c.front 1 z + c.weight 2 z • c.front 2 z) := by
  simp [delta, weight, impulse, Fin.sum_univ_succ, mul_smul, h.front_w]

omit h in
lemma recoil_eq (hn : b.T ≠ 0) :
    b.T • c.recoil z =
      c.weight 0 z • c.front 0 z -
      (c.weight 1 z • c.front 1 z + c.weight 2 z • c.front 2 z) := by
  simp only [recoil, smul_sub, smul_add, smul_smul, ← mul_assoc,
    mul_div_cancel₀ _ hn, weight]

lemma resonance (hn : b.T ≠ 0) :
    b.T * b.pair z (c.recoil z) (c.delta z) =
      c.weight 1 z * c.weight 2 z *
        b.pair z (c.front 1 z - c.front 2 z) (c.front 1 z - c.front 2 z) := by
  rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, recoil_eq hn, h.delta_eq]
  simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, smul_eq_mul, h.front_null, h.symm]
  ring

/-- Resonance expressed in terms of the actual-size root frequency sum delta.
One factor pays for the mass (scaled by θ²). -/
lemma resonance_eq (hn : b.T ≠ 0) (h₁ : b.t 1 ≠ 0) (h₂ : b.t 2 ≠ 0)
    {θ : ℝ} (ht : θ ≠ 0) :
    b.T / (b.t 1 * b.t 2) * ∑ n, c.delta z n * c.lever n z =
      θ^2 * c.mass (z, θ⁻¹ • c.turn z) := by
  have he : ∑ n, c.delta z n • axis (X 4) n = c.delta z := Axes.expansion _
  simp only [lever, ← mul_div_assoc, ← Finset.sum_div]
  rw [show ∑ n, c.delta z n * b.pair z (c.recoil z) (axis (X 4) n) =
      b.pair z (c.recoil z) (c.delta z) from by
        simpa using congrArg (b.pair z (c.recoil z)) he,
    div_mul_eq_mul_div, h.resonance hn]
  dsimp only [weight, mass]
  rw [h.opening_eq, map_smul, map_smul, LinearMap.smul_apply]
  simp only [smul_eq_mul]
  field_simp [h.impulse_ne]

end Lit
end

lemma impulse_f (i : Port) : c.Paint (c.impulse i) :=
  fun z hz => (Fresh.fixed _).mul (c.peak_f i z hz)

lemma impulse_lo {z : ℋ Desk} (hz : Live z c.mask) (i : Port) :
    N.Lo 0 (c.impulse i z) := by
  unfold impulse
  dominance only [c.peak_lo hz i, Ev.all (c.σ_sq i)]

lemma recoil_f : c.Paint c.recoil := by
  intro z hz
  have hx (i : Port) :=
    ((Fresh.const (b.ratio i)).mul (c.impulse_f i z hz)).smul (c.front_f i z hz)
  exact (hx 0).sub ((hx 1).add (hx 2))

lemma lever_f (n : D) : c.Paint (c.lever n) := by
  intro z hz
  change Fresh z (fun y => (b.metric y).inv.bil (c.recoil y) (axis (X 4) n) /
    (c.impulse 1 y * c.impulse 2 y))
  unfold Mat.bil
  refine Fresh.div ?_ ((c.impulse_f 1 z hz).mul (c.impulse_f 2 z hz)) ?_
  · est [c.recoil_f z hz, c.inverse_f z hz]
  dominance only [c.impulse_lo hz 1, c.impulse_lo hz 2]

/-! ### Affording the square on a cap or corona -/

variable {c} {a : ℋ Lifted} {θ : ℋ ℝ}
  (hs : Soft θ) (hl : N.Lo (-(low b.p)/2) θ)

lemma Fan.smul (ha : c.Fan a) {u : ℋ (Lift → ℝ)}
    (hu : ∀ q : ℋ Lift, Live q a → c.Surface q → Fresh q u) :
    c.Fan (fun q => u q • a q) :=
  ha.maps (Ev.all fun _ h => by rw [image_eq_zero_of_notMem_tsupport h, smul_zero])
    (fun q h hq => (hu q h hq).smul (ha.fresh q))

def Corona (a : ℋ Lifted) :=
  ∀ q : ℋ Lift, Live q a → N.Lo 0 (len q.2)

lemma Corona.smul (ha : Corona a) (u : ℋ (Lift → ℝ)) :
    Corona (fun q => u q • a q) :=
  fun q h => ha q (h.mono fun h => tsupport_smul_subset_right _ _ h)

include hs hl

lemma inner (ht : N.Bd (-(low b.p)/2) θ) (ha : c.Fan a) :
    b.ok (2 * spread b.p) (fun z => θ^2 • run c.turn θ a z) := by
  apply ((c.tangent hs hl).ok ha.toWide).scale
  unfold fee
  dominance only [ht]

/-- Use resonance to pay for θ² on corona support. -/
lemma outer (ha : c.Fan a) (hc : Corona a) :
    b.ok (2 * spread b.p) (fun z => θ^2 • run c.turn θ a z) := by
  have hp : high b.p + low b.p ≤ b.p 1 + b.p 2 := by
    rcases le_total (b.p 1) (b.p 2) with h | h
    · rw [add_comm (b.p 1)]
      exact add_le_add (max_le (b.tri.1.trans (max_le h le_rfl)) h) (b.bounds 1).1
    exact add_le_add (max_le (b.tri.1.trans (max_le le_rfl h)) le_rfl) (b.bounds 2).1
  have hd : N.Bd (fee b.p - 2 * spread b.p) (b.T / (b.t 1 * b.t 2)) := by
    unfold fee
    dominance only [hp, b.ht 1, b.ht 2, b.hT]
  have hf (n : D) := ha.smul fun q hq h =>
    (h.paint (c.lever_f n)).mul (h.counter_f (hc q hq))
  apply ((Board.ok.sum (fun n => (c.tangent hs hl).delta_ok (hf n) n)).scale hd).congr
  intro z
  simp only [run, smul_smul, ← Finset.sum_smul, ← mul_assoc,
    ← Finset.sum_mul]
  by_cases hn : Ev (a (z, θ⁻¹ • c.turn z) ≠ 0)
  swap
  · evt [Ev.not_iff.mpr hn] with he
    simp [not_ne_iff.mp he]
  have h := ha.here (live_of_nz hn)
  evt [c.lit h.base, (h.divisor_lo (hc _ (live_of_nz hn))).ne_zero,
    hl.ne_zero, b.hT.2.ne_zero, (b.ht 1).2.ne_zero, (b.ht 2).2.ne_zero]
    with h hg ht hn h₁ h₂
  congr 1
  change c.Lit z at h
  rw [h.resonance_eq hn h₁ h₂ ht, counter, ← mul_div_assoc, div_eq_iff hg]
  rw [divisorSq, h.defect_eq]
  ring

def jump (c : Cone b) [Cur] (i : Port) (z : Desk) := c.front 1 z - c.front i z

lemma fixed_angle (ha : c.Fan a) (halt : N.Bd (-(low b.p)/2) θ ∨ Corona a)
    (k l : D) :
    b.ok (2 * spread b.p) (fun z => (c.jump 2 z k * c.jump 2 z l) • run c.turn θ a z) := by
  have hf := ha.smul fun _ _ h =>
    (h.opening_f.apply k).mul (h.opening_f.apply l)
  apply Board.ok.congr (halt.elim (fun ht => inner hs hl ht hf)
    (fun hc => outer hs hl hf (hc.smul _)))
  intro z
  simp only [run]
  evt [hl.ne_zero, Ev.imp_iff.mpr fun hn =>
    c.lit (ha.here (q := (z, θ⁻¹ • c.turn z)) (live_of_nz hn)).base]
    with ht h
  by_cases he : a (z, θ⁻¹ • c.turn z) = 0
  · simp [he]
  rw [(show c.Lit z from h he).opening_eq, smul_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, jump]
  field_simp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.Cone
