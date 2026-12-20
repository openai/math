module

public import OAI.NumberTheory.BSD.Prob.Energy.Probe
public import OAI.NumberTheory.BSD.Prob.Degree.Tilt
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Scalar energy under tilt, constant shift

Tilt doesn't affect finiteness or domain (arbitrary tilting flag).
In the case of shift (tilt by a constant flag), we have an exact formula
for the change in energy, by translating the candidate flags.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree

open MeasureTheory Filter HeckeWeil.AR ShaFiniteness

variable {L : Type*} [RankLat L] (D : Degree L)
variable {x y : F L} {c : ℝ}

/-! ## Tilt -/

lemma layer_tilt {t : ℝ} (hx : D.reg (cut x t)) (y : F L) :
    layer (D.tilt y).d x t = layer D.d x t + layer (fun u => pair (indic u) y) x t := by
  simp only [layer, D.d_tilt hx, D.d_tilt D.reg_top]
  split <;> ring

@[simp] lemma simple_tilt : (D.tilt y).Simple x ↔ D.Simple x :=
  ⟨fun hx => ⟨hx.simple, hx.reg⟩, fun hx => ⟨hx.simple, hx.reg⟩⟩

lemma Simple.tilt {D : Degree L} (hx : D.Simple x) (y : F L) : (D.tilt y).Simple x :=
  (D.simple_tilt).mpr hx

@[simp] lemma regular_tilt : (D.tilt y).Regular x ↔ D.Regular x := by
  have hi : Integrable (layer (fun u => pair (indic u) y) x) := integrable_layer_pair x y
  constructor
  · intro hx
    refine ⟨hx.reg, (hx.int.sub hi).congr ?_⟩
    exact hx.reg.mono fun _ ht => sub_eq_iff_eq_add.mpr (D.layer_tilt ht y)
  · intro hx
    exact ⟨hx.reg, (hx.int.add hi).congr
      (hx.reg.mono fun _ ht => (D.layer_tilt ht y).symm)⟩

lemma Regular.tilt {D : Degree L} (hx : D.Regular x) (y : F L) : (D.tilt y).Regular x :=
  (D.regular_tilt).mpr hx

lemma spread_tilt (hx : D.Regular x) (y : F L) :
    (D.tilt y).spread x = D.spread x + pair x y := by
  unfold spread ShaFiniteness.spread
  rw [← integral_layer_pair, ← integral_add hx.int (integrable_layer_pair x y)]
  exact integral_congr_ae (hx.reg.mono fun _ ht => D.layer_tilt ht y)

lemma obj_tilt (hx : D.Regular x) (y : F L) :
    (D.tilt y).obj x = D.obj x + pair x y := by
  rw [obj, obj, spread_tilt D hx]
  ring

lemma Growth.tilt {D : Degree L} (h : D.Growth c) (y : F L) :
    (D.tilt y).Growth (c + size y) := by
  intro z hz
  rw [simple_tilt] at hz
  rw [D.spread_tilt hz.regular, add_mul, pair_comm]
  exact add_le_add (h _ hz) (pair_le ..)

lemma Growth.of_tilt {D : Degree L} (h : (D.tilt y).Growth c) :
    D.Growth (c + size y) := by
  intro z hz
  have hz' := h _ (hz.tilt y)
  rw [D.spread_tilt hz.regular, pair_comm] at hz'
  rw [add_mul]
  exact le_trans (le_sub_iff_add_le.mpr hz') (by
    rw [sub_eq_add_neg]
    exact add_le_add le_rfl ((neg_le_abs _).trans (abs_pair_le ..)))

lemma Finite.tilt {D : Degree L} (h : D.Finite) (y : F L) : (D.tilt y).Finite :=
  (h.growth.tilt y).finite

@[simp] lemma finite_tilt : (D.tilt y).Finite ↔ D.Finite :=
  ⟨fun h => h.growth.of_tilt.finite, fun h => h.tilt y⟩

/-! ## Constant shift -/

variable {s : ℝ}

@[simp] lemma simple_shift : (D.shift s).Simple x ↔ D.Simple x := by
  rw [← tilt_anchor, simple_tilt]

@[simp] lemma regular_shift : (D.shift s).Regular x ↔ D.Regular x := by
  rw [← tilt_anchor, regular_tilt]

@[simp] lemma finite_shift : (D.shift s).Finite ↔ D.Finite := by
  rw [← tilt_anchor, finite_tilt]

lemma Finite.shift {D : Degree L} (h : D.Finite) (s : ℝ) : (D.shift s).Finite :=
  D.finite_shift.mpr h

lemma spread_shift (hx : D.Regular x) (s : ℝ) :
    (D.shift s).spread x = D.spread x + s * len x := by
  rw [← tilt_anchor, D.spread_tilt hx, pair_anchor]

lemma obj_shift_shift (hx : D.Simple x) (s : ℝ) :
    (D.shift s).obj (HeckeWeil.AR.shift x s) =
      D.obj x + (s * D.d ⊤ + total L * s ^ 2 / 2) := by
  rw [obj, obj, spread_shift D (hx.shift s).regular, hx.spread_shift,
    len_shift, size_sq_shift, rate_F]
  ring

lemma energy_shift (h : D.Finite) (s : ℝ) :
    (D.shift s).energy = D.energy + (s * D.d ⊤ + total L * s ^ 2 / 2) := by
  apply le_antisymm
  · apply Bound.energy_le
    intro x hx
    rw [simple_shift] at hx
    have he := D.obj_shift_shift (hx.shift (-s)) s
    rw [shift_neg_shift] at he
    exact he.trans_le (add_le_add (h.bound _ (hx.shift _)) le_rfl)
  · apply le_sub_iff_add_le.mp
    apply Bound.energy_le
    intro x hx
    rw [le_sub_iff_add_le, ← D.obj_shift_shift hx]
    exact (h.shift s).bound _ (D.simple_shift.mpr (hx.shift s))

lemma supports_shift (hx : D.Supports x) (s : ℝ) :
    (D.shift s).Supports (HeckeWeil.AR.shift x s) := by
  intro z hz
  rw [simple_shift] at hz
  rw [spread_shift D hz.regular, pair_shift_left]
  exact add_le_add (hx z hz) le_rfl

lemma probe_shift (h : D.Finite) (s : ℝ) :
    (D.shift s).probe = HeckeWeil.AR.shift D.probe s := by
  refine ((D.supports_shift h.supports s).eq_probe ?_).symm
  rw [size_sq_shift, D.energy_shift h, h.len_probe, h.size_sq, rate_F]
  exact le_of_eq (by ring)

/-! ## A lower bound for energy increase under a charge -/

/-- Tilt by a regular flag increases energy at least by degree on the flag
plus half its squared size. No closedness needed.
Compare against support of the tilted system at both an old candidate and
the charge flag; use the cone sum. -/
lemma energy_le_tilt (h : D.Finite) (hx : D.Regular x) :
    D.energy + D.spread x + size x ^ 2 / 2 ≤ (D.tilt x).energy := by
  apply le_sub_iff_add_le.mp
  apply le_sub_iff_add_le.mp
  apply Bound.energy_le
  intro y hy
  have hx' := (h.tilt x).supports.spread_le (hx.tilt x)
  have hy' := (h.tilt x).supports _ (hy.tilt x)
  rw [spread_tilt D hx, pair_self, pair_comm] at hx'
  rw [pair_comm, spread_tilt D hy.regular] at hy'
  have hp := (add_le_add hy' hx').trans (pair_cadd ..)
  rw [pair_eq (cadd y x), size_sq_cadd, (h.tilt x).size_sq] at hp
  rw [obj]
  cash only [hp, sq_nonneg (dist (cadd y x) (D.tilt x).probe)]

end OAI.NumberTheory.BSD.Degree
