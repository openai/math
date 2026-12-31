module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Crest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Iris
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Geometry of the belt domains

Height, level, coves; Cartesian-polar dictionary. Construction of the
stationary band for the optical analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shoal

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open Set Cal
open scoped Gear

section
open scoped ZoomCalc.KGrow KArith KArith.Vector
section
variable [Zoom] {x y : KV 4}

theorem small {a : K} (h : High 0 a) : |a| ≤ 0.00001 := by
  exact (h.abs_lt (show Low 0 (0.00001 : K) by kgrow [])).le.trans
    (abs_of_nonneg (by karith)).le

variable [Gear] {q : ℝ}

theorem high_srad (h : High q (x-y)) : High q (srad x - srad y) :=
  let ⟨_, g, e⟩ := h
  ⟨_, g, price_srad_sub e⟩

omit [Gear] in
private theorem dir (x : KV 4) : sdir x = ksp (dr x) :=
  (ksp_ktx ..).symm

theorem dot_dir (h : 0 < srad x) : sdir x ⬝ᵥ sdir x = 1 := by
  have e : dr x = ktx 0 (sdir x) := rfl
  simpa only [e, ktx_dotProduct, mul_zero, zero_add] using dr_dot_self h

theorem frame (h : 0 < srad x) : sdir x ∈ heightDom := by
  show High 0 (_ - 1)
  rw [dot_dir h, sub_self]
  exact .zero

theorem hol_dir (h : Low 0 (srad x)) : Hol sdir (disc 0 x) := by
  rw [funext dir]
  exact fun _ e m => (hol_dr h e m).ksp

theorem high_dir (h : Low 0 (srad x)) (hq : 0 ≤ q) (hy : High q (y-x)) :
    High q (sdir y - sdir x) := by
  rw [dir, dir]
  exact High.ksp (by
    simpa only [zero_add, sub_zero] using
      (hol_dr h).high_sub_disc (fun z _ => price_dr z) (mem_disc.mpr (hy.mono hq))
        mem_disc_self hy)

theorem positive (h : Low 0 (srad x)) : 0 < srad x :=
  (srad_nonneg x).lt_of_ne h.ne_zero.symm

theorem low_disc (h : Low 0 (srad x)) (hy : y ∈ disc 0 x) : Low 0 (srad y) := by
  have t := h.add (high_srad hy)
  rwa [add_sub_cancel] at t

end

section
variable [Request] [Design] [Block]

theorem heightWidth_le : (s 271 : ℝ) ≤ width := by
  unfold width
  eprice []

abbrev κ := mon width

theorem south : 0 < T.sZ := mon_pos _
theorem pos : 0 < κ := mon_pos _

theorem south_small : T.sZ ≤ 0.00001 :=
  (le_abs_self _).trans (small ((Price.mon T.sVal).high (by eprice [])))

theorem tiny : κ ≤ 0.00001 * T.sZ := by
  have h : High T.sVal κ := (Price.mon width).high (by unfold width; eprice [])
  have g : Low T.sVal (0.00001 * T.sZ) := by kgrow []
  exact (le_abs_self _).trans ((h.abs_lt g).le.trans
    (abs_of_nonneg (by karith [south])).le)

/-- Saturated relation on radii. -/
def Shore (a b : K) := a ≤ b ∨ High width (a-b)

namespace Shore
variable {a b c : K}

theorem of_le (h : a ≤ b) : Shore a b := Or.inl h

theorem bound (h : Shore a b) : a ≤ b + κ := by
  cases h with
  | inl h => karith [h, pos]
  | inr h => karith [(abs_lt.mp h.abs_lt_mon).2]

private theorem squeeze {u v : K} (h : High width v) (h' : 0 ≤ u) (h'' : u ≤ v) :
    High width u :=
  h.of_abs_le ((abs_of_nonneg h').le.trans (h''.trans (le_abs_self _)))

theorem trans (h : Shore a b) (g : Shore b c) : Shore a c := by
  rcases le_total a c with l|l
  · exact .of_le l
  have p := sub_nonneg.mpr l
  rcases h with h|h <;> rcases g with g|g
  · exact .of_le (h.trans g)
  · exact Or.inr (squeeze g p (by karith [h]))
  · exact Or.inr (squeeze h p (by karith [g]))
  · exact Or.inr (h.sub_trans g)

theorem add (h : Shore a b) (c : K) : Shore (a+c) (b+c) := by
  rcases h with h | h
  · exact .of_le (by karith [h])
  · exact Or.inr (by rwa [add_sub_add_right_eq_sub])

theorem swap (a b : K) : Shore a b ↔ a ≤ b ∨ High width (b-a) :=
  or_congr Iff.rfl ⟨High.sub_symm, High.sub_symm⟩
end Shore

variable {x y : KV 4} {r p : K}

theorem within_bound (hx : x ∈ within r) : srad x ≤ r + κ := Shore.bound hx

theorem wide_mem :
    x ∈ wide r ↔ Shore (srad x) r ∧ Shore (3 + 0.035 * T.sZ) (srad x) := by
  rw [Shore.swap (3 + _), ← sub_sub]
  rfl

theorem wide_lower (hx : x ∈ wide r) : 3 ≤ srad x := by
  karith [(wide_mem.mp hx).2.bound, tiny, south]

theorem wide_of (hl : 3 + 0.035*T.sZ ≤ srad x) (hu : srad x ≤ r) :
    x ∈ wide r :=
  wide_mem.mpr ⟨.of_le hu, .of_le hl⟩

theorem wide_mono (hle : p ≤ r) : wide p ⊆ wide r :=
  fun _ hx => ⟨Shore.trans hx.1 (.of_le hle), hx.2⟩

section
variable [Gear] {q : ℝ}

theorem wide_cove : Cove width (wide r) where
  time _ _ hx := wide_mem.mpr (by rw [srad_shiftT]; exact wide_mem.mp hx)
  axial _ _ hx := wide_mem.mpr (by rw [srad_rot]; exact wide_mem.mp hx)
  flip _ hx := wide_mem.mpr (by rw [srad_parity]; exact wide_mem.mp hx)
  thick x hx y hy := by
    have t := high_srad hy
    exact wide_mem.mpr
      ⟨Shore.trans (Or.inr t) hx.1, (wide_mem.mp hx).2.trans (Or.inr t.sub_symm)⟩

theorem wide_lagoon : Lagoon (wide 4.4) where
  toCove := wide_cove
  lower _ hx := (show (2.1 : K) ≤ 3 by karith).trans (wide_lower hx)
  upper x hx :=
    (show Price 0 (5 : K) by kgrow []).of_le (srad_nonneg _)
      (by karith [within_bound hx.1, tiny, south_small])

end

variable [Morn]

def rise (x : KV 4) : K := Morn.height (sdir x)
def level (x : KV 4) : K := srad x - 3 - rise x

theorem outer_mem :
    x ∈ outer r ↔ Shore (srad x) r ∧ 0 < srad x ∧ Shore 0 (level x) := by
  rw [Shore.swap 0, sub_zero]
  unfold level rise
  rw [sub_sub, sub_nonneg, ← sub_sub]
  rfl

variable [Gear] [Morn.Ready] {q : ℝ}
open Morn.Ready

theorem rise_cost (hx : 0 < srad x) : Price T.sVal (rise x) :=
  height_ok.price _ (frame hx)

theorem rise_hol (hx : Low 0 (srad x)) :
    Hol rise (disc (s 271) x) :=
  (height_ok.reg.hol _ (frame (positive hx))).comp
    ((hol_dir hx).mono (disc_anti height_ok.reg.width))
    (fun _ hy => high_dir hx height_ok.reg.width hy)

theorem rise_high (hq : (s 271 : ℝ) ≤ q) (hx : Low 0 (srad x)) (hy : High q (y-x)) :
    High q (rise y - rise x) :=
  ((rise_hol hx).high_sub_disc
    (fun _ hz => rise_cost (positive (low_disc hx (disc_anti height_ok.reg.width hz))))
    (mem_disc.mpr (hy.mono hq)) mem_disc_self hy).mono (by eprice [])

theorem rise_size (hx : 0 < srad x) :
    0.06*T.sZ ≤ rise x ∧ rise x ≤ 0.24*T.sZ :=
  let b := height_ok.size _ (dot_dir hx)
  ⟨b.1, b.2.trans (mul_le_mul_of_nonneg_right
    (by karith [mon_pos (s 270)]) south.le)⟩

theorem rise_lifts : LiftsOn rise {x | 0 < srad x} := by
  have h : LiftsOn sdir {x | 0 < srad x} := by
    rw [funext dir]
    exact .pi fun i => model_dr.lifts.apply i.succ
  exact height_ok.reg.lifts.comp h (fun _ hx => frame hx)

omit [Morn.Ready] in
theorem rise_time (t : K) (x : KV 4) : rise (shiftT t x) = rise x := by
  simp only [rise, dir, dr_shiftT]

theorem rise_axial (z : K) (hx : 0 < srad x) : rise (rot z x) = rise x := by
  unfold rise
  rw [dir, dr_rot]
  exact height_ok.spin _ (frame hx) z

theorem rise_flip (hx : 0 < srad x) : rise (parity x) = rise x := by
  unfold rise
  rw [dir, dr_parity, parity, ksp_ktx, ← dir]
  exact height_ok.even _ (frame hx)

theorem level_high (hx : Low 0 (srad x)) (hy : High width (y-x)) :
    High width (level y - level x) := by
  rw [level, level, sub_sub_sub_comm, sub_sub_sub_cancel_right]
  exact (high_srad hy).sub (rise_high heightWidth_le hx hy)

theorem level_hol (hx : Low 0 (srad x)) :
    Hol level (disc width x) :=
  (((hol_srad hx).mono (disc_anti Crest.width_pos.le)).sub (.const _)).sub
    ((rise_hol hx).mono (disc_anti heightWidth_le))

theorem level_lifts : LiftsOn level {x | 0 < srad x} :=
  ((model_srad.lifts.mono (subset_univ _)).sub (.const _)).sub rise_lifts

theorem outer_wide (hx : x ∈ outer r) : x ∈ wide r := by
  have h := (outer_mem.mp hx).2.2.bound
  unfold level at h
  exact ⟨hx.1, Or.inl (by karith [h, (rise_size hx.2.1).1, tiny, south])⟩

omit [Morn] [Morn.Ready] [Gear] in
theorem wide_low (hx : x ∈ wide r) : Low 0 (srad x) := by kgrow [wide_lower hx]

theorem outer_cove : Cove width (outer r) where
  thick x hx y hy :=
    have a := wide_low (outer_wide hx)
    have b := outer_mem.mp hx
    outer_mem.mpr
      ⟨Shore.trans (Or.inr (high_srad hy)) b.1,
        positive (low_disc a (disc_anti Crest.width_pos.le hy)),
        b.2.2.trans (Or.inr (level_high a hy).sub_symm)⟩
  time _ _ hx := outer_mem.mpr (by
    unfold level
    rw [srad_shiftT, rise_time]
    exact outer_mem.mp hx)
  axial _ _ hx := outer_mem.mpr (by
    unfold level
    rw [srad_rot, rise_axial _ hx.2.1]
    exact outer_mem.mp hx)
  flip _ hx := outer_mem.mpr (by
    unfold level
    rw [srad_parity, rise_flip hx.2.1]
    exact outer_mem.mp hx)

theorem outer_lagoon : Lagoon (outer 4.4) where
  toCove := outer_cove
  lower _ hx := wide_lagoon.lower (outer_wide hx)
  upper _ hx := wide_lagoon.upper (outer_wide hx)

omit [Morn.Ready] [Gear] in
theorem outer_mono (hle : p ≤ r) : outer p ⊆ outer r :=
  fun _ hx => ⟨Shore.trans hx.1 (.of_le hle), hx.2⟩

/-! ### Round radial chart -/

abbrev swell : Move := roundToRaw Morn.height
abbrev ebb : Move := rawToRound Morn.height

theorem facts : RoundFacts (s 271) Morn.height :=
  height_ok.reg.facts

theorem swell_core (h : srad x ∈ Icc 2.8 3.6) :
    srad (swell x) = srad x + rise x := by
  unfold swell
  rw [facts.radius, roundCut, K.smoothTransition.one_of_one_le (by karith [h.1]),
    K.smoothTransition.one_of_one_le (by karith [h.2]), one_mul, one_mul]
  rfl

theorem swell_level (h : srad x ∈ Icc 2.8 3.6) :
    level (swell x) = srad x - 3 := by
  rw [level, swell_core h, sub_right_comm]
  simp only [rise, swell, facts.toRaw.dir, add_sub_cancel_right]

theorem swell_cost (x : KV 4) : Price T.sVal (swell x - x) := by
  by_cases hx : srad x ∈ Ioo 2.7 3.7
  · have h : Price 0 (roundCut (srad x)) := by
      unfold roundCut
      rw [← add_zero (0 : ℝ)]
      exact (Price.smoothTransition _).mul (Price.smoothTransition _)
    have hp := (h.mul (rise_cost (x := x) (by karith [hx.1]))).smul (price_dr x)
    simp only [zero_add, add_zero] at hp
    rw [swell, roundToRaw, add_sub_cancel_left]
    exact hp
  · rw [swell, facts.toRaw.off hx, sub_self]
    exact .zero

omit [Morn] [Gear] [Morn.Ready] in
theorem gap : (s 271 : ℝ) < T.sVal := by
  eprice []

theorem swell_drift (x : KV 4) : Drift (s 271) T.sVal swell x :=
  ⟨gap, facts.toRaw.hol x, fun y _ => swell_cost y⟩

theorem ebb_drift (x : KV 4) : Drift (s 271) T.sVal ebb x :=
  ⟨gap, facts.fromRaw.hol x, fun y _ => by
    have h := swell_cost (ebb y)
    rw [show swell (ebb y) = y from facts.right _] at h
    exact h.sub_symm⟩

theorem swell_reg : RegularZ width swell univ :=
  RegularZ.weaken ⟨facts.toRaw.lifts.mono (subset_univ _), fun _ _ => facts.toRaw.hol _⟩
    heightWidth_le

theorem ebb_reg : RegularZ width ebb univ :=
  RegularZ.weaken ⟨facts.fromRaw.lifts.mono (subset_univ _), fun _ _ => facts.fromRaw.hol _⟩
    heightWidth_le

theorem swell_axial (hx : 0 < srad x) (z : K) : swell (rot z x) = rot z (swell x) := by
  unfold swell roundToRaw
  rw [srad_rot, show Morn.height (sdir (rot z x)) = _ from rise_axial z hx,
    dr_rot, ← rotM_mulVec z (x + _), Matrix.mulVec_add, Matrix.mulVec_smul,
    rotM_mulVec, rotM_mulVec]
  rfl

theorem swell_flip (hx : 0 < srad x) : swell (parity x) = parity (swell x) := by
  unfold swell roundToRaw
  rw [srad_parity, show Morn.height (sdir (parity x)) = _ from rise_flip hx,
    dr_parity, ← parityM_mulVec (x + _), Matrix.mulVec_add, Matrix.mulVec_smul,
    parityM_mulVec, parityM_mulVec]
  rfl

theorem swell_injective : Function.Injective swell :=
  (show Function.LeftInverse ebb swell from facts.left).injective

theorem ebb_level (hx : srad x ∈ Icc 2.81 3.59) :
    srad (ebb x) - 3 = level x := by
  have h := abs_le.mp (small (high_srad (facts.fromRaw.high x)))
  unfold ebb
  rw [← swell_level (by constructor <;> karith [h.1, h.2, hx.1, hx.2]), swell, facts.right]

open Screen

def cape : Set (KV 4) := extAF width ∩ within 4.4

section
omit [Morn] [Morn.Ready]

omit [Gear] in
theorem AF_mem : x ∈ extAF width ↔ Shore 0 (srad x - 3) := by
  rw [Shore.swap, sub_zero, sub_nonneg]
  rfl

omit [Gear] in
theorem AF_lower (hx : x ∈ extAF width) : 2.99 ≤ srad x := by
  karith [(AF_mem.mp hx).bound, tiny, south_small]

omit [Gear] in
theorem cape_mem :
    x ∈ cape ↔ Shore 3 (srad x) ∧ Shore (srad x) 4.4 := by
  rw [Shore.swap]
  rfl

theorem cape_lagoon : Lagoon cape where
  time _ _ hx := cape_mem.mpr (by rw [srad_shiftT]; exact cape_mem.mp hx)
  axial _ _ hx := cape_mem.mpr (by rw [srad_rot]; exact cape_mem.mp hx)
  flip _ hx := cape_mem.mpr (by rw [srad_parity]; exact cape_mem.mp hx)
  thick _ hx _ hy :=
    cape_mem.mpr
      ⟨(cape_mem.mp hx).1.trans (Or.inr (high_srad hy).sub_symm),
        Shore.trans (Or.inr (high_srad hy)) hx.2⟩
  lower _ hx := by karith [AF_lower hx.1]
  upper _ hx := (show Price 0 (5:K) by kgrow []).of_le
    (srad_nonneg _) (by karith [within_bound hx.2, tiny, south_small])
end

theorem outer_of_far (hl : 3.01 ≤ srad x) (hu : x ∈ within r) :
    x ∈ outer r :=
  have hp : 0 < srad x := by karith [hl]
  ⟨hu, hp, Or.inl (by
    change 3 + rise x ≤ srad x
    karith [hl, (rise_size hp).2, south_small])⟩

omit [Morn] [Morn.Ready] in
private theorem within_move {f : Move} (h : IsRoundMap (s 271) f)
    (hx : x ∈ within 4.4) : f x ∈ within 4.4 := by
  by_cases ha : srad x ∈ Ioo 2.7 3.7
  · exact Or.inl (by karith [ha.2, (abs_le.mp (small (high_srad (h.high x)))).2])
  · rwa [h.off ha]

theorem swell_maps : MapsTo swell cape (outer 4.4) := by
  intro x hx
  have a := AF_lower hx.1
  have b := (abs_le.mp (small (high_srad (facts.toRaw.high x)))).1
  have c := within_move facts.toRaw hx.2
  rcases le_total (srad x) 3.6 with h|h
  · exact outer_mem.mpr ⟨c, by unfold swell; karith [a, b], by
      rw [swell_level ⟨by karith [a], h⟩]
      exact AF_mem.mp hx.1⟩
  · exact outer_of_far (by unfold swell; karith [h, b]) c

theorem ebb_maps : MapsTo ebb (outer 4.4) cape := by
  intro x hx
  refine ⟨?_, within_move facts.fromRaw hx.1⟩
  rcases le_total (srad x) 3.59 with h|h
  · rw [AF_mem, ebb_level ⟨by karith [wide_lower (outer_wide hx)], h⟩]
    exact (outer_mem.mp hx).2.2
  · exact Or.inl (by
      unfold ebb
      karith [h, (abs_le.mp (small (high_srad (facts.fromRaw.high x)))).1])

end

/-! ### Polar angles -/

theorem cos_bound_raw {y : ℝ} (hy : |y| ≤ 1.56) : 0.004 ≤ Real.cos y := by
  have p : 0.01 ≤ Real.pi / 2 - |y| := by karith [Real.pi_gt_d2, hy]
  have q : 0.5 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    karith [Real.pi_le_four]
  rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
  exact le_trans (by karith [mul_le_mul q p (by karith) (by karith [q])])
    (Real.mul_le_sin (by karith [p]) (by karith [abs_nonneg y]))

section
variable [Zoom]

theorem pi_lower : (3.14:K) ≤ K.pi :=
  (readsScientific ..).le .pi_const (.of_forall Real.pi_gt_d2.le)

theorem cos_bound {y : K} (hy : |y| < 1.56) : 0.004 ≤ y.cos :=
  (readsScientific ..).le (Reads.rep y).cos
    (((Reads.rep y).abs.ev_lt (readsScientific ..) hy).mono (fun g => cos_bound_raw g.le))

theorem unit_price (z y : K) : Price 0 (unit z y) := by
  have one : (0:ℝ)+0 = 0 := add_zero _
  apply price_pi_iff.mpr
  intro i
  fin_cases i
  · exact one ▸ (Price.cos y).mul (Price.cos z)
  · exact one ▸ (Price.cos y).mul (Price.sin z)
  · exact Price.sin y

variable {p : ℝ} {x y : KV 4}

theorem patch (hx : 0 < x 2) (hy : |x 3| < 1.56) : x ∈ polarDom :=
  ⟨hx, by karith [hy, pi_lower]⟩

private theorem center (hx : Price 0 (x 2)) (hy : y ∈ disc 0 x) :
    Price 0 (polar y - ktx (x 0) 0) := by
  have a := (mem_disc.mp hy).price
  have b : Price 0 (y 2) := price_of_diff (a.apply 2) hx
  rw [polar, ← ktx_sub, sub_zero]
  exact (show Price 0 (y 0 - x 0) from a.apply 0).ktx
    (by simpa only [add_zero] using b.smul (unit_price (y 1) (y 3)))

variable [Gear]

theorem polar_high (hx : Price 0 (x 2)) (hp : 0 ≤ p) (hy : y ∈ disc p x) :
    polar y ∈ disc p (polar x) := by
  have h := ((hol_polar x).sub (Hol.const (ktx (x 0) 0))).high_sub_disc
    (fun _ => center hx) (disc_anti hp hy) mem_disc_self (mem_disc.mp hy)
  rwa [sub_sub_sub_cancel_right, zero_add, sub_zero] at h

theorem polar_jac (hx : Price 0 (x 2)) : Price 0 (Jac polar x) := by
  have h := jac_cost (hol_polar x) (Hol.const (ktx (x 0) 0)) (fun _ => center hx)
  have hz : Jac (fun _ => ktx (x 0) (0 : KV 3)) x = 0 :=
    Matrix.ext (fun _ _ => difZ_const ..)
  rwa [hz, sub_zero, sub_zero] at h

theorem polarReg (hp : 0 ≤ p) : RegularZ p polar univ :=
  ⟨model_polar.lifts.mono (subset_univ _), fun x _ => (hol_polar x).mono (disc_anti hp)⟩

theorem polarChart {U V} {g : Pot} (hp : 0 ≤ p) (h : RegularZ p g U)
    (hm : MapsTo polar V U) (hr : ∀ x ∈ V, Price 0 (x 2)) :
    RegularZ p (chart polar g) V :=
  regChart ((polarReg hp).mono (subset_univ _)) h hm (fun x hx _ => polar_high (hr x hx) hp)

theorem polar_dir (hx : x ∈ polarDom) : sdir (polar x) = unit (x 1) (x 3) := by
  rw [sdir, srad_polar hx, polar, ksp_ktx, inv_smul_smul₀ hx.1.ne']

theorem unit_mem (z t : K) : unit z t ∈ heightDom := by
  show High 0 (_ - 1)
  rw [dot_unit, sub_self]
  exact .zero

private theorem unit_turn (z t : K) :
    unit z t = ksp (rot z (ktx 0 (unit 0 t))) := by
  have h := polar_shiftZ z (vec4 0 0 1 t)
  simp only [polar, AxK.shiftZ, vec4_0, vec4_1, vec4_2, vec4_3, zero_add, one_smul] at h
  rw [← h, ksp_ktx]

private theorem holY (t : K) : Hol (unit 0) (disc 0 t) := by
  have m : MapsTo (fun u => ((0:K), u)) (disc 0 t) (disc 0 ((0:K), t)) :=
    fun _ hx => high_prod_iff.mpr ⟨show High 0 ((0:K)-0) by rw [sub_self]; exact .zero, hx⟩
  have h := (hol_unit 0 t).comp ((Hol.const _).pair Hol.id) m
  exact h

theorem highY {t u : K} (hp : 0 ≤ p) (hu : u ∈ disc p t) :
    unit 0 u ∈ disc p (unit 0 t) := by
  have h := (holY t).high_sub_disc (fun _ _ => unit_price _ _) (disc_anti hp hu)
    mem_disc_self (mem_disc.mp hu)
  simpa only [zero_add, sub_zero, mem_disc] using h

end

variable [Request] [Design] [Block] {x y : KV 4}
open G.Aurora (yard)

theorem yard_range (hx : x ∈ yard) : x 2 ∈ Icc 3 3.01 := by
  obtain ⟨a, b⟩ := Crest.yard_radius hx
  exact ⟨by karith [a, south], by karith [b, south_small]⟩

theorem yard_patch (hx : x ∈ yard) : x ∈ polarDom :=
  patch (by karith [(yard_range hx).1]) (by karith [hx.2])

theorem yard_price (hx : x ∈ yard) : Price 0 (x 2) := by
  obtain ⟨a, b⟩ := yard_range hx
  kgrow [a, b]

theorem yard_maps [Gear] : MapsTo polar yard (wide 4.4) := by
  intro x hx
  apply wide_of
  · rw [srad_polar (yard_patch hx)]
    karith [(Crest.yard_radius hx).1, south]
  · rw [srad_polar (yard_patch hx)]
    karith [(yard_range hx).2]

theorem yard_cyl [Gear] (hx : x ∈ yard) : ExactPrice 0 (cylrad (polar x)) := by
  rw [cylrad_polar (yard_patch hx)]
  kgrow [(yard_range hx).1, yard_price hx, cos_bound (y := x 3) (by karith [hx.2])]

theorem yard_near (hx : x ∈ yard) (hy : y ∈ disc 0 x) :
    y ∈ polarDom ∧ 2.99 ≤ y 2 := by
  have d : ∀ i, High 0 (y i - x i) := high_pi_iff.mp (mem_disc.mp hy)
  have a : 2.99 ≤ y 2 := by karith [(yard_range hx).1, (abs_le.mp (small (d 2))).1]
  refine ⟨patch (by karith [a]) ?_, a⟩
  have t := abs_le.mp (small (d 3))
  exact abs_lt.mpr ⟨by karith [(abs_le.mp hx.2).1, t.1], by karith [(abs_le.mp hx.2).2, t.2]⟩

theorem yard_kerr [Gear] (hx : x ∈ yard) :
    HolAt (KerrK.polarBL spinRef) x := by
  have hx' := yard_maps hx
  have h := holChart (hol_polar x)
    (kerr_hol (wide_lagoon.lower hx')) (fun _ => polar_high (yard_price hx) le_rfl)
  refine ⟨_, h.congr ?_⟩
  intro y hy
  have ⟨a, b⟩ := yard_near hx hy
  rw [chart, jac_polar]
  exact KerrK.polar_bl (spin_small.trans_lt (by karith)) a
    ((KerrK.rplus_le _).trans_lt (by karith [b]))

variable [Morn]

def buoy (y : K) : K := Morn.height (unit 0 y)

/-- The radial shift in polar coordinates. -/
def above (x : KV 4) : KV 4 :=
  vec4 (x 0) (x 1) (x 2 + buoy (x 3)) (x 3)

variable [Gear] [Morn.Ready]
open Morn.Ready

theorem heightUnit (z y : K) : Morn.height (unit z y) = buoy y := by
  rw [unit_turn]
  exact height_ok.spin _ (unit_mem ..) _

theorem rise_polar (hx : x ∈ polarDom) : rise (polar x) = buoy (x 3) := by
  rw [rise, polar_dir hx, heightUnit]

theorem buoy_price (y : K) : Price T.sVal (buoy y) :=
  height_ok.price _ (unit_mem ..)

theorem buoy_abs (y : K) : |buoy y| ≤ 0.00001 :=
  small ((buoy_price y).high (by eprice []))

theorem buoy_size (y : K) : buoy y ∈ Icc (0.06 * T.sZ) (0.4 * T.sZ) :=
  let b := height_ok.size _ (dot_unit 0 y)
  ⟨b.1, b.2.trans (mul_le_mul_of_nonneg_right
    (by karith [mon_pos (s 270)]) south.le)⟩

theorem buoy_even (y : K) : buoy (-y) = buoy y := by
  have t : unit K.pi (-y) = - unit 0 y := by
    simp only [unit, K.cos_neg, K.sin_neg, K.cos_zero, K.sin_zero, K.sin_pi, K.cos_pi,
      mul_neg, mul_zero, mul_one]
    funext i
    fin_cases i
    · rfl
    · exact neg_zero.symm
    · rfl
  rw [← heightUnit K.pi, t, height_ok.even _ (unit_mem ..)]
  rfl

theorem buoy_hol (y : K) : Hol buoy (disc (s 271) y) :=
  (height_ok.reg.hol _ (unit_mem ..)).comp
    ((holY y).mono (disc_anti height_ok.reg.width))
    (fun _ => highY height_ok.reg.width)

theorem buoy_bound (y : K) (j : ℕ) (hj : j ≤ 2) (v : Fin j → K) (hv : Price 0 v) :
    Price (s 360) (iterZ j buoy y v) :=
  ((buoy_hol y).price_iterZ_disc' (fun _ _ => buoy_price _) mem_disc_self j hv).mono
    (by eprice [hj])

theorem above_hol (x : KV 4) : Hol above (disc (s 271) x) := by
  have b := (buoy_hol (x 3)).comp (Hol.id.apply 3) (U := disc (s 271) x)
    (fun _ hy => high_pi_iff.mp hy 3)
  refine hol_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact Hol.id.apply 0
  · exact Hol.id.apply 1
  · exact (Hol.id.apply 2).add b
  · exact Hol.id.apply 3

theorem polar_above (hx : x ∈ polarDom) (hr : x 2 ∈ Icc 2.8 3.6) :
    polar (above x) = swell (polar x) := by
  have d : dr (polar x) = ktx 0 (unit (x 1) (x 3)) := by
    change ktx 0 (sdir _) = _
    rw [polar_dir hx]
  have h : Morn.height (sdir (polar x)) = buoy _ := rise_polar hx
  rw [swell, facts.core (by rwa [srad_polar hx]), h, d]
  simp only [polar, above, vec4_0, vec4_1, vec4_2, vec4_3]
  have t := ktx_smul (buoy (x 3)) 0 (unit (x 1) (x 3))
  rw [mul_zero] at t
  rw [← t, ← ktx_add, add_zero, add_smul]

theorem above_close (x : KV 4) : above x ∈ disc 0 x := by
  refine high_pi_iff.mpr (fun i => ?_)
  have l : High 0 (buoy (x 3)) := (buoy_price _).high (by eprice [])
  have h (j) : High 0 (x j - x j) := by rw [sub_self]; exact .zero
  fin_cases i
  · exact h 0
  · exact h 1
  · change High 0 (x 2 + buoy (x 3) - x 2)
    rwa [add_sub_cancel_left]
  · exact h 3

structure Landfall (x : KV 4) : Prop where
  yard : above x ∈ G.Aurora.yard
  high : 3 + 5*κ ≤ x 2

namespace Landfall
variable (h : Landfall x)
include h

private theorem bounds (hy : y ∈ disc 0 x) :
    y ∈ polarDom ∧ y 2 ∈ Icc 2.8 3.6 := by
  have t : y ∈ disc 0 (above x) :=
    (mem_disc.mp hy).sub_trans (mem_disc.mp (above_close x)).sub_symm
  have ⟨p, l⟩ := yard_near h.yard t
  have d : High 0 (y 2 - above x 2) := high_pi_iff.mp t 2
  exact ⟨p, by karith [l],
    by karith [(abs_le.mp (small d)).2, (yard_range h.yard).2]⟩

theorem dom : x ∈ polarDom := (h.bounds mem_disc_self).1

theorem land : polar x ∈ cape := by
  rw [cape_mem, srad_polar h.dom]
  have b := (h.bounds mem_disc_self).2
  exact ⟨.of_le (by karith [pos, h.high]), .of_le (by karith [b.2])⟩

theorem clears : 5*κ ≤ level (swell (polar x)) := by
  rw [swell_level (by rw [srad_polar h.dom]; exact (h.bounds mem_disc_self).2),
    srad_polar h.dom]
  karith [h.high]

theorem pull {g : Pot} :
    chart above (chart polar g) x = chart polar (chart swell g) x := by
  rw [← chart_comp (polar_holAt _) ⟨_, above_hol x⟩,
    ← chart_comp ⟨_, facts.toRaw.hol _⟩ (polar_holAt _)]
  exact chart_congr (mem_nhdsZ.mpr ⟨0, fun _ hy =>
    polar_above (h.bounds hy).1 (h.bounds hy).2⟩) rfl

end Landfall

/-! ### Blending in the overlap -/

def veil (x : KV 4) : K :=
  K.smoothTransition (level x * κ⁻¹ - 1)

def blend {A : Type} [Add A] [SMul K A] (f g : KV 4 → A) (x : KV 4) : A :=
  (1 - veil x) • f x + veil x • g x

omit [Gear] [Morn.Ready] in
theorem veil_price (x : KV 4) : Price 0 (veil x) :=
  .smoothTransition _

omit [Gear] [Morn.Ready] in
theorem complement_price (x : KV 4) : Price 0 (1-veil x) :=
  Price.one.sub (veil_price x)

omit [Gear] [Morn.Ready] in
theorem veil_zero (h : level x ≤ κ) : veil x = 0 :=
  K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (by rwa [← div_eq_mul_inv, div_le_one pos]))

omit [Gear] [Morn.Ready] in
theorem veil_one (h : 2*κ ≤ level x) : veil x = 1 := by
  have g : 2 ≤ level x * κ⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ pos]
  exact K.smoothTransition.one_of_one_le (by karith [g])

theorem veil_reg : RegularZ width veil (wide 4.4) where
  lifts :=
    ((((level_lifts.mono (fun _ hx => positive (wide_low (wide_lagoon.shell hx))))).mul
      (.const _)).sub (.const _)).smoothTransition
  hol x hx := (hol_smoothTransition (level x * κ⁻¹ - 1)).comp
    (((level_hol (wide_low hx)).mul (.const _)).sub (.const _))
    (fun _ hy => by
      rw [mem_disc, sub_sub_sub_cancel_right, ← sub_mul]
      simpa only [add_neg_cancel] using (level_high (wide_low hx) hy).mul_price
        (ExactPrice.mon width).inv.price)

omit [Morn.Ready] in
private theorem active (hx : x ∈ wide 4.4) (hl : 0 < level x) :
    x ∈ outer 4.4 :=
  outer_mem.mpr ⟨hx.1, positive (wide_low hx), .of_le hl.le⟩

omit [Morn.Ready] in
theorem veil_active (hx : x ∈ wide 4.4) (h : veil x ≠ 0) : x ∈ outer 4.4 :=
  active hx (pos.trans (lt_of_not_ge fun he => h (veil_zero he)))

section
variable {A : Type} [AddCommGroup A] [Module K A] {f g : KV 4 → A}

omit [Gear] [Morn.Ready] in
theorem blend_zero (h : veil x = 0) : blend f g x = f x := by
  rw [blend, h, zero_smul, add_zero, sub_zero, one_smul]

omit [Gear] [Morn.Ready] in
theorem blend_one (h : 2*κ ≤ level x) : blend f g x = g x := by
  rw [blend, veil_one h, sub_self, zero_smul, zero_add, one_smul]

variable [Prices A] [Arcs A] [Cart A] {R : Type}
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem blend_reg (hf : RegularZ width f (wide 4.4)) (hg : RegularZ width g (outer 4.4)) :
    RegularZ width (blend f g) (wide 4.4) := by
  refine ⟨LiftsOn.mono ?_ wide_lagoon.shell, ?_⟩
  · have l : LiftsOn level (wide 4.4) :=
      level_lifts.mono (fun _ hx => positive (wide_low hx))
    refine LiftsOn.glue₂ (.lt l (.const κ)) (.lt (.const 0) l)
      (fun _ _ => or_iff_not_imp_left.mpr fun h => pos.trans_le (le_of_not_gt h)) ?_ ?_
    · exact (hf.liftsOn.mono (fun _ h => h.1)).congr
        (fun _ h => (blend_zero (veil_zero h.2.le)).symm)
    · have b := veil_reg.liftsOn
      have a := ((LiftsOn.const 1).sub b).smul hf.liftsOn
      have d := (b.mono (fun _ => outer_wide)).smul hg.liftsOn
      exact (a.mono (fun _ h => h.1)).add (d.mono (fun _ h => active h.1 h.2))
  · intro x hx
    by_cases ho : x ∈ outer 4.4
    · have b := veil_reg.hol _ hx
      exact (((Hol.const 1).sub b).smul (hf.hol _ hx)).add (b.smul (hg.hol _ ho))
    refine (hf.hol _ hx).congr fun y hy => (blend_zero ?_).symm
    by_contra h
    exact ho (outer_cove.thick (veil_active (wide_cove.thick hx hy) h)
      (mem_disc.mp hy).sub_symm)
end

omit [Morn.Ready] in
theorem veil_time (x : KV 4) (t : K) : veil (shiftT t x) = veil x := by
  simp only [veil, level, srad_shiftT, rise_time]

theorem veil_axial (hx : x ∈ wide 4.4) (z : K) : veil (rot z x) = veil x := by
  simp only [veil, level, srad_rot, rise_axial z (positive (wide_low hx))]

theorem veil_flip (hx : x ∈ wide 4.4) : veil (parity x) = veil x := by
  simp only [veil, level, srad_parity, rise_flip (positive (wide_low hx))]

theorem veil_back (hx : x ∈ wide 4.4) : veil (back x) = veil x := by
  obtain ⟨_, _, e⟩ := back_orbit x
  rw [e, veil_axial (wide_cove.time _ hx), veil_time]

theorem veil_reverse (hx : x ∈ wide 4.4) : veil (rev x) = veil x := by
  rw [rev_as, veil_axial (wide_cove.flip (wide_cove.behind hx)),
    veil_flip (wide_cove.behind hx), veil_back hx]

omit [Gear] [Morn.Ready] in
theorem blend_chart {α : Move} (e : veil (α x) = veil x) (f g : Pot) :
    chart α (blend f g) x = blend (chart α f) (chart α g) x := by
  simp only [chart, blend, e, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

variable [Iris]

/-- Circularized stations. -/
def dawn : Pot := shifted Iris.shift Morn.early
def light : Pot := shifted Iris.wisp Morn.lit

def slope : Pot := blend dawn light

/-- Sky on polar band for Aurora. -/
def sky : Pot := chart polar slope

omit [Iris] [Gear] in
theorem early_belt : Belt (wide 4.4) Morn.early :=
  early_ok.restrict (wide_mono (by karith))

omit [Iris] [Gear] in
theorem lit_belt : Belt (outer 4.4) Morn.lit :=
  lit_ok.restrict (outer_mono (by karith))

variable [Iris.Glow]

theorem dawn_belt : Belt (wide 4.4) dawn :=
  Iris.Glow.early.belt wide_lagoon early_belt

theorem light_belt : Belt (outer 4.4) light :=
  Iris.Glow.lit.belt outer_lagoon lit_belt

theorem slope_reg : RegularZ width slope (wide 4.4) :=
  blend_reg (dawn_belt.reg wide_lagoon) (light_belt.reg outer_lagoon)

theorem slope_symm (hx : x ∈ wide 4.4) : (slope x).IsSymm := by
  have h := dawn_belt.symm _ hx
  by_cases e : veil x = 0
  · rw [slope, blend_zero e]
    exact h
  exact (h.smul _).add ((light_belt.symm _ (veil_active hx e)).smul _)

omit [Iris.Glow] [Morn.Ready] in
private theorem transports (hx : x ∈ wide 4.4) {f : Move} (e : veil (f x) = veil x)
    (a : chart f dawn x = dawn x) (b : x ∈ outer 4.4 → chart f light x = light x) :
    chart f slope x = slope x := by
  rw [slope, blend_chart e, blend, a, blend]
  by_cases h : veil x = 0
  · rw [h, zero_smul, zero_smul]
  rw [b (veil_active hx h)]

theorem slope_toric (x : KV 4) (hx : x ∈ wide 4.4) : ToricAt slope x :=
  let a := toric_iff.mp (dawn_belt.toric _ hx)
  toric_iff.mpr
    ⟨fun t => transports hx (veil_time _ t) (a.1 t)
      (fun ho => (toric_iff.mp (light_belt.toric _ ho)).1 t),
     fun z => transports hx (veil_axial hx z) (a.2 z)
      (fun ho => (toric_iff.mp (light_belt.toric _ ho)).2 z)⟩

theorem slope_rev (hx : x ∈ wide 4.4) : ReversibleAt slope x :=
  reversible_iff.mpr (transports hx (veil_reverse hx)
    (reversible_iff.mp (dawn_belt.rev _ hx))
    (fun ho => reversible_iff.mp (light_belt.rev _ ho)))

theorem slope_turn (hx : x ∈ wide 4.4) : TurnAt slope x :=
  turn_iff.mpr (transports hx (veil_back hx)
    (turn_iff.mp (Iris.Glow.early.circular _ hx))
    (fun ho => turn_iff.mp (Iris.Glow.lit.circular _ ho)))

private theorem light_twin (hx : x ∈ outer 4.4) :
    Price (4*T.hVal) ((2:K) • light x - twin Morn.early x) := by
  have op (y) (hy : y ∈ outer 4.4) :=
    opening y (outer_mono (by karith) hy)
  have t := twin_cost (op x hx) (op _ (outer_cove.behind hx))
  exact (Iris.Glow.lit.twin_cost_shift hx).sub_trans
    (t.mono ((show 4*T.hVal ≤ s 410 by eprice []).trans toll_large))

/-- Blending preserves agreement with the projected early station
well enough to pass the log estimates. -/
theorem slope_twin (hx : x ∈ wide 4.4) :
    Price (4*T.hVal) ((2:K) • slope x - twin Morn.early x) := by
  have h := Iris.Glow.early.twin_cost_shift hx
  by_cases v : veil x = 0
  · rw [slope, blend_zero v]
    exact h
  have e :
      (2:K) • slope x - twin Morn.early x =
        (1 - veil x) • ((2:K) • dawn x - twin Morn.early x) +
        veil x • ((2:K) • light x - twin Morn.early x) := by
    rw [slope, blend]
    kmodule K
  rw [e]
  simpa only [zero_add, dawn] using
    ((complement_price _).smul h).add ((veil_price _).smul (light_twin (veil_active hx v)))

theorem sky_reg : RegularZ width sky yard :=
  polarChart Crest.width_pos.le slope_reg yard_maps (fun _ => yard_price)

theorem sky_log [Morn.Halo] : G.Aurora.Log sky :=
  Crest.log_of_project Morn.Halo.log
    (fun _ => yard_kerr)
    (polarChart Crest.width_pos.le (early_belt.reg wide_lagoon)
      yard_maps (fun _ => yard_price)).hol
    sky_reg.hol
    (fun x hx y hy => by
      have u := yard_price hx
      have m := wide_cove.thick (yard_maps hx) (polar_high u Crest.width_pos.le hy)
      have v : Price 0 (y 2) := price_of_diff
        (((mem_disc.mp hy).price.apply 2).mono Crest.width_pos.le) u
      exact project_cost wide_lagoon m early_belt.toric (polar_jac v) (slope_twin m))

@[instance_reducible] def aurora [Iris.Mass] : G.Aurora where
  mass := Iris.Mass.value
  height := Morn.height
  sky := sky

variable [Iris.Mass]
attribute [local instance] aurora

theorem sound [Morn.Halo] : G.Aurora.Sound where
  height_ok := {
    width := Crest.width_pos.le
    lifts := height_ok.reg.lifts
    hol := fun n hn => (height_ok.reg.hol n hn).mono (disc_anti heightWidth_le)
    high := height_ok.reg.high
    high_dif := height_ok.reg.high_dif
  }
  boost_mem := buoy_size
  boost_even := buoy_even
  boost_bound := buoy_bound
  reg := sky_reg
  symm _ hx := chart_symm (slope_symm (yard_maps hx))
  stationary _ hx := polar_indep wide_lagoon (yard_maps hx) slope_toric
  reflect_tf _ hx := polar_tf (slope_turn (yard_maps hx))
  reflect_y _ hx := polar_y (slope_turn (yard_maps hx))
    (slope_rev (wide_cove.behind (yard_maps hx)))
  log := sky_log

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Harbor.Shoal.aurora
  SmoothBranching.ADS.Ext.Harbor.Shoal.sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shoal
