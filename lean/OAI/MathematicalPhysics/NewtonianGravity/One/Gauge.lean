module

public import OAI.MathematicalPhysics.NewtonianGravity.One.LayoutBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Turn
public import OAI.MathematicalPhysics.NewtonianGravity.SitesBasic
public import OAI.MathematicalPhysics.NewtonianGravity.One.Order
import OAI.MathematicalPhysics.NewtonianGravity.Invariants

/-!
# Shape and group coordinates

Paper I, §B.5 (undivided variant). This file gives:

* facts about group variables and actions;
* constructing a sticking array from shape, group and angular momentum
  (`Gauge.encode`, `makeY`), reading back (`Gauge.decode`), and the identity
  for decoding an encoding, `Gauge.decode_encode`;
* equivariance, also under rotations outside the group patch.

That the reverse round-trip is locally the identity will follow as well
once we have estimates on derivatives. See the analytic API.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Set
open scoped RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

variable {d p : ℕ}

local notation "Rot" => V d →L[ℝ] V d
local notation "Rows" => Y (Fin p) d

/-! ## Group algebra -/

namespace Gr

variable {g : Gr d}

lemma Positive.sigma (h : g.Positive) : 0 < g.sigma := h.1

lemma Positive.zeta (h : g.Positive) : 0 < g.zeta := h.2

lemma Positive.lengthFactor (h : g.Positive) : 0 < g.lengthFactor :=
  div_pos h.2 (pow_pos h.1 _)

lemma Positive.timeFactor (h : g.Positive) : 0 < g.timeFactor :=
  div_pos h.2 (pow_pos h.1 _)

lemma Positive.angularFactor (h : g.Positive) : 0 < g.angularFactor :=
  div_pos h.2 h.1

lemma positive_of_mem_box (h : g ∈ box d) : g.Positive :=
  ⟨(one_half_pos.trans_le h.2.1.1), one_half_pos.trans_le h.2.2.1⟩

lemma isCompact_box (d) : IsCompact (box d) :=
  (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)

lemma box_mem_nhds (d) : box d ∈ 𝓝 (gb d) := by
  have h : Icc (1 / 2 : ℝ) 2 ∈ 𝓝 1 := Icc_mem_nhds one_half_lt_one one_lt_two
  exact prod_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one) (prod_mem_nhds h h)

lemma gb_mem_box (d) : gb d ∈ box d := mem_of_mem_nhds (box_mem_nhds d)

lemma isRot_Q (g : Gr d) (hd : d = 2 ∨ d = 3) : IsRot g.Q :=
  isRot_cayleyRot hd g.rot

@[simp] lemma gb_Q : (gb d).Q = 1 := cayleyRot_zero

@[simp] lemma gb_sigma : (gb d).sigma = 1 := rfl

@[simp] lemma gb_zeta : (gb d).zeta = 1 := rfl

@[simp] lemma gb_lengthFactor : (gb d).lengthFactor = 1 := by
  rw [lengthFactor, gb_zeta, gb_sigma, one_pow, div_one]

@[simp] lemma gb_timeFactor : (gb d).timeFactor = 1 := by
  rw [timeFactor, gb_zeta, gb_sigma, one_pow, div_one]

@[simp] lemma gb_angularFactor : (gb d).angularFactor = 1 := by
  rw [angularFactor, gb_zeta, gb_sigma, div_one]

lemma act_apply {κ : Type} [Fintype κ] (g : Gr d) (y : Y κ d) :
    g.act y = Y.act g.Q (Y.scale g.lengthFactor g.sigma y) := rfl

@[simp] lemma gb_act {κ : Type} [Fintype κ] (y : Y κ d) : (gb d).act y = y := by
  rw [act_apply, gb_Q, gb_lengthFactor, gb_sigma, Y.act_one, Y.scale_same, one_smul]

lemma left_Q (hd : d = 2 ∨ d = 3) {R : Rot} (hR : IsRot R)
    (h : cayleyDen (R * g.Q) ≠ 0) (s z : ℝ) :
    (left R s z g).Q = R * g.Q :=
  (hR.mul (g.isRot_Q hd)).cayleyRot_cayleyInv hd h

lemma left_sigma (R : Rot) (s z : ℝ) (g : Gr d) :
    (left R s z g).sigma = s * g.sigma := rfl

lemma left_zeta (R : Rot) (s z : ℝ) (g : Gr d) :
    (left R s z g).zeta = z * g.zeta := rfl

lemma left_lengthFactor (R : Rot) (s z : ℝ) (g : Gr d) :
    (left R s z g).lengthFactor = (z / s ^ (2 : ℕ)) * g.lengthFactor := by
  rw [lengthFactor, left_sigma, left_zeta, mul_pow, lengthFactor, div_mul_div_comm]

lemma left_angularFactor (R : Rot) (s z : ℝ) (g : Gr d) :
    (left R s z g).angularFactor = (z / s) * g.angularFactor :=
  (div_mul_div_comm z s _ _).symm

end Gr

private lemma act_mul (R S : Rot) (y : Rows) :
    Y.act (R * S) y = Y.act R (Y.act S y) :=
  (Y.act_act R S y).symm

/-- Behavior of encoding when we transform an array. -/
lemma makeY_left (hd : d = 2 ∨ d = 3) {R : Rot} (hR : IsRot R)
    {g : Gr d} (h : cayleyDen (R * g.Q) ≠ 0) {s z : ℝ} (hs : s ≠ 0) (hz : z ≠ 0)
    (y₀ : Rows) (ξ : Shape p d) (a : Biv d) :
    makeY y₀ ξ (Gr.left R s z g) ((z / s) • wedgeMap R a) =
      Y.act R (Y.scale (z / s ^ (2 : ℕ)) s (makeY y₀ ξ g a)) := by
  have hloc (F : Rot) :
      ((z / s) * g.angularFactor)⁻¹ • wedgeMap (vadj (R * F))
          ((z / s) • wedgeMap R a) =
        g.angularFactor⁻¹ • wedgeMap (vadj F) a := by
    rw [map_smul, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (div_ne_zero hz hs), mul_one,
      ← mul_apply_eq_comp, ← wedgeMap_mul,
      vadj_mul_V, mul_assoc, hR.isOrth.vadj_mul, mul_one]
  simp only [makeY, Gauge.unmap]
  rw [Gr.left_lengthFactor, Gr.left_sigma, Gr.left_Q hd hR h, Gr.left_angularFactor,
    mul_assoc R, hloc, act_mul, ← Y.act_scale, Y.scale_scale]

namespace Gauge

/-- Angular momentum, group variables, shape. -/
abbrev GaugeCoord (p d : ℕ) := Biv d × Gr d × Shape p d

@[expose] def encode (y₀ : Rows) (x : GaugeCoord p d) : Rows :=
  makeY y₀ x.2.2 x.2.1 x.1

@[expose] def decode (y₀ y : Rows) : GaugeCoord p d :=
  (Y.angular y, readGr y₀ y, readXi y₀ y)

/-- Read the rotation and scales even outside the rotation chart. -/
@[expose] def look (y₀ y : Rows) : (V d →L[ℝ] V d) × ℝ × ℝ × Shape p d :=
  (readRot y₀ y, (readGr y₀ y).sigma, (readGr y₀ y).zeta, readXi y₀ y)

/-! ## Pivot calculations -/

lemma gap_act (R : Rot) (y : Rows) (j) : gapL j (Y.act R y) = R (gapL j y) := by
  simp only [gapL]
  split
  · exact Y.gap_act ..
  · exact (map_zero _).symm

lemma gap_scale (l s : ℝ) (y : Rows) (j) :
    gapL j (Y.scale l s y) = l • gapL j y := by
  simp only [gapL]
  split
  · exact Y.gap_scale ..
  · exact (smul_zero _).symm

lemma b_scale (l s : ℝ) (y : Rows) (i j) :
    b (Y.scale l s y) i j = l * b y i j := by
  rw [b, gap_scale, real_inner_smul_right, b]

lemma momL_act (R : Rot) (y : Rows) (j) : momL j (Y.act R y) = R (momL j y) := by
  simp only [momL]
  split
  · exact Y.mom_act ..
  · exact (map_zero _).symm

lemma momL_scale (l s : ℝ) (y : Rows) (j) :
    momL j (Y.scale l s y) = s • momL j y := by
  simp only [momL]
  split
  · exact Y.mom_scale ..
  · exact (smul_zero _).symm

lemma p00_scale (l s : ℝ) (y : Rows) :
    p00 (Y.scale l s y) = s * p00 y := by
  rw [p00, momL_scale, real_inner_smul_right, p00]

lemma canon_b00 (hd : d = 2 ∨ d = 3) (y : Rows) :
    b (canon y) 0 0 = ‖gapL 0 y‖ := by
  rw [canon, b, gap_act, vadj_inner_right, frame, gramRot_axis_zero hd]
  exact inner_unitDir_self _

lemma canon_b11 (hd : d = 3) (y : Rows) (hy : GramOK (gapL 0 y) (gapL 1 y)) :
    b (canon y) 1 1 = ‖orthoRem (gapL 0 y) (gapL 1 y)‖ := by
  subst d
  rw [canon, b, gap_act, frame, hy.vadj_y,
      inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_axis_axis, inner_axis_axis]
  simp

@[expose] def pivot (y : Rows) : ℝ := ⟪gapL 0 y, momL 0 y⟫

lemma pivotal (hd : d = 2 ∨ d = 3) (y : Rows) :
    b (canon y) 0 0 * p00 (canon y) = pivot y := by
  rw [canon, p00, momL_act, vadj_inner_right, ← canon, canon_b00 hd,
    frame, gramRot_axis_zero hd, ← real_inner_smul_left, norm_smul_unitDir, pivot]

@[expose] def area (y : Rows) : ℝ := ‖wedge (gapL 0 y) (gapL 1 y)‖

lemma area_scale (l s : ℝ) (y : Rows) :
    area (Y.scale l s y) = l ^ (2 : ℕ) * area y := by
  rw [area, gap_scale, gap_scale, map_smul, map_smul,
    smul_apply, smul_smul, ← sq, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _), area]

lemma area_act {R : Rot} (hR : IsOrth R) (y : Rows) :
    area (Y.act R y) = area y := by
  rw [area, gap_act, gap_act, ← wedgeMap_wedge, hR.norm_wedgeMap, area]

lemma pivot_scale (l s : ℝ) (y : Rows) :
    pivot (Y.scale l s y) = l * s * pivot y := by
  rw [pivot, gap_scale, momL_scale, real_inner_smul_left, real_inner_smul_right, pivot,
    mul_assoc]

lemma pivot_act {R : Rot} (hR : IsOrth R) (y : Rows) :
    pivot (Y.act R y) = pivot y := by
  rw [pivot, gap_act, momL_act, hR.inner_map_map, pivot]

/-! ## Equivariance of readings -/

section
variable {R : V d →L[ℝ] V d} {l s : ℝ}

lemma frame_act (hd : d = 2 ∨ d = 3) (hR : IsRot R) (y : Rows) :
    frame (Y.act R y) = R * frame y := by
  rw [frame, gap_act, gap_act, hR.gramRot_map hd, frame]

lemma frame_scale (hl : 0 < l) (s) (y : Rows) :
    frame (Y.scale l s y) = frame y := by
  rw [frame, gap_scale, gap_scale, gramRot_smul_left hl,
      gramRot_smul_right hl, frame]

lemma canon_act (hd : d = 2 ∨ d = 3) (hR : IsRot R) (y : Rows) :
    canon (Y.act R y) = canon y := by
  rw [canon, frame_act hd hR, vadj_mul_V, ← act_mul,
    mul_assoc, hR.isOrth.vadj_mul, mul_one, ← canon]

lemma canon_scale (hl : 0 < l) (s) (y : Rows) :
    canon (Y.scale l s y) = Y.scale l s (canon y) := by
  rw [canon, frame_scale hl, Y.act_scale, ← canon]

variable (hd : d = 2 ∨ d = 3) (hR : IsRot R) (hl : 0 < l)
include hd hR hl

lemma length_transform (s) (y₀ y : Rows) :
    length y₀ (Y.act R (Y.scale l s y)) = l * length y₀ y := by
  rw [length, canon_act hd hR, canon_scale hl, b_scale, length, mul_div_assoc]

lemma speed_transform (s) (y₀ y : Rows) :
    speed y₀ (Y.act R (Y.scale l s y)) = s * speed y₀ y := by
  rw [speed, canon_act hd hR, canon_scale hl, p00_scale, speed, mul_div_assoc]

lemma readRot_transform (s) (y₀ y : Rows) :
    readRot y₀ (Y.act R (Y.scale l s y)) = R * readRot y₀ y := by
  rw [readRot, frame_act hd hR, frame_scale hl, readRot, mul_assoc]

lemma readXi_transform (hs : s ≠ 0) (y₀ y : Rows) :
    readXi y₀ (Y.act R (Y.scale l s y)) = readXi y₀ y := by
  have e {a : ℝ} (ha : a ≠ 0) (x : ℝ) : (a * x)⁻¹ * a = x⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  rw [readXi, normalized, length_transform hd hR hl, speed_transform hd hR hl,
    canon_act hd hR, canon_scale hl, Y.scale_scale, e hl.ne', e hs, readXi, normalized]

end

/-! ## Momentum correction -/

private def contribution (y : Rows) (a : Biv d) (i j : ℕ) : ℝ :=
  if j = 1 then cq y a * b y i 0
  else if j = 2 then cs y a * b y i 0 + ct y a * b y i 1
  else 0

lemma b_fin (y : Rows) (i : Fin d) (j) :
    b y i.val j = ⟪(y i).1, axis p j⟫ := by
  rw [b, inner_axis_left_fin]
  by_cases h : j < p
  · rw [gapL, dite_eq_left h, inner_axis_right h]
    exact Y.gap_some_apply ..
  · rw [gapL, dite_eq_right h, axis_of_ge (le_of_not_gt h), inner_zero_right]; rfl

private lemma inner_correction (y : Rows) (a : Biv d) (i j : Fin d) :
    ⟪(y i).1, (correction y a j).2⟫ = contribution y a i j := by
  simp only [correction, contribution, b_fin]
  split
  · exact real_inner_smul_right ..
  · split
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    · exact inner_zero_right _

lemma moment_bivPair (a : Biv d) (k : Fin (bivDim d)) :
    moment a (bivPair k).1 (bivPair k).2 = a k := by
  rw [moment, axis_fin, axis_fin, wedge_single, ← axis_fin]
  exact inner_axis_left_fin ..

@[expose] def Tri (y : Rows) : Prop := GramTri (gapL 0 y) (gapL 1 y)

lemma Tri.b00 {y : Rows} (h : Tri y) (hd : d = 2 ∨ d = 3) : 0 < b y 0 0 := by
  obtain ⟨t, ht, e⟩ := h.1
  rw [b, e, real_inner_smul_right, inner_axis_axis]
  simpa [show 0 < d by omega] using ht

lemma Tri.b11 {y : Rows} (h : Tri y) (hd : d = 3) : 0 < b y 1 1 := by
  subst d
  obtain ⟨s, t, ht, e⟩ := h.2 rfl
  rw [b, e, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_axis_axis, inner_axis_axis]
  simpa using ht

lemma Tri.below {y : Rows} (h : Tri y) {i} (hi : i ≠ 0) : b y i 0 = 0 := by
  obtain ⟨t, -, e⟩ := h.1
  rw [b, e, real_inner_smul_right, inner_axis_axis]
  simp [hi]

private lemma contribution_eq {y : Rows} (hd : d = 2 ∨ d = 3) (h : Tri y)
    (a : Biv d) (k : Fin (bivDim d)) :
    let i := (bivPair k).1
    let j := (bivPair k).2
    contribution y a i j - contribution y a j i = moment a i j := by
  have h0 := h.b00 hd
  have h01 : contribution y a 0 1 - contribution y a 1 0 = moment a 0 1 := by
    change cq y a * _ - 0 = _
    rw [sub_zero, cq, div_mul_cancel₀ _ h0.ne']
  rcases hd with rfl | rfl
  · exact h01
  fin_cases k
  · change cs y a * b y 1 0 + ct y a * b y 1 1 - cq y a * b y 2 0 = moment a 1 2
    rw [h.below one_ne_zero, h.below two_ne_zero, mul_zero, mul_zero,
        sub_zero, zero_add, ct, ite_eq_left rfl, div_mul_cancel₀ _ (h.b11 rfl).ne']
  · change 0 - (cs y a * b y 0 0 + ct y a * b y 0 1) = moment a 2 0
    rw [cs, div_mul_cancel₀ _ h0.ne', mul_comm (ct y a), sub_add_cancel, zero_sub,
      moment, moment, wedge_swap (axis 3 2), inner_neg_left]
  · exact h01

lemma fst_correction (y : Rows) (a : Biv d) (i) :
    (correction y a i).1 = 0 := by rw [correction]

lemma angular_correction {y : Rows} (hd : d = 2 ∨ d = 3) (h : Tri y) (a : Biv d) :
    Y.angular (y + correction y a) = Y.angular y + a := by
  ext k
  simp only [PiLp.add_apply, Y.angular_apply, SiteRow.omega_apply, Pi.add_apply,
    Prod.fst_add, Prod.snd_add, fst_correction, add_zero,
    inner_add_right, inner_correction]
  rw [add_sub_add_comm, contribution_eq hd h, moment_bivPair]

lemma correction_zero (y : Rows) : correction y 0 = 0 := by
  have hc : ct y 0 = 0 := by simp [ct, moment]
  have hq : cq y 0 = 0 := by simp [cq, moment]
  have hs : cs y 0 = 0 := by simp [cs, moment, hc]
  funext i
  simp [correction, hc, hq, hs]

/-! ## Free slots -/

lemma project_fst (y : Rows) (i : Fin d) (j : Fin p) (h) :
    project y (false, ⟨(i, j), h⟩) = (y i).1 j := rfl

lemma project_snd (y : Rows) (i : Fin d) (j : Fin p) (h) :
    project y (true, ⟨(i, j), h⟩) = (y i).2 j := rfl

lemma expand_fst (x : Shape p d) (i : Fin d) (j : Fin p) :
    (expand x i).1 j =
      if h : i.val ≤ j.val ∧ j.val ≠ 0 then x (false, ⟨(i, j), h⟩) else 0 := rfl

lemma expand_snd (x : Shape p d) (i : Fin d) (j : Fin p) :
    (expand x i).2 j =
      if h : i.val ≤ j.val ∧ j.val ≠ 0 then x (true, ⟨(i, j), h⟩) else 0 := rfl

lemma project_expand (x : Shape p d) : project (expand x) = x := by
  ext ⟨(_ | _), ⟨⟨i, j⟩, h⟩⟩
  · rw [project_fst, expand_fst, dite_eq_left h]
  · rw [project_snd, expand_snd, dite_eq_left h]

lemma project_add (x y : Rows) : project (x + y) = project x + project y := by
  ext ⟨(_ | _), _⟩ <;> rfl

lemma expand_zero : expand (p := p) (d := d) 0 = 0 := by
  ext i j
  · simp [expand_fst]
  · simp [expand_snd]

lemma project_correction (y : Rows) (a : Biv d) : project (correction y a) = 0 := by
  ext ⟨(_ | _), ⟨⟨i, j⟩, h⟩⟩
  · rw [project_fst, fst_correction]; rfl
  · rw [project_snd, PiLp.zero_apply]
    change i.val ≤ j.val ∧ j.val ≠ 0 at h
    simp only [correction]
    split
    · simp [axis_apply, h.2.symm]
    · split
      · simp [axis_apply, h.2.symm, show 1 ≠ j.val by omega]
      · rfl

lemma gap_correction (y : Rows) (a : Biv d) (j) :
    gapL j (correction y a) = 0 := by
  rw [gapL]
  split
  · ext i
    rw [Y.gap_some_apply, fst_correction]
    rfl
  · rfl

lemma gap0_expand (x : Shape p d) : gapL 0 (expand x) = 0 := by
  rw [gapL]
  split
  · ext i
    rw [Y.gap_some_apply, expand_fst]
    simp
  · rfl

lemma p00_add (x y : Rows) : p00 (x + y) = p00 x + p00 y := by
  rw [p00, map_add, inner_add_right, p00, p00]

lemma p00_fin (hp : 0 < p) (hd : 0 < d) (y : Rows) :
    p00 y = (y ⟨0, hd⟩).2 ⟨0, hp⟩ := by
  rw [p00, inner_axis_left hd, momL, dite_eq_left hp]
  exact Y.mom_some_apply ..

lemma p00_expand (hp : 0 < p) (hd : 0 < d) (x : Shape p d) :
    p00 (expand x) = 0 := by
  rw [p00_fin hp hd, expand_snd]
  simp

lemma p00_correction (hp : 0 < p) (hd : 0 < d) (y : Rows) (a : Biv d) :
    p00 (correction y a) = 0 := by
  rw [p00_fin hp hd, correction]
  rfl

private lemma tri_add_expand {v : Rows} (hp : 1 < p) (hv : Tri v)
    (x : Shape p d)
    (hx : d = 3 → 0 < b (v + expand x) 1 1) :
    Tri (v + expand x) := by
  constructor
  · rw [map_add, gap0_expand, add_zero]
    exact hv.1
  rintro rfl
  refine ⟨b (v + expand x) 0 1, _, hx rfl, ?_⟩
  have hb : gapL 1 (v + expand x) 2 = 0 := by
    obtain ⟨s, t, _, hy⟩ := hv.2 rfl
    rw [map_add, hy, PiLp.add_apply, gapL, dite_eq_left hp, Y.gap_some_apply, expand_fst]
    simp
  rw [b, b, inner_axis_left (by decide), inner_axis_left (by decide)]
  have hs := sum_axis_three (gapL 1 (v + expand x))
  rw [hb, zero_smul, add_zero] at hs
  exact hs.symm

lemma tri_canon (hd : d = 2 ∨ d = 3) {y : Rows} (hy : GramOK (gapL 0 y) (gapL 1 y)) :
    Tri (canon y) := by
  rw [Tri, canon, gap_act, gap_act]
  exact hy.tri hd

/-! ## Encoding reads back exactly -/

/-- Conditions to encode. -/
structure Ready (y : Rows) (x : Shape p d) : Prop where
  hp : 2 ≤ p
  hd : d = 2 ∨ d = 3
  gram : GramOK (gapL 0 y) (gapL 1 y)
  pivot : pivot y ≠ 0
  diagonal : d = 3 → 0 < b (raw y x) 1 1

namespace Ready

variable {y : Y (Fin p) d} {x : Shape p d} (h : Ready y x)
include h

lemma frame_rot : IsRot (frame y) := isRot_gramRot h.hd h.gram

lemma tri : Tri (raw y x) :=
  tri_add_expand h.hp (tri_canon h.hd h.gram) x h.diagonal

lemma angular_fill (a : Biv d) : Y.angular (fill y x a) = a := by
  simp only [fill]
  rw [angular_correction h.hd h.tri, add_sub_cancel]

lemma tri_fill (a : Biv d) : Tri (fill y x a) := by
  simp only [Tri, fill, map_add, gap_correction, add_zero]
  exact h.tri

lemma frame_fill (a : Biv d) : frame (fill y x a) = 1 :=
  GramTri.gramRot_eq_one (h.tri_fill a) h.hd

lemma canon_fill (a : Biv d) : canon (fill y x a) = fill y x a := by
  rw [canon, h.frame_fill, vadj_one, Y.act_one]

lemma length_fill (a : Biv d) : length y (fill y x a) = 1 := by
  rw [length, h.canon_fill]
  simp only [b, fill, raw, map_add, gap_correction, gap0_expand, add_zero]
  exact div_self ((tri_canon h.hd h.gram).b00 h.hd).ne'

lemma speed_fill (a : Biv d) : speed y (fill y x a) = 1 := by
  rw [speed, h.canon_fill]
  have hp : 0 < p := Nat.lt_trans (by decide) h.hp
  have hd : 0 < d := by rcases h.hd with d | d <;> omega
  simp only [fill, raw, p00_add, p00_expand hp hd, p00_correction hp hd, add_zero]
  exact div_self (right_ne_zero_of_mul (by rw [pivotal h.hd]; exact h.pivot))

lemma readXi_fill (a : Biv d) : readXi y (fill y x a) = x := by
  rw [readXi, normalized, h.length_fill, h.speed_fill, h.canon_fill,
    inv_one, Y.scale_same, one_smul]
  simp only [fill, raw]
  rw [add_assoc, add_sub_cancel_left, project_add, project_expand,
      project_correction, add_zero]

variable {g : Gr d} (hg : g.Positive)
include hg

lemma angular_makeY (a : Biv d) : Y.angular (makeY y x g a) = a := by
  have hrot := (g.isRot_Q h.hd).mul h.frame_rot
  have he : g.lengthFactor * g.sigma = g.angularFactor := by
    rw [Gr.lengthFactor, Gr.angularFactor]
    rw [sq, ← div_div, div_mul_cancel₀ _ hg.sigma.ne']
  rw [makeY, Y.angular_act, Y.angular_scale, h.angular_fill,
      he, unmap, smul_smul, mul_inv_cancel₀ hg.angularFactor.ne', one_smul,
      ← mul_apply_eq_comp, ← wedgeMap_mul, hrot.isOrth.mul_vadj, wedgeMap_one]
  rfl

lemma readRot_makeY (a : Biv d) : readRot y (makeY y x g a) = g.Q := by
  rw [makeY, readRot_transform h.hd ((g.isRot_Q h.hd).mul h.frame_rot) hg.lengthFactor,
    readRot, h.frame_fill, one_mul, mul_assoc, h.frame_rot.isOrth.mul_vadj, mul_one]

lemma readGr_makeY (a : Biv d) : readGr y (makeY y x g a) = g := by
  have hrot := (g.isRot_Q h.hd).mul h.frame_rot
  have he : g.sigma ^ (2 : ℕ) * g.lengthFactor = g.zeta :=
    mul_div_cancel₀ _ (pow_ne_zero _ hg.sigma.ne')
  rw [readGr, h.readRot_makeY hg, makeY,
      speed_transform h.hd hrot hg.lengthFactor, length_transform h.hd hrot hg.lengthFactor,
      h.speed_fill, h.length_fill, mul_one, mul_one, he, Gr.Q, cayleyInv_cayleyRot]

lemma readXi_makeY (a : Biv d) : readXi y (makeY y x g a) = x := by
  rw [makeY, readXi_transform h.hd ((g.isRot_Q h.hd).mul h.frame_rot)
    hg.lengthFactor hg.sigma.ne', h.readXi_fill]

end Ready

/-- Decoding an encoding, with arbitrary angular momentum.
Conditions: valid pivots on the reference, still positive second diagonal
entry in space (`Ready`), scales positive. -/
lemma decode_encode {y : Rows} {u : GaugeCoord p d} (h : Ready y u.2.2)
    (hg : u.2.1.Positive) : decode y (encode y u) = u :=
  Prod.ext (h.angular_makeY hg _) (Prod.ext (h.readGr_makeY hg _) (h.readXi_makeY hg _))

lemma makeY_center {y : Rows} (hd : d = 2 ∨ d = 3)
    (hy : GramOK (gapL 0 y) (gapL 1 y)) (ha : Y.angular y = 0)
    (g : Gr d) :
    makeY y 0 g 0 = g.act y := by
  have hrot : IsRot (frame y) := isRot_gramRot hd hy
  have hcan : Y.angular (canon y) = 0 := by rw [canon, Y.angular_act, ha, map_zero]
  have hf : fill y 0 0 = canon y := by
    simp only [fill, raw, expand_zero, add_zero, hcan, sub_zero, correction_zero]
  have hundo : Y.act (frame y) (canon y) = y := by
    rw [canon, ← act_mul, hrot.isOrth.mul_vadj, Y.act_one]
  rw [makeY, unmap, map_zero, smul_zero, hf, act_mul,
      Y.act_scale (frame y), hundo, Gr.act_apply]

lemma readGr_zeta_transform (hd : d = 2 ∨ d = 3) {R : Rot} (hR : IsRot R)
    {l : ℝ} (hl : 0 < l) (s) (y₀ y : Rows) :
    (readGr y₀ (Y.act R (Y.scale l s y))).zeta =
    (s ^ (2 : ℕ) * l) * (readGr y₀ y).zeta := by
  simp only [Gr.zeta, readGr, speed_transform hd hR hl, length_transform hd hR hl]
  rw [mul_pow, mul_mul_mul_comm]

lemma look_encode {y : Rows} {x : GaugeCoord p d} (h : Ready y x.2.2)
    (hg : x.2.1.Positive) {R : Rot} (hR : IsRot R) {l s : ℝ} (hl : 0 < l) (hs : s ≠ 0) :
    look y (Y.act R (Y.scale l s (encode y x))) =
      (R * x.2.1.Q, s * x.2.1.sigma, (s ^ (2 : ℕ) * l) * x.2.1.zeta, x.2.2) := by
  have hσ (z : Rows) :
      (readGr y (Y.act R (Y.scale l s z))).sigma = s * (readGr y z).sigma :=
    speed_transform h.hd hR hl ..
  rw [look, hσ, readRot_transform h.hd hR hl, readGr_zeta_transform h.hd hR hl,
    readXi_transform h.hd hR hl hs, encode, h.readGr_makeY hg,
    h.readRot_makeY hg, h.readXi_makeY hg]

/-! ## The two-leaf spatial case

At zero angular momentum encoding with identity group does not turn on
the third row if it is initially zero. This lets us realize shape
variations by a common infinitesimal symplectic matrix even here.
-/

/-- Vanishing angular momentum gives isotropy of rows. -/
lemma isotropic {y : Rows} (ha : Y.angular y = 0) (i j : Fin d) :
    SiteRow.omega (Fin p) (y i) (y j) = 0 := by
  by_cases h : i = j
  · rw [h, SiteRow.omega_apply, sub_self]
  obtain ⟨k, hk⟩ := bivPair_cover _ _ h
  have e := (Y.angular_apply y k).symm
  rw [ha, PiLp.zero_apply] at e
  rcases hk with hk | hk <;> rw [hk] at e
  · exact e
  · rw [SiteRow.isSymp_omega.skew, e, neg_zero]

private lemma planar_tri {v : Y (Fin 2) 3} (h : Tri v) (ha : Y.angular v = 0) :
    v 2 = 0 := by
  have hb (i : Fin 3) (j : Fin 2) : (v i).1 j = b v i j := by
    rw [b_fin, inner_axis_right_fin]
  have ht : b v 2 1 = 0 := by
    obtain ⟨s, t, _, hy⟩ := h.2 rfl
    rw [b, hy, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_axis_axis, inner_axis_axis]
    simp
  have he : (v 2).1 = 0 := by
    ext j
    rw [hb]
    fin_cases j
    · exact h.below two_ne_zero
    · exact ht
  -- Isotropy makes third-row momentum orthogonal to positions.
  have orth (i : Fin 3) : ⟪(v i).1, (v 2).2⟫ = 0 := by
    simpa only [SiteRow.omega_apply, he, inner_zero_left, sub_zero] using isotropic ha i 2
  -- Solve using triangularity.
  have he0 := orth 0
  have he1 := orth 1
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, hb,
    Fin.val_zero, Fin.val_one] at he0 he1
  rw [h.below one_ne_zero] at he1
  simp only [zero_mul, zero_add] at he1
  refine Prod.ext he ?_
  ext j
  have hv : (v 2).2 1 = 0 := (mul_eq_zero.mp he1).resolve_left (h.b11 rfl).ne'
  fin_cases j
  · change (v 2).2 0 = 0
    rw [hv, mul_zero, add_zero] at he0
    exact (mul_eq_zero.mp he0).resolve_left (h.b00 (.inr rfl)).ne'
  · exact hv

private lemma planar_frame {y : Y (Fin 2) 3} (hy : y 2 = 0)
    {w : V 3} (hw : w 2 = 0) : frame y w 2 = 0 := by
  have hg (j) : gapL j y 2 = 0 := by
    rw [gapL]
    split
    · rw [Y.gap_some_apply, hy]; rfl
    · rfl
  have he : unitDir (gapL 0 y) 2 = 0 := by
    rw [unitDir, PiLp.smul_apply, hg, smul_zero]
  have hf : unitDir (orthoRem (gapL 0 y) (gapL 1 y)) 2 = 0 := by
    rw [unitDir, PiLp.smul_apply, orthoRem, PiLp.sub_apply, PiLp.smul_apply,
      he, smul_zero, sub_zero, hg, smul_zero]
  rw [← sum_axis_three w, hw, zero_smul, add_zero, map_add, map_smul, map_smul, frame,
    gramRot_axis_zero (.inr rfl), gramRot_axis_one_three, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, he, hf, smul_zero, smul_zero, zero_add]

lemma Ready.makeY_zero_row {y : Rows} {x : Shape p d}
    (h : Ready y x) {i : Fin d} (hi : p ≤ i.val) (hy : y i = 0) :
    makeY y x (gb d) 0 i = 0 := by
  obtain ⟨rfl, rfl⟩ : d = 3 ∧ p = 2 := by have := h.hd; have := h.hp; omega
  obtain rfl : i = 2 := Fin.ext (by omega)
  rw [makeY, Gr.gb_Q, one_mul, Gr.gb_lengthFactor, Gr.gb_sigma,
      Y.scale_same, one_smul, unmap, map_zero, smul_zero]
  have h0 := planar_tri (h.tri_fill 0) (h.angular_fill 0)
  ext j
  · rw [← Y.gap_some_apply, Y.gap_act]
    apply planar_frame hy
    rw [Y.gap_some_apply, h0]
    rfl
  · rw [← Y.mom_some_apply, Y.mom_act]
    apply planar_frame hy
    rw [Y.mom_some_apply, h0]
    rfl

/-! ## Dimension -/

open Module

private lemma count (hp : 2 ≤ p) (i : ℕ) (hi : i < 3) :
    (∑ j : Fin p, if i ≤ j.val ∧ j.val ≠ 0 then (1 : ℕ) else 0) =
    (if i ≤ 1 then 1 else 0) + (p - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, (Nat.sub_add_cancel hp).symm⟩
  have e (j : Fin n) : i ≤ j.val + 1 + 1 := by omega
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [e]

lemma shape_balance (hp : 2 ≤ p) (hd : d = 2 ∨ d = 3) :
    finrank ℝ (Shape p d) + 2 * bivDim d + 2 = 2 * d * p := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h (i : Fin d) : i.val < 3 := by omega
  simp only [count hp _ (h _)]
  rcases hd with rfl | rfl
  · rw [Fin.sum_univ_two]
    change 2 * (1 + (p - 2) + (1 + (p - 2))) + 2 * 1 + 2 = _
    omega
  · rw [Fin.sum_univ_three]
    change 2 * (1 + (p - 2) + (1 + (p - 2)) + (0 + (p - 2))) + 2 * 3 + 2 = _
    omega

lemma finrank_coord (hp : 2 ≤ p) (hd : d = 2 ∨ d = 3) :
    finrank ℝ (GaugeCoord p d) = finrank ℝ Rows := by
  have h1 : finrank ℝ (SiteRow (Fin p)) = p + p := by
    rw [finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
  have h2 : finrank ℝ Rows = 2 * d * p := by
    rw [finrank_pi_fintype]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_add, mul_assoc, two_mul (d * p)]
  have h3 : finrank ℝ (Biv d) = bivDim d := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have h4 : finrank ℝ (Gr d) = bivDim d + (1 + 1) := by
    rw [finrank_prod, h3, finrank_prod, finrank_self]
  rw [h2, finrank_prod, h3, finrank_prod, h4, ← shape_balance hp hd]
  omega

/-!
## Shape chart estimates: criteria

For moderately bounded data only power lower bounds on pivot and
area are needed; we give a criterion
`Gauge.Fit` applicable to a family of references. `Gauge.Patch` is the
good behavior of encoding and decoding in buffered neighborhoods.
-/

open Filter

variable {α β : Type*} (l : Filter α) (a : α → ℝ)

local notation "X" => GaugeCoord p d

/-- Tall enough: rows moderate and both pivot criteria. -/
structure Tall (y : α → Rows) : Prop where
  mod : Moderate l a y
  areaU : ModUnit l a (fun i => area (y i))
  pivotU : ModUnit l a (fun i => pivot (y i))

structure Fit (y : α → Rows) : Prop where
  hp : 2 ≤ p
  hd : d = 2 ∨ d = 3
  tall : Tall l a y
  angular : ∀ᶠ i in l, Y.angular (y i) = 0

@[expose] def center (p) (g : Gr d) : GaugeCoord p d := (0, g, 0)

structure Patch (y : α → Rows) (g : α → Gr d) : Prop where
  encode_center : ∀ᶠ i in l, encode (y i) (center p (g i)) = (g i).act (y i)
  tame_encode (k : ℕ) : Tame k l a (fun i => center p (g i)) (fun i => encode (y i))
  tame_decode (k : ℕ) : Tame k l a (fun i => (g i).act (y i)) (fun i => decode (y i))
  ready {x : α → X} (hx : Tiny l a (fun i => x i - center p (g i))) :
    ∀ᶠ i in l, Ready (y i) (x i).2.2 ∧ (x i).2.1.Positive
  analytic_encode {x : α → X} (hx : Tiny l a (fun i => x i - center p (g i))) :
    ∀ᶠ i in l, AnalyticAt ℝ (encode (y i)) (x i)
  analytic_decode {z : α → Rows} (hz : Tiny l a (fun i => z i - (g i).act (y i))) :
    ∀ᶠ i in l, AnalyticAt ℝ (decode (y i)) (z i)
  encode_decode {z : α → Rows} (hz : Tiny l a (fun i => z i - (g i).act (y i))) :
    ∀ᶠ i in l, encode (y i) (decode (y i) (z i)) = z i

variable {l a}
variable {y : α → Y (Fin p) d} {g : α → Gr d}

lemma Tall.scale (h : Tall l a y) {b} (hab : Subscale l a b) : Tall l b y :=
  ⟨h.mod.scale hab, h.areaU.scale hab, h.pivotU.scale hab⟩

@[elab_without_expected_type]
lemma Fit.reindex (h : Fit l a y) {f : β → α} {l' : Filter β} (hf : Tendsto f l' l) :
    Fit l' (fun i => a (f i)) (fun i => y (f i)) :=
  ⟨h.hp, h.hd, ⟨h.tall.mod.comp_tendsto hf, h.tall.areaU.comp_tendsto hf,
    h.tall.pivotU.comp_tendsto hf⟩, hf.eventually h.angular⟩

lemma Fit.scale (h : Fit l a y) {b} (hab : Subscale l a b) :
    Fit l b y :=
  ⟨h.hp, h.hd, h.tall.scale hab, h.angular⟩

lemma Patch.decode_encode (h : Patch l a y g) {x : α → X}
    (hx : Tiny l a (fun i => x i - center p (g i))) :
    ∀ᶠ i in l, decode (y i) (encode (y i) (x i)) = x i :=
  (h.ready hx).mono fun _ e => Gauge.decode_encode e.1 e.2

lemma Patch.decode_center (h : Patch l a y g) :
    ∀ᶠ i in l, decode (y i) ((g i).act (y i)) = center p (g i) := by
  have ht : Tiny l a (fun i => center p (g i) - center p (g i)) := by
    simp only [sub_self]; exact Tiny.zero
  exact (h.encode_center.and (h.decode_encode ht)).mono fun _ hi => hi.1 ▸ hi.2

end Gauge
end OAI.MathematicalPhysics.NewtonianGravity.One
