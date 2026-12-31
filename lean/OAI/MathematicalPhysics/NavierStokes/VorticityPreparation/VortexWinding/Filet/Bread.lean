module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Clasp.Frame

/-!
# Accessible strand
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Filet

open Set Filter
open scoped Real Topology FastVector

open Clasp

/-! ## Braids with isotropic transverse scale -/

section

open Ambient

/-- Meridional coordinates of a braid in the ring chart. -/
structure Bun where
  x : ℝ → ℝ
  y : ℝ → ℝ

namespace Bun

structure Valid (b : Bun) : Prop where
  gx : LocallyGevrey b.x
  gy : LocallyGevrey b.y
  px : Function.Periodic b.x 1
  py : Function.Periodic b.y 1

/-- Isotropic thickening with a given degree. -/
def braid (b : Bun) (n : ℕ) (w : ℝ) (p : R3) :=
  vec (w * p 0 + b.x (p 2)) (w * p 1 + b.y (p 2)) (n * p 2)

def join (b c : Bun) (n : ℕ) (w : ℝ) : Bun where
  x z := w * c.x z + b.x (n * z)
  y z := w * c.y z + b.y (n * z)

variable {b c : Bun} {n m : ℕ} {w v : ℝ} {p q : R3}

theorem braid_join : (b.join c n w).braid (n * m) (w * v) = b.braid m w ∘ c.braid n v := by
  funext; simp [braid, join]; congr 1 <;> ring

theorem braid_squeeze : b.braid n (w * v) = b.braid n w ∘ squeeze v := by
  funext; simp [braid, squeeze, mul_assoc]

/-- No two strands in the braid of degree n cross. -/
def Separate (b : Bun) (n : ℕ) : Prop :=
  ∀ ⦃z z' : ℝ⦄, Same (n * z) (n * z') → b.x z = b.x z' → b.y z = b.y z' → Same z z'

theorem Separate.core (hb : Separate b n) (hp : p ∈ ctube 0 0) (hq : q ∈ ctube 0 0)
    (h : Rel (b.braid n w p) (b.braid n w q)) : Rel p q := by
  obtain ⟨z, rfl⟩ := of_ctube_zero hp
  obtain ⟨z', rfl⟩ := of_ctube_zero hq
  simp [braid, rel_iff, Clasp.core] at h ⊢
  exact hb h.2.2 h.1 h.2.1

theorem Valid.rel (hb : Valid b) (h : Rel p q) : Rel (b.braid n w p) (b.braid n w q) := by
  obtain ⟨hx, hy, k, hk⟩ := rel_iff.mp h
  simp only [rel_iff, braid, vec_x, vec_y, vec_z, hx, hy, hk]
  have px := hb.px.int_mul k (p 2)
  have py := hb.py.int_mul k (p 2)
  rw [mul_one] at px py
  rw [px, py]
  exact ⟨rfl, rfl, n * k, by rw [mul_add]; push_cast; rfl⟩

theorem Valid.gev (hb : Valid b) : LocallyGevrey (b.braid n w) := by
  intro p
  unfold braid
  have := hb.gx; have := hb.gy
  fun_prop

theorem Valid.det (hb : Valid b) : detD (b.braid n w) p = w ^ 2 * n := by
  have hf : GevreyAt (b.braid n w) p := hb.gev p
  have hd : HasDerivAt (fun x : ℝ => n * x) (n : ℝ) (p 2) := by
    simpa using (hasDerivAt_id' (p 2)).const_mul (n : ℝ)
  rw [detD, det_isotropic _ w _ (vertical_eq hf hd (fun _ => rfl))
    (fun v hv => along_affine hf (.of_forall fun t => by
      apply vec_ext <;> simp [braid, hv] <;> ring)), ← mul_assoc, sq]

theorem Valid.join (hb : Valid b) (hc : Valid c) (n w) : Valid (b.join c n w) := by
  have := hb.gx; have := hb.gy; have := hc.gx; have := hc.gy
  constructor
  · intro p; simp only [Bun.join]; fun_prop
  · intro p; simp only [Bun.join]; fun_prop
  · intro z; simp only [Bun.join, hc.px z, mul_add, hb.px.nat_mul n _]
  · intro z; simp only [Bun.join, hc.py z, mul_add, hb.py.nat_mul n _]

def blend (b c : Bun) (t : ℝ) : Bun where
  x z := mix t (b.x z) (c.x z)
  y z := mix t (b.y z) (c.y z)

theorem Valid.blend (hb : Valid b) (hc : Valid c) (t) : Valid (b.blend c t) := by
  have := hb.gx; have := hb.gy; have := hc.gx; have := hc.gy
  constructor
  · intro p; simp only [Bun.blend]; fun_prop
  · intro p; simp only [Bun.blend]; fun_prop
  · intro z; simp only [Bun.blend, hb.px z, hc.px z]
  · intro z; simp only [Bun.blend, hb.py z, hc.py z]

/-- Sliding cores linearly without collision gives ambient equivalence of
the isotropically thickened braid on an unspecified germ. -/
theorem slide (hn : 0 < n) (hb : Valid b) (hc : Valid c)
    (yb : ∀ z, -π < b.y z) (yc : ∀ z, -π < c.y z) (hw : 0 < w)
    (hs : ∀ t ∈ Icc 0 1, Separate (b.blend c t) n) :
    Grain 0 0 (volumeCoordinates ∘ b.braid n w) (volumeCoordinates ∘ c.braid n w) := by
  simpa [blend] using Grain.deform (a := 0) Real.pi_pos (fun t => (b.blend c t).braid n w)
    (fun _ _ _ => (hb.blend hc _).rel) (by
      have := hb.gx; have := hb.gy; have := hc.gx; have := hc.gy
      intro p; unfold Function.uncurry braid; simp only [blend]; fun_prop)
    (fun t _ p _ => by rw [(hb.blend hc _).det]; positivity)
    (fun t ht p hp => by
      obtain ⟨z, rfl⟩ := of_ctube_zero hp
      simp [braid, core, blend]
      exact mix_mem (convex_Ioi _) ht (yb z) (yc z))
    (fun t ht _ hp _ hq => (hs t ht).core hp hq)

end Bun

end

/-! ## A clasp braid, phased for access -/

section

/-- Reparametrization: longitude shifted forward one consecutive strand,
then reparametrized as for a clasp. -/
def pre (m : ℕ) (z : ℝ) := straighten m (z + 1 / turns m)

/-- Braid on `2*m+1` strands using the clasp construction. -/
def bread (m : ℕ) : Bun where
  x z := flatten 1 (pre m z)
  y z := depth (pre m z)

namespace Bread

theorem small_x (m z) : |(bread m).x z| ≤ 0.05 :=
  abs_flatten (right_mem_Icc.mpr zero_le_one) _

theorem small_y (m z) : |(bread m).y z| ≤ 0.02 := abs_depth _

theorem valid (m) : (bread m).Valid := by
  have h z : Same (pre m z) (pre m (z + 1)) := by
    rw [pre, pre, add_right_comm]
    refine ⟨1, ?_⟩
    simpa using straighten_shift m _ 1
  refine ⟨?_, ?_, fun z => ((h z).flatten_eq 1).symm, fun z => (h z).depth_eq.symm⟩ <;>
    (intro z; simp only [bread, pre]; fun_prop)

theorem phase_start (z : ℝ) : Grain 1 1 volumeCoordinates (volumeCoordinates ∘ (· + core z)) := by
  let L := (Coil.spin z).toLinearIsometry.toContinuousLinearMap
  refine ⟨L, ⟨fun _ => continuousLinearMap_gevreyAt L, fun x => ?_, (Coil.spin z).bijective⟩,
    fun _ _ => .of_forall (spin_volumeCoordinates z)⟩
  rw [Ambient.detD, L.hasFDerivAt.fderiv]
  exact one_pos.trans_eq (Coil.det_spin z).symm

theorem phase_pre (m z) : phase m (pre m z) = turns m * z + 1 := by
  have := one_pos.trans_le (turns_ge m)
  rw [pre, phase_straighten]
  field_simp

/-- The shifted clasp braid is ambiently unknotted (framing included).
Immediate consequence of `winds`. -/
theorem loom (m : ℕ) :
    ∃ w ∈ Ioc 0 0.00001, Grain 1 1 volumeCoordinates
      (volumeCoordinates ∘ (bread m).braid (turns m) w) := by
  obtain ⟨D, hD⟩ := exists_spacing
  have ev : ∀ᶠ w in 𝓝 0, turns m * (100000 * w) < D :=
    (show Continuous (fun w : ℝ => turns m * (100000 * w)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hD.pos))
  obtain ⟨w, h, hw⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (show (0 : ℝ) < 0.00001 by norm_num)))).exists
  have pack : Packing m w w :=
    ⟨hw.1, hw.1, hw.2, hw.2, D, hD, by rwa [min_self]⟩
  obtain ⟨_, -, h⟩ := pack.winds hD
  obtain ⟨_, f, -, hf⟩ := h.exists
  have grain : Grain 1 1 volumeCoordinates
    (volumeCoordinates ∘ ribbon m w w 1) := ⟨f, hf.toIsDiff, hf.eq⟩
  have g := (phase_start (1 / turns m)).compose grain (by fun_prop)
    (fun p hp => by simpa [core, mem_ctube] using hp)
  refine ⟨w, hw, ?_⟩
  convert g using 1
  funext p
  apply periodic_volumeCoordinates
  simp [rel_iff, ribbon, slide, core, Bun.braid, bread, pre]
  exact ⟨1, by push_cast; field_simp⟩

end Bread

/-- A preparatory winding. -/
theorem grain_small {n : ℕ} (hn : Odd n) :
    ∃ (b : Bun), ∃ w > 0, b.Valid ∧ Grain 1 1 volumeCoordinates (volumeCoordinates ∘ b.braid n w) ∧
      MapsTo (b.braid n w) (ctube 1 1) (ctube 1 1) := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨w, hw, g⟩ := Bread.loom m
  refine ⟨_, _, hw.1, Bread.valid m, g, fun p hp => ?_⟩
  have h {x y} (hx : |x| ≤ 1) (hy : |y| ≤ 0.05) : |w * x + y| ≤ 1 := by
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_pos hw.1]
    exact (add_le_add (mul_le_mul hw.2 hx (abs_nonneg _) (by norm_num)) hy).trans (by norm_num)
  exact ⟨h hp.1 (Bread.small_x ..), h hp.2 ((Bread.small_y ..).trans (by norm_num))⟩

end

/-! ## A strand accessible from the left -/

/-- Window of the selected strand, in longitudinal coordinates upstream of
the braid: `n*z ∈ [a,b]` modulo n. -/
def Spot (n : ℕ) (a b z : ℝ) : Prop :=
  ∃ k : ℤ, n * (z - k) ∈ Icc a b

/-- Ambiently trivial braid with a strand accessible from the left and rising. -/
structure Access (n : ℕ) (b : Bun) : Prop where
  valid : b.Valid
  x : ∀ z, |b.x z| ≤ 1
  y : ∀ z, |b.y z| ≤ 1
  loom : ∃ w > 0, Grain 0 0 volumeCoordinates (volumeCoordinates ∘ b.braid n w)
  left : ∀ z, Spot n (-0.1) 1.1 z → ∀ u, b.y z = b.y u → b.x z ≤ b.x u
  rise : b.y 0 < b.y (1 / n)

namespace Bread

variable {p q r z : ℝ} {m : ℕ}

theorem depth_lt (h : radial p < radial q) : depth p < depth q :=
  mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    (sub_lt_sub_right (pow_lt_pow_left₀ h (radial_pos _).le (by decide)) _)
    (by norm_num)) Real.pi_pos

/-- In the active twist, this strand (first of the two branches) is leftmost at its
y-coordinate. -/
theorem depth_left (hr : r ∈ active) (hy : depth (angle r) = depth q) :
    flatten 1 (angle r) ≤ flatten 1 q := by
  have ha := coord_angle (active_collar hr)
  have hp : coord (angle r) ∈ active := ha.symm ▸ hr
  have hq : coord q ∈ strip :=
    in_strip (by rw [← hy]; exact (depth_neg hp).trans_lt (by norm_num))
  have h : radial q ≤ radial (angle r) := le_of_not_gt fun h => (depth_lt h).ne hy
  rw [radial, radial, ha, scale_eq (active_plateau hr)] at h
  rw [flatten_strip (active_strip hp), flatten_strip hq, sn_angle (active_collar hr)]
  have hs : sn q ≤ coord q := by rw [coord_eq_abs hq]; exact le_abs_self _
  linarith [(scale_strip hq).1]

/-- In the selected longitudinal interval, the preimage is in the active twist. -/
theorem selected (hm : 3 ≤ m) (hz : turns m * z ∈ Icc (-0.1) 1.1) :
    ∃ r ∈ active, pre m z = angle r := by
  have h x (hx : x ∈ Ioo 0 (1 / 2)) : phase m x =
      x + m * step (angle 0.20) (angle 0.25) x := by
    rw [phase, ramp_cell ⟨hx.1.le, hx.2.trans (by norm_num)⟩, other,
      ramp_cell ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      step_one angle_gap (show angle _ ≤ x + 1 / 2 by linarith [angle_right, hx.1])]
    ring
  have hp : pre m z ∈ Icc (angle 0.20) (angle 0.25) := by
    constructor
    · rw [← (phase_rising m).strictMono.le_iff_le, h _ ⟨angle_left, angle_gap.trans angle_right⟩,
        step_zero angle_gap le_rfl, phase_pre]
      linarith [hz.1, angle_gap, angle_right]
    · rw [← (phase_rising m).strictMono.le_iff_le, h _ ⟨angle_left.trans angle_gap, angle_right⟩,
        step_one angle_gap le_rfl, phase_pre]
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith [hz.2, angle_left, angle_gap]
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc (by norm_num) continuous_angle.continuousOn hp
  exact ⟨r, hr, e.symm⟩

theorem access (hm : 3 ≤ m) : Access (turns m) (bread m) := by
  obtain ⟨w, hw, g⟩ := loom m
  refine ⟨valid _, fun _ => (small_x ..).trans (by norm_num),
    fun _ => (small_y ..).trans (by norm_num),
    ⟨w, hw.1, g.restrict zero_le_one zero_le_one⟩, ?_, ?_⟩
  · rintro z ⟨k, hk⟩ u hy
    have hx := ((valid m).px.int_mul k).sub_eq z
    have he := ((valid m).py.int_mul k).sub_eq z
    rw [mul_one] at hx he
    rw [← hx]
    rw [← he] at hy
    obtain ⟨r, hr, e⟩ := selected hm hk
    simp only [bread, e] at hy ⊢
    exact depth_left hr hy
  · have hp := one_pos.trans_le (turns_ge m)
    have hu : (turns m : ℝ) * (1 / turns m) = 1 := by field_simp
    obtain ⟨r, hr, er⟩ := selected (z := 0) hm (by norm_num)
    obtain ⟨s, hs, es⟩ := selected (z := 1 / turns m) hm (by rw [hu]; norm_num)
    have h : angle r < angle s := by
      rw [← er, ← es, ← (phase_rising m).strictMono.lt_iff_lt, phase_pre, phase_pre, hu]
      linarith
    have hrs : r < s := lt_of_not_ge fun e => h.not_ge
      (div_le_div_of_nonneg_right (Real.arcsin_le_arcsin e) (by positivity))
    apply depth_lt
    rw [er, es, radial, radial, coord_angle (active_collar hr), coord_angle (active_collar hs),
      scale_eq (active_plateau hr), scale_eq (active_plateau hs)]
    linarith

end Bread

theorem exists_access {n : ℕ} (odd : Odd n) (ge : 7 ≤ n) : ∃ b, Access n b := by
  obtain ⟨m, rfl⟩ := odd
  exact ⟨_, Bread.access (by omega)⟩

/-- A command to pull selected points to the left from x=4. -/
structure Command (n : ℕ) (χ : ℝ → ℝ) : Prop where
  gev : LocallyGevrey χ
  per : Function.Periodic χ 1
  range (z) : χ z ∈ Icc 0 4
  pull (z) : χ z < 4 → Spot n (-0.1) 1.1 z

/-- A braid whose selected strand follows the command up to an arbitrarily small
error. -/
def visit (b : Bun) (χ : ℝ → ℝ) (δ g h : ℝ) : Bun where
  x z := χ z + δ * b.x z
  y z := g * b.y z + h

variable {n : ℕ} {b : Bun} {χ : ℝ → ℝ} {δ g h : ℝ}

theorem Access.separate (hb : Access n b) : b.Separate n := by
  obtain ⟨w, -, f, hf, he⟩ := hb.loom
  have h (z) := (he _ (core_ctube z)).self_of_nhds
  have hz (z) := ctube_radius Real.pi_pos (core_ctube z)
  intro z z' hs hx hy
  suffices Rel (core z) (core z') from (rel_iff.mp this).2.2
  apply (volumeCoordinates_eq_volumeCoordinates (hz z) (hz z')).mp
  apply hf.bij.1
  simp only [Function.comp_apply] at h
  rw [h, h]
  apply periodic_volumeCoordinates
  simp [rel_iff, Bun.braid, core, hx, hy]
  simpa [Same] using hs

/-- No collisions while pulling the strand out: scale y affinely, and at each y,
strict inequalities in x persist. -/
theorem Access.blend (hb : Access n b) (c : Command n χ)
    (hd : 0 < δ) (hg : 0 < g) (t) (ht : t ∈ Icc 0 1) :
    (b.blend (visit b χ δ g h) t).Separate n := by
  intro z u hz hx hy
  simp only [Bun.blend, visit] at hx hy
  have pos {a} (ha : 0 < a) : 0 < 1 - t + t * a := by
    simpa [mix] using mix_pos ht one_pos ha
  have ey : b.y z = b.y u := by
    apply mul_left_cancel₀ (pos hg).ne'
    unfold mix at hy
    linear_combination hy
  let f z := mix t (b.x z) (χ z + δ * b.x z)
  have strict {z u} (ey : b.y z = b.y u) (h : b.x z < b.x u) : f z < f u := by
    have hu : 4 ≤ χ u := le_of_not_gt fun hu =>
      h.not_ge (hb.left u (c.pull u hu) z ey.symm)
    have := mul_lt_mul_of_pos_left h (pos hd)
    unfold f mix
    linarith only [this, mul_le_mul_of_nonneg_left ((c.range z).2.trans hu) ht.1]
  exact hb.separate hz (le_antisymm (le_of_not_gt fun h => (strict ey.symm h).ne hx.symm)
    (le_of_not_gt fun h => (strict ey h).ne hx)) ey

theorem Access.visit_grain (hb : Access n b) (hn : 0 < n)
    (c : Command n χ) (hd : 0 < δ) (hg : 0 < g)
    (hy : ∀ z, -π < g * b.y z + h) {e : ℝ} (he : 0 < e) :
    (visit b χ δ g h).Valid ∧ ∃ w ∈ Ioc 0 e,
      Grain 1 1 volumeCoordinates (volumeCoordinates ∘ (visit b χ δ g h).braid n w) := by
  have hv : (visit b χ δ g h).Valid := by
    have := hb.valid.gx; have := hb.valid.gy; have := c.gev
    constructor
    · intro z; simp only [visit]; fun_prop
    · intro z; simp only [visit]; fun_prop
    · intro z; simp only [visit, c.per z, hb.valid.px z]
    · intro z; simp only [visit, hb.valid.py z]
  obtain ⟨v, hv', grain⟩ := hb.loom
  have h₀ := grain.trans (Bun.slide hn hb.valid hv (fun z =>
    (abs_lt.mp ((hb.y z).trans_lt (by linarith [Real.two_le_pi]))).1)
    hy hv' (hb.blend c hd hg))
  have fat := h₀.fat (show 1 < π by linarith [Real.two_le_pi])
    (fun _ _ h => periodic_volumeCoordinates (hv.rel h))
  obtain ⟨a, ha, ha'⟩ := (fat.and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (div_pos he hv')))).exists
  exact ⟨hv, v * a, ⟨mul_pos hv' ha'.1, (le_div_iff₀' hv').mp ha'.2⟩,
    by rw [Bun.braid_squeeze]; exact ha⟩

end VorticityPreparation.VortexWinding.Filet

end

end OAI.MathematicalPhysics.NavierStokes
