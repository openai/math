module

public import OAI.MathematicalPhysics.NewtonianGravity.One.FlightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Train
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Flight symmetries

Similarity and rotation. In particular the `advance` function, defined
globally (with arbitrary behavior where the chosen apocenter return
does not exist uniquely), commutes exactly with both.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {ι κ : Type} {d : ℕ}

/-! ### Binary transformations -/

namespace Bin

open Geographic in
lemma ray_isRay (b : Bin d) (hne : b.1 ≠ 0) (hrad : ⟪b.1, b.2⟫ = 0) :
    IsRay b.ray := by
  simp only [ray, n, IsRay, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), real_inner_smul_left,
    real_inner_smul_right, hrad, mul_zero, and_self]

lemma scale_apply (a b : ℝ) (z : Bin d) :
    scale a b z = (a • z.1, b • z.2) := rfl

lemma scale_scale (a b c d' : ℝ) (z : Bin d) :
    scale a b (scale c d' z) = scale (a*c) (b*d') z := by
  simp only [scale_apply, mul_smul]

lemma n_scale {a : ℝ} (ha : 0 < a) (b : ℝ) (z : Bin d) :
    n (scale a b z) = n z := by
  simp only [n, scale_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    mul_inv_rev, mul_smul]
  rw [inv_smul_smul₀ ha.ne']

lemma ray_scale {a : ℝ} (ha : 0 < a) (b : ℝ) (z : Bin d) :
    ray (scale a b z) = (n z, (a*b) • z.ray.2) := by
  rw [ray, n_scale ha]
  simp only [ray, scale_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  rw [smul_smul, mul_right_comm, mul_smul]

def sim (a : ℝ) (z : Bin d) : Bin d := scale (a^2) a⁻¹ z

lemma sim_apply (a : ℝ) (z : Bin d) : z.sim a = (a ^ 2 • z.1, a⁻¹ • z.2) := rfl

lemma H_sim (a k : ℝ) (z : Bin d) :
    (z.sim a).H k = (a ^ 2)⁻¹ * z.H k := by
  simp only [H, sim_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a),
    mul_pow, sq_abs, inv_pow]
  rw [mul_sub, ← mul_div_assoc, mul_comm (a^2), div_mul_eq_div_div, div_eq_inv_mul _ (a^2)]

lemma ray_sim {a : ℝ} (ha : 0 < a) (z : Bin d) :
    (z.sim a).ray = (z.n, a • z.ray.2) := by
  rw [sim, ray_scale (pow_pos ha _), sq, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]

lemma apo_sim {a : ℝ} (ha : 0 < a) (z : Bin d) :
    ‖(z.sim a).1‖ * ‖(z.sim a).2‖ ^ 2 = ‖z.1‖ * ‖z.2‖ ^ 2 := by
  simp only [sim_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a),
    mul_pow, sq_abs, inv_pow]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (pow_pos ha _).ne', one_mul]

lemma inner_sim (a : ℝ) (z : Bin d) :
    ⟪(z.sim a).1, (z.sim a).2⟫ = a * ⟪z.1, z.2⟫ := by
  simp only [sim_apply, real_inner_smul_left, real_inner_smul_right]
  by_cases h : a = 0
  · rw [h, inv_zero, zero_mul, zero_mul]
  rw [← mul_assoc, sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

lemma scale_sim (a b c : ℝ) (z : Bin d) :
    scale a b (z.sim c) = sim c (scale a b z) := by
  rw [sim, sim, scale_scale, scale_scale, mul_comm a, mul_comm b]

def act (Q : V d →L[ℝ] V d) (z : Bin d) : Bin d := (Q z.1, Q z.2)

variable {Q : V d →L[ℝ] V d} (hQ : ∀ x, ‖Q x‖ = ‖x‖)
include hQ

lemma H_act (k : ℝ) (z : Bin d) :
    (z.act Q).H k = z.H k := by
  simp only [H, act, hQ]

lemma inner_act (z : Bin d) :
    ⟪(z.act Q).1, (z.act Q).2⟫ = ⟪z.1, z.2⟫ :=
  (show V d →ₗᵢ[ℝ] V d from ⟨Q, hQ⟩).inner_map_map ..

end Bin

lemma period_sim {a : ℝ} (ha : 0 < a) (k e : ℝ) :
    Kepler.period k ((a ^ 2)⁻¹ * e) = a ^ 3 * Kepler.period k e := by
  rw [Kepler.period, Kepler.period, Kepler.freq, Kepler.freq, mul_left_comm (-2:ℝ),
    Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg a)), Real.sqrt_inv, Real.sqrt_sq ha.le,
    mul_pow, inv_pow, mul_div_assoc (a^3)⁻¹, div_mul_eq_div_div_swap, div_inv_eq_mul, mul_comm]

namespace Train

section
variable [Fintype κ] (m : Mass (Option κ))

lemma ofPhase_scale (q v : Config (Option κ) d) (a b : ℝ) :
    Y.ofPhase m (a • q, b • v) = Y.scale a b (Y.ofPhase m (q, v)) := by
  apply Y.ext_leaf <;> intro i
  · rw [Y.gap_scale, Y.gap_ofPhase, Y.gap_ofPhase, smul_sub]
    rfl
  · rw [Y.mom_scale, Y.mom_some_ofPhase, Y.mom_some_ofPhase, map_smul,
      Pi.smul_apply, smul_comm]

lemma ofPhase_act (Q : V d →L[ℝ] V d) (q v : Config (Option κ) d) :
    Y.ofPhase m (rotateConfig Q q, rotateConfig Q v) = Y.act Q (Y.ofPhase m (q, v)) := by
  apply Y.ext_leaf <;> intro i
  · rw [Y.gap_act, Y.gap_ofPhase, Y.gap_ofPhase, map_sub]
    rfl
  · rw [Y.mom_act, Y.mom_some_ofPhase, Y.mom_some_ofPhase, map_smul]
    exact congrArg _ (Y.central_map ..)

end

variable (T : Train ι κ) (m : Mass ι)

lemma lay_smul (y : V d) (q) (a : ℝ) :
    T.lay m (a • y) (a • q) = a • T.lay m y q := by
  rw [lay, lay, map_smul, map_smul, smul_add]

lemma binary_similarity (a : ℝ) (z : Phase ι d) :
    T.binary m (similarity a z) = Bin.sim a (T.binary m z) := by
  rw [binary_apply, similarity_fst, similarity_snd, map_smul, map_smul]
  rfl

section
variable (Q : V d →L[ℝ] V d)

lemma relBin_rotate (x : Config ι d) :
    T.relBin m (rotateConfig Q x) = Q (T.relBin m x) := by
  rw [relBin_apply, relBin_apply, map_smul, map_sub]
  rfl

lemma sites_rotate (x : Config ι d) :
    T.sites m (rotateConfig Q x) = rotateConfig Q (T.sites m x) := by
  refine funext (Y.cases_split ?_ (fun i => ?_))
  · rw [rotateConfig_apply, sites_traveler, sites_traveler, center_apply, center_apply,
      map_smul, map_add, map_smul, map_smul]
    rfl
  · rw [rotateConfig_apply, sites_station, sites_station]
    rfl

lemma binary_rotate (z : Phase ι d) :
    T.binary m (rotatePhase Q z) = Bin.act Q (T.binary m z) :=
  Prod.ext (T.relBin_rotate ..) (T.relBin_rotate ..)

lemma read_rotate [Fintype κ] (z : Phase ι d) (ε : ℝ) :
    T.read m ε (rotatePhase Q z) =
      (Bin.act Q (T.binary m z), Y.act Q (T.read m ε z).2) := by
  rw [read_apply, binary_rotate, rotatePhase_fst, rotatePhase_snd,
    sites_rotate, sites_rotate, ← map_smul]
  rw [ofPhase_act, read_apply]
end

variable [Fintype κ]

lemma read_similarity (ε a : ℝ) (z : Phase ι d) :
    T.read m ε (similarity a z) =
      (Bin.sim a (T.binary m z), Y.scale (a^2) a⁻¹ (T.read m ε z).2) := by
  rw [read_apply, binary_similarity, similarity_fst, similarity_snd, map_smul, map_smul,
    smul_comm ε, ofPhase_scale, read_apply]

lemma read_mul (a ε : ℝ) (z : Phase ι d) :
    T.read m (a * ε) z =
      (T.binary m z, Y.scale a 1 (T.read m ε z).2) := by
  rw [read_apply, read_apply]
  dsimp only
  rw [← ofPhase_scale, mul_smul, one_smul]

lemma write_sim (ε a : ℝ) (b : Bin d) (y : Y (Option κ) d) :
    T.write m ε (Bin.sim a b, Y.scale (a^2) a⁻¹ y) =
      similarity a (T.write m ε (b, y)) := by
  apply Prod.ext
  · simp only [similarity_fst, write_fst, Bin.sim_apply, Y.pos_scale]
    rw [smul_comm, lay_smul]
  · simp only [similarity_snd, write_snd, Bin.sim_apply, Y.vel_scale, lay_smul]

variable [Fintype ι]

lemma Good.similarity {T : Train ι κ} {m : Mass ι} {x : Phase ι d} (h : T.Good m x)
    (hm : m.Pos) {a : ℝ} (ha : 0 < a) : T.Good m (similarity a x) where
  center := by
    rw [m.com_similarity, h.center]
    simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Prod.mk_zero_zero]
  rad := by
    rw [T.rad_zero_iff hm, binary_similarity, Bin.inner_sim,
      (T.rad_zero_iff hm x).mp h.rad, mul_zero]
  ne := by
    rw [binary_similarity]
    exact smul_ne_zero (pow_pos ha 2).ne' h.ne
  apo := by
    rw [binary_similarity, Bin.apo_sim ha]
    exact h.apo
  order r hr hr' hp := by
    rw [binary_similarity, Bin.apo_sim ha] at hp
    rw [binary_similarity, Bin.scale_sim, read_similarity]
    dsimp only
    rw [write_sim, m.H_similarity, m.H_similarity]
    exact mul_lt_mul_of_pos_left (h.order r hr hr' hp) (inv_pos.mpr (pow_pos ha 2))

end Train

/-! ### Equivariance of the return rule

An abstract covariance lemma so the closest-root convention commutes exactly,
even off the regular set. -/

namespace K

/-- Signed period. -/
def per (k : ℝ) (s : Side) (b : Bin d) := s.time (Kepler.period k (b.H k))

namespace Advance

variable [Fintype ι] (m : Mass ι) (k : ℝ) (binary : Phase ι d → Bin d) (s : Side)

def hit (x : Phase ι d) (t : ℝ) : Prop :=
  let b := binary ((m.vf d).flow t x)
  t ∈ (m.vf d).times x ∧ ⟪b.1, b.2⟫ = 0

def time (x : Phase ι d) : ℝ :=
  let p := per k s (binary x)
  p * ratio fun r => hit m binary x (p * r)

lemma apply (x : Phase ι d) (c : ℝ) :
    advance m k binary s (x, c) =
      ((m.vf d).flow (time m k binary s x) x, c + time m k binary s x) := rfl

lemma iterate_covariant (F : Phase ι d → Phase ι d) (l : ℝ)
    (ht : ∀ t x, l * t ∈ (m.vf d).times (F x) ↔ t ∈ (m.vf d).times x)
    (hf : ∀ t x, (m.vf d).flow (l * t) (F x) = F ((m.vf d).flow t x))
    (hp : ∀ x, per k s (binary (F x)) = l * per k s (binary x))
    (hs : ∀ x, ⟪(binary (F x)).1, (binary (F x)).2⟫ = 0 ↔
      ⟪(binary x).1, (binary x).2⟫ = 0)
    (n : ℕ) (x : Phase ι d) (c : ℝ) :
    (advance m k binary s)^[n] (F x, l*c) =
      let v := (advance m k binary s)^[n] (x, c)
      (F v.1, l*v.2) := by
  have ht' (x : Phase ι d) : time m k binary s (F x) = l * time m k binary s x := by
    simp only [time, hp, mul_assoc, hit, ht, hf, hs]
  induction n generalizing x c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, apply, apply, ht', hf,
      ← mul_add, ih]

end Advance

lemma side_mul (s : Side) (a b : ℝ) : s.time (a*b) = a * s.time b := by
  cases s
  · rfl
  · exact (mul_neg a b).symm

lemma per_move {a : ℝ} (ha : 0 < a) {Q : V d →L[ℝ] V d} (hQ : ∀ x, ‖Q x‖ = ‖x‖)
    (k : ℝ) (s : Side) (b : Bin d) :
    per k s ((b.act Q).sim a) = a ^ 3 * per k s b := by
  rw [per, Bin.H_sim, Bin.H_act hQ, period_sim ha, side_mul, per]

variable [Fintype ι] (T : Train ι κ) (m : Mass ι) (s : Side)

variable [Fintype κ]

def run (L : ℝ) (h : ℕ) (x : Phase ι d) : Out κ d :=
  let v := (advance m (T.k m) (T.binary m) s)^[h] (x, 0)
  (T.read m L⁻¹ v.1, v.2 / L)

lemma run_move {a : ℝ} (ha : 0 < a) {Q : V d →L[ℝ] V d} (hQ : ∀ x, ‖Q x‖ = ‖x‖)
    (L : ℝ) (h : ℕ) (x : Phase ι d) :
    run T m s L h (similarity a (rotatePhase Q x)) =
      moveOut a Q (run T m s L h x) := by
  have hc := Advance.iterate_covariant m (T.k m) (T.binary m) s
    (fun x => similarity a (rotatePhase Q x)) (a ^ 3)
    (fun t z => by
      rw [m.times_similarity ha, mul_div_cancel_left₀ _ (pow_pos ha _).ne', m.times_rotatePhase hQ])
    (fun t z => by
      rw [m.flow_similarity ha, mul_div_cancel_left₀ _ (pow_pos ha _).ne', m.flow_rotatePhase hQ])
    (fun z => by rw [T.binary_similarity, T.binary_rotate, per_move ha hQ])
    (fun z => by
      rw [T.binary_similarity, T.binary_rotate, Bin.inner_sim, Bin.inner_act hQ, mul_eq_zero,
        or_iff_right ha.ne'])
    h x 0
  rw [mul_zero] at hc
  simp only [run, hc, T.read_similarity, T.binary_rotate, T.read_rotate, mul_div_assoc]
  rfl

end K

/-! ### Unit conversion and uniqueness for middle matching -/

namespace Train

variable [Fintype κ] (T : Train ι κ) {m : Mass ι} (hm : m.Pos)

include hm

lemma report_convert {L v L₀ v₀ : ℝ} (hv : 0 < v) (hL₀ : 0 < L₀) (hv₀ : 0 < v₀)
    (u : Bin d × Y (Option κ) d) :
    T.report m L v (similarity v₀⁻¹ (T.write m L₀⁻¹ u)) =
      convert (v / v₀) (L₀ / L) u := by
  rw [report, similarity_similarity, ← div_eq_mul_inv,
    show L⁻¹ = (L₀ / L) * L₀⁻¹ from by est [hL₀], T.read_mul, T.read_similarity,
    T.binary_similarity, T.binary_write hm, T.read_write hm (inv_ne_zero hL₀.ne')]
  dsimp only
  rw [Y.scale_scale, one_mul, Bin.ray_sim (div_pos hv hv₀), convert]

variable [Fintype ι] {T}

lemma Good.isRay {x : Phase ι d} (hx : T.Good m x) :
    Geographic.IsRay (T.binary m x).ray :=
  Bin.ray_isRay _ hx.ne ((T.rad_zero_iff hm x).mp hx.rad)

omit hm in
private lemma ray_ratio (b c : Bin d) (hr : b.ray = c.ray) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) :
    let a := ‖c.1‖ / ‖b.1‖
    0 < a ∧ Bin.scale a a⁻¹ b = c := by
  have hn : b.n = c.n := congrArg Prod.fst hr
  have hp : ‖b.1‖ • b.2 = ‖c.1‖ • c.2 := congrArg Prod.snd hr
  rw [Bin.n, Bin.n] at hn
  have hb := norm_pos_iff.mpr hb
  have hc := norm_pos_iff.mpr hc
  dsimp only [Bin.scale_apply]
  refine ⟨div_pos hc hb, Prod.ext ?_ ?_⟩
  · dsimp only
    rw [div_eq_mul_inv, mul_smul, hn, smul_inv_smul₀ hc.ne']
  · dsimp only
    rw [inv_div, div_eq_inv_mul, mul_smul, hp, inv_smul_smul₀ hc.ne']

omit hm in
private lemma apo_lt (k a : ℝ) (b c : Bin d) (ha : 0 < a) (h : Bin.scale a a⁻¹ b = c)
    (hc : ‖c.1‖ * ‖c.2‖ ^ 2 < k) :
    ‖b.1‖ * ‖b.2‖ ^ 2 < a * k := by
  subst c
  simp only [Bin.scale_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow, sq_abs] at hc
  est [hc, ha]

private lemma unique_of_le {x y : Phase ι d} (hx : T.Good m x) (hy : T.Good m y)
    (he : m.H x = m.H y) (hr : (T.binary m x).ray = (T.binary m y).ray)
    (hs : (T.read m 1 x).2 = (T.read m 1 y).2)
    (hl : ‖(T.binary m y).1‖ ≤ ‖(T.binary m x).1‖) : x = y := by
  let a := ‖(T.binary m y).1‖ / ‖(T.binary m x).1‖
  obtain ⟨ha, hr⟩ : 0 < a ∧ _ := ray_ratio _ _ hr hx.ne hy.ne
  have hw : T.write m 1 (Bin.scale a a⁻¹ (T.binary m x), (T.read m 1 x).2) = y := by
    rw [hr, hs]; exact T.write_read hm one_ne_zero hy.center
  have hle : a ≤ 1 := (div_le_one (norm_pos_iff.mpr hx.ne)).mpr hl
  rcases hle.eq_or_lt with h|h
  · rw [h, inv_one, Bin.scale_apply, one_smul, one_smul] at hw
    exact (T.write_read hm one_ne_zero hx.center).symm.trans hw
  · have ht := hx.order a ha h (apo_lt _ _ _ _ ha hr hy.apo)
    rw [hw, he] at ht
    exact (lt_irrefl _ ht).elim

lemma Good.unique {x y : Phase ι d} (hx : T.Good m x) (hy : T.Good m y)
    (he : m.H x = m.H y) (hr : (T.binary m x).ray = (T.binary m y).ray)
    {ε : ℝ} (he' : ε ≠ 0) (hs : (T.read m ε x).2 = (T.read m ε y).2) :
    x = y := by
  have h : (T.read m 1 x).2 = (T.read m 1 y).2 := by
    rw [← inv_mul_cancel₀ he', T.read_mul, T.read_mul, hs]
  cases le_total ‖(T.binary m y).1‖ ‖(T.binary m x).1‖ with
  | inl hl => exact unique_of_le hm hx hy he hr h hl
  | inr hl => exact (unique_of_le hm hy hx he.symm hr.symm h.symm hl).symm

end Train
end OAI.MathematicalPhysics.NewtonianGravity.One
