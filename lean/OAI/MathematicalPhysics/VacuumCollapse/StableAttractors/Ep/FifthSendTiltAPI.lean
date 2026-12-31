module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendTilt
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendTilt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentEdgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Trio.ScreenTrioAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- end internal

/-!
# Compatible splitting

Use three samples with fixed X-coordinate, so that on each beam at most
one of them can fail the sending screen test. Indeed a pair of samples
has a robust Gram determinant lower bound in the tilt scale; reading as
label modulations gives a lower bound on the transverse wedge as well.

First this gives a box of splittings with robust tests in that scale.
We then pass to the main scale K, allowing the modulation a size and
error controlled only there.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

open Fifth Fifth.Send
open scoped Accelerate

namespace Tilt
open scoped VDom

variable [Epoch]

lemma big : K.Bd 0 tiltScale.val := fast_bd _

lemma rise : Scale.Lift tiltScale K := .of_bd big

lemma rad_pos [Cur] : 0 < tiltRadius := inv_pos.mpr tiltScale.pos

lemma rad_mag : K.Mag 0 tiltRadius := by
  unfold tiltRadius slopeBias
  vdom [big, tiltScale.large 1]

omit [Epoch] in
lemma sample_bounds (i : Fin 3) (k : Fin 2) :
    0.018 ≤ samples i k ∧ samples i k ≤ 0.022 := by
  fin_cases k
  · norm_num [samples]
  · change 0.018 ≤ (9 + i.val : ℝ) / 500 ∧ (9 + i.val : ℝ) / 500 ≤ 0.022
    have h : (i.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) i.val, h]

lemma box : Ev (∀ l xy, ‖xy - tiltXY l‖ ≤ tiltRadius → Trio.Box xy) := by
  have h : Ev (tiltRadius ≤ 0.003) := by
    unfold tiltRadius slopeBias
    vdom []
  evt [h]
  intro l xy hx k
  have hz := (norm_le_pi_norm (xy - tiltXY l) k).trans (hx.trans h)
  change |xy k - samples (choiceXY l) k| ≤ 0.003 at hz
  constructor <;> linarith only [abs_le.mp hz, sample_bounds (choiceXY l) k]

lemma xy_bd (l : ℋ Loom) : tiltScale.Bd 0 (tiltXY l) := by
  apply Scale.Bd.pi; intro k
  have h : Ev (0.018 ≤ tiltXY l k ∧ tiltXY l k ≤ 0.022) := .all (sample_bounds (choiceXY l) k)
  vdom [h]

lemma beam [Cur] (l : Loom) (b : Bool) :
    (sight (l.beam b)).cov 0 = (baseTrio l).beam b := by
  cases b <;> rfl

/-- Display the Gram matrix as pairing `baseDir` against `read`;
the latter has last component zero. -/
def read [Cur] (l : Loom) (x : X 2) (b : Bool) : X 3 :=
  (jac (printY (l.beam b)) 0).mv ((baseTrio l).g.inv.mv ((baseTrio l).part x b))

def wedge (x y : X 3) : ℝ := x 0 * y 1 - x 1 * y 0

omit [Epoch] in
lemma wedge_product (x y u v : X 3) (hu : u 2 = 0) (hv : v 2 = 0) :
    wedge x y * wedge u v = (x ⬝ᵥ u) * (y ⬝ᵥ v) - (x ⬝ᵥ v) * (y ⬝ᵥ u) := by
  simp only [wedge, dotProduct, Fin.sum_univ_three, hu, hv]
  ring

omit [Epoch] in
lemma mem {l : ℋ Loom} (hl : Ev (l ∈ looms)) (b : Bool) :
    Ev (l.beam b ∈ fibres) := by evt [hl]; exact beam_mem_fibres.mpr hl

section

variable [EdgeKit] {l : ℋ Loom} (hl : Ev (l ∈ looms))
include hl

lemma regular : Trio.Regular K (baseTrio l) :=
  let h := EdgeKit.regular hl
  ⟨h.good, rise.bd h.bd, rise.lo h.det, rise.lo h.AB, rise.lo h.Ak, rise.lo h.Bk⟩

lemma inv_bd : tiltScale.Bd 0 (baseTrio l).g.inv :=
  let h := EdgeKit.regular hl
  h.bd.fst.mat_inv₀ h.det

lemma point (b : Bool) : SightPoint (l.beam b) 0 :=
  SightKit.point (mem hl b) Scale.Bd.zero

lemma proj (b : Bool) :
    Ev (∀ x, (jac (printY (l.beam b)) 0).tp.mv (baseDir l x b) =
      (baseTrio l).part x b) := by
  evt [(regular hl).good, (point hl b).project] with g p
  intro x
  apply p
  rw [Loom.sender_beam, beam]
  exact (g.lorentz.symm.inv.bil _ _).trans (g.ortho x b)

/-- Factorization of the Gram determinant of two samples. -/
lemma identity (x y : X 2) (h : x 0 = y 0) (b : Bool) :
    Ev (wedge (baseDir l x b) (baseDir l y b) * wedge (read l x b) (read l y b)
      = ((baseTrio l).C * Trio.Xcoord x b * (x 1 - y 1)) ^ 2) := by
  evt [(regular hl).good, proj hl b, (point hl b).cov_eq] with g p c
  have z (u : X 2) : read l u b 2 = 0 := by
    have h := g.ortho u b
    unfold Trio.dot at h
    rw [Mat.bil_eq_dot, ← beam, c] at h
    exact h
  have e (u v : X 2) : baseDir l u b ⬝ᵥ read l v b =
      (baseTrio l).dot ((baseTrio l).part u b) ((baseTrio l).part v b) := by
    unfold read Trio.dot
    rw [← Mat.dot_tp_mv, p, Mat.bil_eq_dot, dotProduct_comm]
  rw [wedge_product _ _ _ _ (z _) (z _), e, e, e, e, ← g.gram x y b h]
  congr 1
  rw [sq]
  exact congrArg (_ * ·) (g.lorentz.symm.inv.bil _ _)

lemma read_bd (x : X 2) (b : Bool) : tiltScale.Bd 0 (read l x b) :=
  (EdgeKit.margins (mem hl b)).jac_bd.mv₀ <|
    (inv_bd hl).mv₀ ((EdgeKit.regular hl).bd_part (tiltScale.const_bd x) b)

lemma dir_bd {x : ℋ (X 2)} (hx : tiltScale.Bd 0 x) (b : Bool) :
    tiltScale.Bd 0 (baseDir l x b) :=
  (EdgeKit.margins (mem hl b)).rows.mv₀ ((EdgeKit.regular hl).bd_part hx b)

/-- On a single beam, two such samples can't both fail to have
a lower bound on the second transverse label component. -/
lemma pair (b : Bool) (x y : X 2) (h : x 0 = y 0)
    (hx : Trio.Xcoord x b ≠ 0) (hxy : x 1 - y 1 ≠ 0) :
    tiltScale.Lo 0 (baseDir l x b 1) ∨ tiltScale.Lo 0 (baseDir l y b 1) := by
  by_contra! hp
  have e := identity hl x y h b
  simp only [sq] at e
  have b₁ : tiltScale.Bd 0 (wedge (read l x b) (read l y b)) := by
    unfold wedge
    have X := read_bd hl x b
    have Y := read_bd hl y b
    exact (((X.coord 0).mul (Y.coord 1)).sub ((X.coord 1).mul (Y.coord 0))).mono
      (by norm_num)
  have b₂ : ¬ tiltScale.Lo 0 (wedge (baseDir l x b) (baseDir l y b)) := by
    unfold wedge
    have A : tiltScale.Fine 0 (baseDir l x b 1) := by simpa only [Scale.Fine, neg_zero] using hp.1
    have B : tiltScale.Fine 0 (baseDir l y b 1) := by simpa only [Scale.Fine, neg_zero] using hp.2
    have X := dir_bd hl (tiltScale.const_bd x) b
    have Y := dir_bd hl (tiltScale.const_bd y) b
    have h := ((X.coord 0).smul_fine B).sub (A.smul_bd (Y.coord 0))
    rw [Scale.Fine, sub_zero, neg_zero] at h
    exact h
  vdom [e, (EdgeKit.regular hl).mag_C, tiltScale.const_mag hx, tiltScale.const_mag hxy,
    b₁, b₂]

/-- Thus one of the three samples works for both beams, so
the sample maximizing clearance does too. -/
lemma center (b : Bool) : tiltScale.Lo 0 (baseDir l (tiltXY l) b 1) := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ s, tiltScale.Lo 0 (baseDir l (samples i) s 1) := by
    by_contra! h
    choose s hs using h
    obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by decide)
    have hj := hs j
    rw [← e] at hj
    apply (not_or.mpr ⟨hs i, hj⟩)
    apply pair hl
    · rfl
    · cases s i <;> norm_num [samples, Trio.Xcoord]
    · rw [sub_ne_zero]
      simp only [samples, Matrix.cons_val_one, Matrix.cons_val_zero]
      intro eq
      apply hij
      have k := add_left_cancel ((div_left_inj' (by norm_num : (500 : ℝ) ≠ 0)).mp eq)
      exact Fin.ext (Nat.cast_injective k)
  have e : Ev (|baseDir l (samples i) false 1| ≤ |baseDir l (tiltXY l) b 1| ∨
      |baseDir l (samples i) true 1| ≤ |baseDir l (tiltXY l) b 1|) := by
    evt []
    have h : ∀ j, clearance l (samples j) ≤ clearance l (samples (choiceXY l)) := by
      refine Classical.epsilon_spec (p := fun k => ∀ j, clearance l (samples j) ≤
        clearance l (samples k)) ?_
      obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => clearance l (samples j))
        Finset.univ_nonempty
      exact ⟨k, fun j => hk j (Finset.mem_univ _)⟩
    rw [← min_le_iff]
    apply (h i).trans
    cases b
    · exact min_le_left ..
    · exact min_le_right ..
  rcases Ev.or_iff.mp e with e | e <;> exact (hi _).mono_left e

omit hl [EdgeKit] in
lemma affine [Cur] (m : Loom) (b : Bool) (x y : X 2) (t : ℝ) :
    baseDir m (x + t • (y - x)) b - baseDir m x b =
      t • (baseDir m y b - baseDir m x b) := by
  unfold baseDir
  rw [← Mat.mv_sub, ← Mat.mv_sub, ← Mat.mv_smul]
  congr 1
  cases b <;> simp only [Trio.part, Trio.Xcoord, Trio.Ycoord,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;> module

/-- Use the margin at the chosen sample to get it on a box. -/
lemma nearby {x : ℋ (X 2)} (hx : Ev (‖x - tiltXY l‖ ≤ tiltRadius)) (b : Bool) :
    tiltScale.Bd 0 (baseDir l x b) ∧ tiltScale.Lo 0 (baseDir l x b 1) := by
  have hr : tiltScale.Mag (-1) tiltRadius := by unfold tiltRadius slopeBias; vdom []
  let y : ℋ (X 2) := tiltXY l + tiltRadius⁻¹ • (x - tiltXY l)
  have hy : tiltScale.Bd 0 y := by
    apply (xy_bd l).add
    have v : tiltScale.Bd (-1) (x - tiltXY l) := by vdom [hr, hx]
    exact (hr.lo.inv.smul v).mono (by norm_num)
  have h : tiltScale.Bd (-1) (baseDir l x b - baseDir l (tiltXY l) b) := by
    have e : Ev (baseDir l x b - baseDir l (tiltXY l) b =
        tiltRadius • (baseDir l y b - baseDir l (tiltXY l) b)) := by
      evt []
      rw [← affine]
      simp only [y, add_sub_cancel_left, smul_inv_smul₀ rad_pos.ne', add_sub_cancel]
    vdom [e, hr, dir_bd hl hy b, dir_bd hl (xy_bd l) b]
  constructor
  · vdom [h, dir_bd hl (xy_bd l) b]
  · have hx : tiltScale.Bd (-1) (baseDir l x b 1 - baseDir l (tiltXY l) b 1) := h.coord 1
    vdom [hx, center hl b]

lemma ray (b : Bool) : Ev (printRay (l.beam b) =
    (baseTrio l).g.inv.mv ((baseTrio l).beam b)) := by
  evt [(point hl b).cov_eq] with h
  unfold printRay printCov
  rw [← h, beam, Loom.sender_beam]
  rfl

lemma ray_bd (b : Bool) : tiltScale.Bd 0 (printRay (l.beam b)) := by
  have h : tiltScale.Bd 0 ((baseTrio l).beam b) := by
    cases b
    · exact (EdgeKit.regular hl).bd.snd.fst
    · exact (EdgeKit.regular hl).bd.snd.snd.fst
  apply ((inv_bd hl).mv₀ h).congr
  evt [ray hl b] with h
  exact h.symm

/-- Second direction test from the orthogonal splitting property. -/
lemma trans (x : ℋ (X 2)) (b : Bool) : tiltScale.Lo 0
    ((jac (printY (l.beam b)) 0).tp.mv (baseDir l x b) ⬝ᵥ printRay (l.beam (!b))) := by
  have h : tiltScale.Lo 0 ((baseTrio l).dot ((baseTrio l).beam (!b)) (baseTrio l).k) := by
    cases b
    · exact (EdgeKit.regular hl).Bk
    · exact (EdgeKit.regular hl).Ak
  apply h.congr
  evt [(EdgeKit.regular hl).good, proj hl b, ray hl (!b)] with g p r
  have s : (baseTrio l).k = (baseTrio l).part x b + (baseTrio l).part x (!b) := by
    cases b
    · exact (Trio.total _ _).symm
    · rw [add_comm]; exact (Trio.total _ _).symm
  rw [s, r, p]
  have o := g.ortho x (!b)
  unfold Trio.dot at o ⊢
  rw [Mat.bil_add_right, o, add_zero, g.lorentz.symm.inv.bil, Mat.bil_eq_dot]

end

lemma test_eq [Cur] (v : X 3) :
    Send.test v = v 1 * v 1 - slopeBias *
      ((2 + slopeBias) * (v 0 * v 0 + v 1 * v 1) +
        (2 * v 0 + slopeBias * v 2) * v 2) := by
  have h : quartet.out.proj.tp.mv v = ![-v 2, v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> simp [Mat.mv, Mat.tp, Fin.sum_univ_three,
      Label.proj, Label.cov, quartet, finLabel, X.cons]
  have m (x y : X 4) : (mink 3).bil x y =
      -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
    rw [Mat.bil_eq_dot]
    simp [dotProduct, Mat.mv, mink, Fin.sum_univ_four]
  rw [Send.test, h, gram]
  simp only [Nat.reduceAdd, finalScreen, tilt, m, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, Matrix.cons_val, mul_zero, add_zero, mul_neg, neg_neg,
    Nat.succ_eq_add_one, neg_mul, one_mul, zero_mul]
  ring

lemma radial [Cur] (u : ℝ) (v : X 3) :
    Send.test (u • v) = u * u * Send.test v := by
  rw [test_eq, test_eq]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma prod {x y : ℋ ℝ} (hx : tiltScale.Bd 0 x) (hy : tiltScale.Bd 0 y) :
    tiltScale.Bd 0 (x * y) :=
  (hx.mul hy).mono (by norm_num)

/-- First direction test away from a line. -/
lemma screen {v : ℋ (X 3)} (hv : tiltScale.Bd 0 v) (hl : tiltScale.Lo 0 (v 1)) :
    Ev (0 < Send.test v) ∧ tiltScale.Lo 0 (Send.test v) := by
  have hs : tiltScale.Bd (-1) slopeBias := by unfold slopeBias; vdom []
  have d : tiltScale.Bd (-1) (v 1 * v 1 - Send.test v) := by
    simp only [test_eq, sub_sub_cancel]
    have s := hs.mono (show (-1 : ℝ) ≤ 0 by norm_num)
    have t := tiltScale.const_bd (2 : ℝ)
    have x := hv.coord 0
    have y := hv.coord 1
    have z := hv.coord 2
    have h := (prod (t.add s) ((prod x x).add (prod y y))).add
      (prod ((prod t x).add (prod s z)) z)
    exact (hs.mul h).mono (by norm_num)
  have p : Ev (0 ≤ v 1 * v 1) := Ev.all (mul_self_nonneg _)
  constructor
  · vdom [hl, d, p]
  · vdom [hl, d]

lemma perturb {a : ℝ} {x y : ℋ ℝ} (ha : a < 0) (hy : tiltScale.Lo 0 y)
    (d : tiltScale.Bd a (x - y)) : tiltScale.Lo 0 x := by
  vdom [ha, hy, d]

/-- Both, robust to perturbation (testing in the stricter scale). -/
lemma prepared [EdgeKit] {l : ℋ Loom} (hl : Ev (l ∈ looms))
    {x : ℋ (X 2)} (hx : Ev (‖x - tiltXY l‖ ≤ tiltRadius))
    {v : ℋ (X 3)} {b : Bool} (h : ¬ tiltScale.Lo 0 (v - baseDir l x b)) :
    Loom.GoodDir l b v := by
  obtain ⟨a, ha, hv⟩ := Scale.not_lo_iff.mp h
  obtain ⟨bd, gap⟩ := nearby hl hx b
  have bv : tiltScale.Bd 0 v := by vdom [bd, h]
  have g : tiltScale.Lo 0 (v 1) := perturb ha gap (hv.coord 1)
  obtain ⟨pos, lo⟩ := screen bv g
  refine ⟨rise.bd bv, pos, rise.lo lo, rise.lo ?_⟩
  have d := ((EdgeKit.margins (mem hl b)).jac_bd.tp.mv₀ hv).dot (ray_bd hl (!b))
  simp only [Mat.mv_sub, sub_dotProduct, add_zero] at d
  exact perturb ha (trans hl x b) d

lemma stretch {l : ℋ Loom} {v : ℋ (X 3)} {b : Bool}
    (h : Loom.GoodDir l b v) {u : ℋ ℝ} (hu : K.Mag 0 u)
    {f : ℋ (X 3)} (hf : Ev (f = u • v)) :
    Loom.GoodDir l b f where
  bd := by vdom [hu, hf, h.bd]
  screen_pos := by
    evt [hf, hu.lo.ne_zero, h.screen_pos] with e n p
    rw [e, radial]
    exact mul_pos (mul_self_pos.mpr n) p
  screen_lo := by
    apply (((hu.lo.mul hu.lo).mul h.screen_lo).mono (by norm_num)).congr
    evt [hf]
    rw [hf, radial]
  transverse := by
    apply ((hu.lo.mul h.transverse).mono (by norm_num)).congr
    evt [hf]
    rw [hf, Mat.mv_smul, smul_dotProduct, smul_eq_mul]

lemma kit [EdgeKit] : TiltKit where
  mag := rad_mag
  pos := Ev.all rad_pos
  box := box
  regular := regular
  dir {l} hl {x} hx {u} hu {b} {f} hf := by
    let v : ℋ (X 3) := u⁻¹ • f
    have hu' : K.Bd 0 (u⁻¹) := hu.lo.inv.mono (by norm_num)
    have h : K.Fine 0 (v - baseDir l x b) := by
      apply (hf.smul hu').congr
      evt [hu.lo.ne_zero] with n
      rw [smul_sub, inv_smul_smul₀ n]
    rw [Scale.Fine, neg_zero] at h
    apply stretch (prepared hl hx (mt rise.lo h)) hu
    evt [hu.lo.ne_zero] with n
    exact (smul_inv_smul₀ n f).symm

end Tilt

-- end internal

/-- A box of splittings compatible with the sending screen geometry. -/
public theorem tiltKit : Usually TiltKit := /-impl-/ by
  filter_upwards [edgeKit] with e he
  exact Tilt.kit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
