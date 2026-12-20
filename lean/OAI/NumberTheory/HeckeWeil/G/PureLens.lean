module
public import OAI.NumberTheory.HeckeWeil.G.Lens
public import OAI.NumberTheory.HeckeWeil.G.Probe
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Optics

open AR Web

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

lemma half_probe (p : prism W) (he : p.val ∈ (prism W).extremePoints ℝ)
    {φ ψ : Hue W} {M : ℝ} (h : Node φ M) (k : Node ψ M) (hm : 0 < M)
    (e : ∀ A x, φ A x + ψ A x = 2 * M * p.val A x)
    (x : Bnd (W A)) : φ A x = M * p.val A x := by
  have norm {θ} (g : Node θ M) : M⁻¹ • θ ∈ prism W := by
    simpa only [prism, Set.mem_ofPred, inv_mul_cancel₀ hm.ne'] using g.smul (inv_nonneg.mpr hm.le)
  have q := he.2 (norm h) (norm k) (by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext B y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_add, e]
    field_simp)
  rw [← q]
  exact (mul_inv_cancel_left₀ hm.ne' _).symm

variable [RevalAPI.{1}] [DisplAPI.{1}] (p : prism W)

lemma seeAnchor (t : ℝ) : see p (A := A) (anchor t) = anchor t := by
  rw [anchor, seeShift, seeZero, anchor]

lemma seeInCap {x : Bnd (W A)} {a b} (h : InCap a b x) :
    InCap a b (see p x) :=
  ⟨by rw [← seeAnchor]; exact seeMono p h.1,
   by rw [← seeAnchor]; exact seeMono p h.2⟩

lemma seeCapped (x : Bnd (W A)) : Capped (see p x) := by
  obtain ⟨_, _, h⟩ := Region.capped_val.mp (Bnd.capped x)
  exact ⟨_, _, seeInCap p h⟩

lemma probe_node {y z : web p A} (h : y ≤ z) :
    Node (fun _ x => probe y z (see p x)) (len z - len y) where
  mono _ := (probe_mono h).comp (seeMono p)
  modular := by intros; rw [seeInf, seeSup, probe_modular]
  zero := by intro; rw [seeZero, probe_zero]
  shift := by intros; rw [seeShift, probe_shift]
  act := by intros; rw [seeAct, probe_act]
  ten := by intros; rw [seeTen, probe_ten]

lemma probe_product (he : p.val ∈ (prism W).extremePoints ℝ)
    {y : web p A} (hy : Capped y) (x : Bnd (W B)) :
    probe 0 y (see p x) = len y * len (see p x) := by
  obtain ⟨a, b, ha, hb⟩ := hy
  obtain ⟨M, m⟩ := exists_gt (max 0 (max (len y - a) (b - len y)))
  rw [max_lt_iff, max_lt_iff] at m
  have f : 0 ≤ shift y (M - len y) :=
    le_shift_iff.mpr ((anchor_mono (by linarith : -(M - len y) ≤ a)).trans ha)
  have g : y ≤ shift 0 (M + len y) := hb.trans (anchor_mono (by linarith))
  have h := probe_node p f
  have k := probe_node p g
  rw [len_shift, Lat.rate_one, len_zero, one_mul, sub_zero, add_sub_cancel] at h
  rw [len_shift, Lat.rate_one, len_zero, one_mul, zero_add, add_sub_cancel_right] at k
  have e := half_probe p he h k m.1 (by
    intro D w
    rw [probe_end, probe_end, probe_swap 0, seeLen]
    ring) x
  rw [probe_end, ← seeLen] at e
  linarith

/-- Diagonal test (a closed condition sufficient to trivialize the center). -/
def Focused : Prop :=
  ∀ (A : F) (x : Bnd (W A)),
    size (see p (cappedTen x x)) ^ 2 =
      2 * size (see p x) ^ 2 + 2 * len (see p x) ^ 2

lemma focused_extreme (he : p.val ∈ (prism W).extremePoints ℝ) :
    Focused p := by
  intro A x
  have h := probe_product p he (seeCapped p x) x
  rw [probe, coupling, ten_zero, dist_origin_left, dist_origin_left] at h
  rw [seeTen]
  linarith

lemma Focused.diag {p : prism W} (hf : Focused p) (x : web p A) :
    size (x ⊗ᵍ x) ^ 2 = 2 * size x ^ 2 + 2 * len x ^ 2 := by
  induction x using (seeDense p).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x => rw [← seeTen]; exact hf A x

lemma Focused.center {p : prism W} (hf : Focused p) :
    TrivialCenter (web p) where
  center x h := by rw [Center, hf.diag, h]; ring

end OAI.NumberTheory.HeckeWeil.G.Optics
