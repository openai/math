module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Wind
public import OAI.MathematicalPhysics.NewtonianGravity.Pair.Plane
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.R.Net

open Filter Pair
open scoped Topology FastNormed

/-- Center relation depending on spin. -/
abbrev Reln := ℝ → Pair → Pair → Prop

structure Composes (R : Reln) : Prop where
  refl (j x) : R j x x
  trans {j x y z} : R j x y → R j y z → R j x z

/-! ## Operations modeling words -/

variable {K L : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

abbrev Raw (K : Type) := K × Pair × Pair → Pair

/-- Validity near a knob setting and a vector.
Input to the operation is `(c,(s, t), x)`, meaning:

* knob setting c;
* scale s; spin s * t;
* starting vector x in these units.

At (s, t)=0 there's only the linear operation. For small (s, t), when the
knob setting is good we get an actual step, going from s • x to the output
scaled by s. -/
structure Valid (R : Reln) (good : K → Prop) (M : K → End) (F : Raw K)
    (c : K) (x : Pair) : Prop where
  smooth : ContDiffAt ℝ 1 F (c, 0, x)
  at_zero : F (c, 0, x) = M c x
  step : ∀ᶠ z in 𝓝 (c, (0 : Pair), x), good z.1 →
    R (z.2.1.1 * z.2.1.2) (z.2.1.1 • z.2.2) (z.2.1.1 • F z)

def Model (R : Reln) (good : K → Prop) (M : K → End) (F : Raw K) : Prop :=
  ∀ᶠ c in 𝓝 (0 : K), ∀ x, Valid R good M F c x

/-- A family of matrices realized by operations. -/
def Op (R : Reln) (good : K → Prop) (M : K → End) : Prop :=
  ∃ F, Model R good M F

/-- A single realized matrix. -/
def Has (R : Reln) (A : End) : Prop :=
  Op R (fun _ : Pair => True) (fun _ => A)

variable {R : Reln} {good : K → Prop} {M N : K → End} {F : Raw K} {A B : End}

namespace Op

lemma eval (h : Op R good M) (x : Pair) : ContDiffAt ℝ 1 (fun c => M c x) 0 := by
  obtain ⟨F, h⟩ := h
  unfold Model at h
  exact ((h.self_of_nhds x).smooth.comp (f := fun c => (c, 0, x)) 0
    (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq
      (h.mono (fun _ hv => (hv x).at_zero.symm))

lemma smooth (h : Op R good M) : ContDiffAt ℝ 1 M 0 :=
  (cols.contDiff.comp_contDiffAt _ ((h.eval e₁).prodMk (h.eval e₂))).congr_of_eventuallyEq
    (.of_forall (fun c => (cols_recover (M c)).symm))

lemma mul (hM : Op R good M) (hN : Op R good N) (hr : Composes R) :
    Op R good (fun c => M c * N c) := by
  obtain ⟨F, hF⟩ := hM
  obtain ⟨G, hG⟩ := hN
  let k (z : K × Pair × Pair) := (z.1, z.2.1, G z)
  refine ⟨F ∘ k, ?_⟩
  unfold Model at *
  filter_upwards [hF, hG] with c hF hG x
  have hk : ContDiffAt ℝ 1 k (c, 0, x) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (hG x).smooth)
  have hw := hF (G (c, 0, x))
  refine ⟨hw.smooth.comp (f := k) _ hk, hw.at_zero.trans
    (congrArg (M c) (hG x).at_zero), ?_⟩
  filter_upwards [(hG x).step, hk.continuousAt.eventually hw.step] with z h₁ h₂ hz
  exact hr.trans (h₁ hz) (h₂ hz)

private lemma of_model {p : L → K} {g : L → Prop}
    (hp : ContDiffAt ℝ 1 p 0) (hg : ∀ l, g l → good (p l))
    (hf : ∀ᶠ l in 𝓝 (0 : L), ∀ x, Valid R good M F (p l) x) :
    Op R g (fun l => M (p l)) := by
  let k (z : L × Pair × Pair) := (p z.1, z.2)
  refine ⟨F ∘ k, ?_⟩
  unfold Model
  filter_upwards [hf, hp.eventually (by decide)] with l hf hp x
  have hk : ContDiffAt ℝ 1 k (l, 0, x) :=
    (hp.comp (l, 0, x) contDiffAt_fst).prodMk contDiffAt_snd
  exact ⟨(hf x).smooth.comp (f := k) _ hk, (hf x).at_zero,
    (hk.continuousAt.eventually (hf x).step).mono (fun _ hz h => hz (hg _ h))⟩

lemma reparam (h : Op R good M) {g : L → Prop} {p : L → K}
    (hp : ContDiffAt ℝ 1 p 0) (hp0 : p 0 = 0) (hg : ∀ l, g l → good (p l)) :
    Op R g (fun l => M (p l)) := by
  obtain ⟨F, hf⟩ := h
  have ht := hp.continuousAt.tendsto
  rw [hp0] at ht
  exact of_model hp hg (ht.eventually hf)

/-- Freeze at a good setting. -/
lemma freeze (h : Op R good M) : ∀ᶠ c in 𝓝 (0 : K), good c → Has R (M c) := by
  obtain ⟨F, hf⟩ := h
  unfold Model at hf
  exact hf.mono fun c hc hg =>
    of_model (p := fun _ => c) contDiffAt_const (fun _ _ => hg) (.of_forall fun _ => hc)

end Op

lemma Has.op (h : Has R A) : Op R good (fun _ => A) :=
  Op.reparam h (p := fun _ => 0) contDiffAt_const rfl (fun _ _ => trivial)

lemma Has.mul (ha : Has R A) (hb : Has R B) (hr : Composes R) : Has R (A * B) :=
  Op.mul ha hb hr

lemma Composes.one (hr : Composes R) : Has R 1 :=
  ⟨fun z => z.2.2, .of_forall (fun _ _ =>
    ⟨contDiffAt_snd.snd, rfl, .of_forall (fun _ _ => hr.refl ..)⟩)⟩

lemma Has.pow (ha : Has R A) (hr : Composes R) (k : ℕ) : Has R (A ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact hr.one
  | succ k ih => rw [pow_succ]; exact ih.mul ha hr

/-! ## Knobs -/

/-- Fill out a wind gauge in the mesh proportion. -/
def gauge (a : ℝ) : Pair := (a, a ^ (3 / 2 : ℝ))

def ticks (a : ℝ) : Prop := Wind.IsMesh (gauge a)

/-- Good settings of a knob (two joins): both zero, or both on the mesh. -/
def tickPair (c : Pair) : Prop := c = 0 ∨ ticks c.1 ∧ ticks c.2

def tickBoth (z : Pair × Pair) : Prop := tickPair z.1 ∧ tickPair z.2

lemma ticks_fst {z : Pair} (hz : Wind.IsMesh z) : ticks z.1 := by
  have h : gauge z.1 = z := Prod.ext rfl hz.snd_eq.symm
  rwa [ticks, h]

/-- The knob moves the image of the given vector in both directions at first order. -/
def Active (D : Pair → End) (v : Pair) : Prop :=
  (fderiv ℝ (fun c => D c v) 0).det ≠ 0

variable {D : Pair → End} {v w : Pair}

private lemma det_cont : Continuous (fun A : End => A.det) :=
  ContinuousLinearMap.continuous_det

namespace Active

private lemma eventually (h : Active D v) (hD : ContDiffAt ℝ 1 D 0) :
    ∀ᶠ w in 𝓝 v, Active D w := by
  have he : ContDiffAt ℝ 0 (fun w => fderiv ℝ (fun c => D c w) 0) v :=
    ContDiffAt.fderiv (f := fun w c => D c w)
      ((hD.comp (v, 0) contDiffAt_snd).clm_apply contDiffAt_fst) contDiffAt_const
      (by rw [zero_add])
  exact (det_cont.continuousAt.comp he.continuousAt).eventually_ne h

private lemma smul (h : Active D v) (hD : ContDiffAt ℝ 1 D 0) {t : ℝ} (ht : t ≠ 0) :
    Active D (t • v) := by
  have he := ((hD.clm_apply (contDiffAt_const (c := v))).differentiableAt
    one_ne_zero).hasFDerivAt.const_smul t
  have heq : (fun c => D c (t • v)) = t • (fun c => D c v) :=
    funext fun c => (D c).map_smul _ _
  rw [Active, heq, he.fderiv, det_smul]
  exact mul_ne_zero (pow_ne_zero _ ht) h

private lemma left (h : Active D v) (hD : ContDiffAt ℝ 1 D 0) (hA : A.det ≠ 0) :
    Active (fun c => A * D c) v := by
  have he := A.hasFDerivAt.comp _ (((hD.clm_apply
    (contDiffAt_const (c := v))).differentiableAt one_ne_zero).hasFDerivAt)
  have heq : fderiv ℝ (fun c => (A * D c) v) 0 = A * fderiv ℝ (fun c => D c v) 0 :=
    he.fderiv
  rw [Active, heq, det_mul]
  exact mul_ne_zero hA h

end Active

/-- Input for access. -/
structure Supply (R : Reln) : Prop extends Composes R where
  large (T : ℝ) : ∃ A : End, Has R A ∧ A.det = 1 ∧ T < ‖A‖
  knobs {v : Pair} : v ≠ 0 →
    ∃ D : Pair → End, Op R tickPair D ∧ (D 0).det ≠ 0 ∧ Active D v

private lemma ticks_unique : UniqueDiffWithinAt ℝ {t | ticks t} 0 := by
  apply uniqueDiffWithinAt_iff_accPt.mpr
  change (𝓝[≠] (0 : ℝ) ⊓ 𝓟 {t | ticks t}).NeBot
  have h : ∀ᶠ n in atTop, Wind.IsMesh (Wind.mesh n) :=
    (eventually_gt_atTop 0).mono fun _ => Wind.isMesh_mesh
  apply Tendsto.neBot (f := fun n => (Wind.mesh n).1) (x := atTop)
  exact le_inf (tendsto_nhdsWithin_iff.mpr
    ⟨continuousAt_fst.tendsto.comp Wind.tendsto_mesh, h.mono (fun _ h => h.fst_pos.ne')⟩)
    (tendsto_principal.mpr (h.mono fun _ => ticks_fst))

/-- Irreducibility: the vector can be moved off the kernel. -/
private lemma Supply.escape (s : Supply R) {P : End} (hP : P ≠ 0) (hv : v ≠ 0) :
    ∃ L : End, Has R L ∧ L.det ≠ 0 ∧ P (L v) ≠ 0 := by
  by_contra! h
  obtain ⟨D, hD, hd, ha⟩ := s.knobs hv
  have he : ∀ᶠ c in 𝓝 (0 : Pair), tickPair c → P (D c v) = 0 := by
    filter_upwards [hD.freeze,
      (det_cont.continuousAt.comp hD.smooth.continuousAt).eventually_ne hd]
      with c hc hd hg
    exact h _ (hc hg) hd
  have hder := P.hasFDerivAt.comp _ (((hD.eval v).differentiableAt
    one_ne_zero).hasFDerivAt)
  have hz : P.comp (fderiv ℝ (fun c => D c v) 0) = 0 := by
    apply (ticks_unique.prod ticks_unique).eq hder.hasFDerivWithinAt
    refine (hasFDerivWithinAt_const _ _ _).congr_of_eventuallyEq ?_
      (he.self_of_nhds (.inl rfl))
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with c hc he
    exact he (.inr hc)
  apply hP
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := ((isInvertible_iff _).mpr ha).surjective y
  exact DFunLike.congr_fun hz x

/-! ## Expanding matrices -/

def half (A : End) := tr A / 2

def disc (A : End) := half A ^ 2 - A.det

/-- Expanding factor. -/
def lam (A : End) := half A + √(disc A)

/-- Other eigenvalue. -/
def mu (A : End) := half A - √(disc A)

/-- Spectral projection for the larger eigenvalue. -/
def proj (A : End) (w : Pair) :=
  (lam A - mu A)⁻¹ • (A w - mu A • w)

/-- Two real eigenvalues, one positive and strictly dominant. -/
def Dominant (A : End) := 0 < tr A ∧ 0 < disc A

private lemma half_cont : Continuous half := tr.continuous.div_const _

private lemma disc_cont : Continuous disc := (half_cont.pow 2).sub det_cont

lemma lam_cont : Continuous lam := half_cont.add disc_cont.sqrt

private lemma mu_cont : Continuous mu := half_cont.sub disc_cont.sqrt

private lemma tr_smul (r : ℝ) (A : End) : tr (r • A) = r * tr A := tr.map_smul _ _

private lemma half_smul (r : ℝ) (A : End) : half (r • A) = r * half A := by
  rw [half, half, tr_smul, mul_div_assoc]

private lemma disc_smul (r : ℝ) (A : End) : disc (r • A) = r ^ 2 * disc A := by
  rw [disc, disc, half_smul, det_smul, mul_pow, mul_sub]

private lemma lam_smul {r : ℝ} (hr : 0 < r) (A : End) : lam (r • A) = r * lam A := by
  rw [lam, lam, half_smul, disc_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr.le, mul_add]

private lemma proj_smul {r : ℝ} (hr : 0 < r) (A : End) (w : Pair) :
    proj (r • A) w = proj A w := by
  have hm : mu (r • A) = r * mu A := by
    rw [mu, mu, half_smul, disc_smul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hr.le, mul_sub]
  rw [proj, proj, lam_smul hr, hm, ← mul_sub, smul_apply,
    mul_smul, ← smul_sub, mul_inv_rev, mul_smul, inv_smul_smul₀ hr.ne']

namespace Dominant

lemma eventually (h : Dominant A) : ∀ᶠ B in 𝓝 A, Dominant B :=
  Eventually.and (tr.continuous.continuousAt (lt_mem_nhds h.1))
    (disc_cont.continuousAt (lt_mem_nhds h.2))

private lemma of_smul {r : ℝ} (h : Dominant (r • A)) (hr : 0 < r) : Dominant A := by
  rw [Dominant, tr_smul, disc_smul, mul_pos_iff_of_pos_left hr,
    mul_pos_iff_of_pos_left (pow_pos hr 2)] at h
  exact h

variable (h : Dominant A)
include h

private lemma gap : |mu A| < lam A := by
  have ha : 0 < half A := half_pos h.1
  have hd := Real.sqrt_pos.2 h.2
  rw [mu, lam, abs_lt]
  exact ⟨by linear_combination 2 * ha, by linear_combination 2 * hd⟩

private lemma ls : lam A - mu A ≠ 0 :=
  sub_ne_zero.mpr (lt_of_le_of_lt (le_abs_self _) h.gap).ne'

lemma proj_cont (w : Pair) : ContinuousAt (fun B => proj B w) A :=
  ((lam_cont.sub mu_cont).continuousAt.inv₀ h.ls).smul
    ((continuousAt_id.clm_apply continuousAt_const).sub
      (mu_cont.continuousAt.smul continuousAt_const))

lemma eigen (w : Pair) : A (proj A w) = lam A • proj A w := by
  have hsum : tr A = lam A + mu A := by unfold lam mu half; ring
  have hprod : A.det = lam A * mu A := by
    rw [lam, mu, ← sq_sub_sq, Real.sq_sqrt h.2.le, disc, sub_sub_cancel]
  rw [proj, map_smul, smul_comm (lam A), map_sub, map_smul,
    ← mul_apply_pair, ← pow_two, cayley_hamilton,
    sub_apply, smul_apply, smul_apply, one_apply_eq_self,
    hprod, mul_smul, hsum, add_smul, sub_right_comm,
    add_sub_cancel_right, smul_sub (lam A)]

private lemma eig_rest (w : Pair) : A (w - proj A w) = mu A • (w - proj A w) := by
  rw [map_sub, h.eigen, smul_sub, sub_eq_sub_iff_sub_eq_sub, ← sub_smul,
    proj, smul_inv_smul₀ h.ls]

lemma limit (w : Pair) :
    Tendsto (fun k : ℕ => (lam A ^ k)⁻¹ • (A ^ k) w) atTop (𝓝 (proj A w)) := by
  have hp (k : ℕ) : (A ^ k) w =
      lam A ^ k • proj A w + mu A ^ k • (w - proj A w) := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, pow_zero, one_smul, one_smul, add_sub_cancel, one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ', mul_apply_pair, ih, map_add, map_smul, map_smul, h.eigen, h.eig_rest,
        pow_succ, pow_succ, mul_smul, mul_smul]
  have hpos : 0 < lam A := (abs_nonneg _).trans_lt h.gap
  have hratio : ‖mu A / lam A‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_lt_one hpos]
    exact h.gap
  have ht := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hratio).smul
    (tendsto_const_nhds (x := w - proj A w))).const_add (proj A w)
  rw [zero_smul, add_zero] at ht
  apply ht.congr'
  refine .of_forall fun k => ?_
  beta_reduce
  rw [hp, smul_add, inv_smul_smul₀ (pow_ne_zero _ hpos.ne'), div_pow, div_eq_inv_mul, mul_smul]

end Dominant

private lemma spec_rank_one (A : End) (hd : A.det = 0) (ht : 0 < tr A) :
    Dominant A ∧ lam A = tr A ∧ mu A = 0 := by
  have he : disc A = half A ^ 2 := by rw [disc, hd, sub_zero]
  have hpos : 0 < half A := half_pos ht
  rw [Dominant, lam, mu, he, Real.sqrt_sq hpos.le]
  exact ⟨⟨ht, pow_pos hpos _⟩, add_halves _, sub_self _⟩

/-! ## Constructing a pump -/

/-- The matrix conditions on a pump. -/
structure Pump (w : Pair) (H : Pair × Pair → End) : Prop where
  nonsingular : (H 0).det ≠ 0
  dominant : Dominant (H 0)
  expanding : 1 < lam (H 0)
  proj_ne : proj (H 0) w ≠ 0
  coarse : Active (fun c => H (c, 0)) (proj (H 0) w)
  fine : Active (fun d => H (0, d)) (proj (H 0) w)

private lemma Supply.concentrate (s : Supply R) (hw : w ≠ 0) :
    ∃ (U : ℕ → End) (τ : ℕ → ℝ) (P : End),
      (∀ n, Has R (U n) ∧ (U n).det ≠ 0 ∧ 0 < τ n) ∧
      Tendsto τ atTop (𝓝 0) ∧ Tendsto (fun n => τ n • U n) atTop (𝓝 P) ∧
      P.det = 0 ∧ P w ≠ 0 := by
  choose A hA hdet hnorm using fun n : ℕ => s.large n
  have hp (n) : 0 < ‖A n‖ := (Nat.cast_nonneg _).trans_lt (hnorm n)
  let t n := ‖A n‖⁻¹
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun n => (hnorm n).le) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hb (n) : t n • A n ∈ Metric.sphere (0 : End) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hp n)), inv_mul_cancel₀ (hp n).ne']
  obtain ⟨P, hp1, k, hk, htP⟩ := (isCompact_sphere (0 : End) 1).tendsto_subseq hb
  rw [Metric.mem_sphere, dist_zero_right] at hp1
  have ht' := ht.comp hk.tendsto_atTop
  have hPd : P.det = 0 := by
    have ht2 := ht'.pow 2
    rw [zero_pow (by decide)] at ht2
    refine tendsto_nhds_unique_of_eventuallyEq (det_cont.continuousAt.tendsto.comp htP)
      ht2 (.of_forall fun n => ?_)
    simp only [Function.comp_apply, det_smul, hdet, mul_one]
  -- Prepend a fixed word so the limit doesn't annihilate w.
  obtain ⟨L, hL, hLd, hne⟩ :=
    s.escape (P := P) (norm_ne_zero_iff.mp (by rw [hp1]; exact one_ne_zero)) hw
  refine ⟨fun n => A (k n) * L, t ∘ k, P * L, fun n =>
    ⟨(hA _).mul hL s.toComposes, by rwa [det_mul, hdet, one_mul],
      inv_pos.mpr (hp _)⟩,
    ht', ?_, by rw [det_mul, hPd, zero_mul], hne⟩
  simpa only [Function.comp_apply, smul_mul_assoc] using htP.mul_const L

private lemma Supply.arrange (s : Supply R) (P : End) (hp : P w ≠ 0) :
    ∃ D : Pair → End, Op R tickPair D ∧ (D 0).det ≠ 0 ∧ Active D (P w) ∧
      P (D 0 (P w)) ≠ 0 := by
  obtain ⟨D, hD, hd, ha⟩ := s.knobs hp
  have hi := ((isInvertible_iff _).mpr hd).injective
  have hn : P ≠ 0 := by rintro rfl; exact hp rfl
  obtain ⟨L, hL, hLd, hne⟩ := s.escape hn ((map_ne_zero_iff _ hi).mpr hp)
  exact ⟨fun c => L * D c, hL.op.mul hD s.toComposes, by
    rw [det_mul]; exact mul_ne_zero hLd hd, ha.left hD.smooth hLd, hne⟩

/-- Test for building a pump from D and a *normalized* matrix P. -/
private def Test (w : Pair) (D : Pair → End) (r : ℝ) (P : End) : Prop :=
  let B := (D 0 * P) ^ 2
  let e := proj B w
  Dominant B ∧ r ^ 2 < lam B ∧ e ≠ 0 ∧
    Active D (P e) ∧ Active D (P (D 0 (P e)))

private lemma test_rank (P : End) (hp : P w ≠ 0) (hs : P.det = 0) (hd : (D 0).det ≠ 0)
    (ha : Active D (P w)) (hne : P (D 0 (P w)) ≠ 0) (hD : ContDiffAt ℝ 1 D 0) :
    Test w D 0 P := by
  let Z := D 0 * P
  let t := tr Z
  have hs' : Z.det = 0 := by rw [show Z = D 0 * P from rfl, det_mul, hs, mul_zero]
  have hsq : Z ^ 2 = t • Z := by rw [cayley_hamilton, hs', zero_smul, sub_zero]
  have hzw : P (Z w) = t • P w := by
    apply ((isInvertible_iff _).mpr hd).injective
    rw [map_smul]
    change Z (Z w) = t • Z w
    rw [← mul_apply_pair, ← pow_two, hsq, smul_apply]
  have ht : t ≠ 0 := by
    intro h
    rw [h, zero_smul] at hzw
    exact hne hzw
  have htrace : tr (Z ^ 2) = t * t := by rw [hsq, tr_smul]
  have hpos : 0 < tr (Z ^ 2) := htrace.symm ▸ mul_self_pos.mpr ht
  obtain ⟨hdom, hl, hm⟩ := spec_rank_one (Z ^ 2) (by rw [det_pow, hs', zero_pow (by decide)]) hpos
  -- P maps the eigenprojection right back to the input P w.
  let e := proj (Z ^ 2) w
  have he : P e = P w := by
    unfold e
    rw [proj, hl, hm, sub_zero, zero_smul, sub_zero, map_smul, htrace,
      hsq, smul_apply, map_smul, hzw, ← mul_smul t t, inv_smul_smul₀ (mul_ne_zero ht ht)]
  refine ⟨hdom, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) ^ 2 < lam (Z ^ 2)
    rw [hl, zero_pow (by decide)]
    exact hpos
  · intro (h : e = 0)
    exact hp (by rw [← he, h, map_zero])
  · change Active D (P e)
    rwa [he]
  · change Active D (P (D 0 (P e)))
    rw [he]
    change Active D (P (Z w))
    rw [hzw]
    exact ha.smul hD ht

private lemma Test.eventually {U : ℕ → End} {τ : ℕ → ℝ} {r : ℝ} {P : End}
    (h : Test w D r P) (hD : ContDiffAt ℝ 1 D 0)
    (hτ : Tendsto τ atTop (𝓝 r)) (hU : Tendsto U atTop (𝓝 P)) :
    ∀ᶠ n in atTop, Test w D (τ n) (U n) := by
  obtain ⟨hd, hl, he, ha, ha'⟩ := h
  have hB := (hU.const_mul (D 0)).pow 2
  have hE := (hd.proj_cont w).tendsto.comp hB
  have hc : Continuous (fun p : End × Pair => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have h₁ := hc.continuousAt.tendsto.comp (hU.prodMk_nhds hE)
  have h₂ := hc.continuousAt.tendsto.comp
    (hU.prodMk_nhds ((D 0).continuous.continuousAt.tendsto.comp h₁))
  exact (hB.eventually hd.eventually).and
    (((hτ.pow 2).eventually_lt (lam_cont.continuousAt.tendsto.comp hB) hl).and
      ((hE.eventually_ne he).and
        ((h₁.eventually (ha.eventually hD)).and (h₂.eventually (ha'.eventually hD)))))

private lemma Active.of_smul {r : ℝ} (h : Active D (r • v)) (hD : ContDiffAt ℝ 1 D 0)
    (hr : 0 < r) : Active D v :=
  inv_smul_smul₀ hr.ne' v ▸ h.smul hD (inv_ne_zero hr.ne')

private lemma Test.denorm {r : ℝ} (h : Test w D r (r • A)) (hr : 0 < r)
    (hD : ContDiffAt ℝ 1 D 0) : Test w D 1 A := by
  have hr' := pow_pos hr 2
  unfold Test at *
  dsimp only at *
  rw [mul_smul_comm, smul_pow, lam_smul hr', proj_smul hr',
    smul_apply, smul_apply, map_smul, map_smul] at h
  obtain ⟨hd, hl, he, ha, ha'⟩ := h
  exact ⟨hd.of_smul hr', by rwa [one_pow, ← mul_lt_mul_iff_right₀ hr', mul_one],
    he, ha.of_smul hD hr, (ha'.of_smul hD hr).of_smul hD hr⟩

private lemma Test.build (h : Test w D 1 A)
    (hD : Op R tickPair D) (hD' : (D 0).det ≠ 0)
    (hA : Has R A) (hA' : A.det ≠ 0)
    (hr : Composes R) :
    ∃ H, Op R tickBoth H ∧ Pump w H := by
  let H (z : Pair × Pair) := (D z.2 * A) * (D z.1 * A)
  refine ⟨H, ?_, ?_⟩
  · have hop := hD.mul hA.op hr
    exact (hop.reparam contDiffAt_snd rfl (fun _ => And.right)).mul
      (hop.reparam contDiffAt_fst rfl (fun _ => And.left)) hr
  · have hdA : (D 0 * A).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hD' hA'
    have heq : (D 0 * A) ^ 2 = H 0 := sq _
    have hd : (H 0).det ≠ 0 := by rw [← heq, det_pow]; exact pow_ne_zero _ hdA
    unfold Test at h
    rw [one_pow, heq] at h
    obtain ⟨hdom, hlam, hne, ha, ha'⟩ := h
    -- Both follow directly by associativity of composition.
    have hcoarse := ha.left hD.smooth hdA
    exact ⟨hd, hdom, hlam, hne, hcoarse, ha'⟩

/-- The expanding word.

* Use unboundedness to get matrices `U n` with a singular renormalized
  limit P. Arrange `P w ≠ 0`.
* Choose a family D with knob active there. Arrange that applying P to the
  output (at knob zero) again doesn't give zero. These arrangements use
  irreducibility (`Supply.escape`).
* Interlace D twice with `U n` to get an expanding word, with two knobs
  that both have full effect on the expanding eigenvector. To check
  these conditions, pass to the normalized limit. There the matrix
  (at knobs zero) is Z² for Z = D(0)P; rank one with positive trace.
-/
theorem Supply.pump (s : Supply R) (hw : w ≠ 0) :
    ∃ H, Op R tickBoth H ∧ Pump w H := by
  obtain ⟨U, τ, P, hu, hτ, hU, hs, hp⟩ := s.concentrate hw
  obtain ⟨D, hD, hd, ha, hne⟩ := s.arrange P hp
  have ht := test_rank P hp hs hd ha hne hD.smooth
  obtain ⟨n, hn⟩ := (ht.eventually hD.smooth hτ hU).exists
  obtain ⟨hA, hA', hpos⟩ := hu n
  exact (hn.denorm hpos hD.smooth).build hD hd hA hA' s.toComposes

end OAI.MathematicalPhysics.NewtonianGravity.Two.R.Net
