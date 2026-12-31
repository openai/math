module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.BoundsAndIdentities
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.JetsInLabelAndGraphCoordinates
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import OAI.Analysis.Calculus.JetBounds.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.Analysis.Fourier.RectangularTorus.Char

/-!
# Vertical calculus of the spectral gauge

* Regularity, periodicity and jet estimates of projected fields.
* Characterization of the gauge by vertical derivatives.
* Clipping or otherwise weakening the gauge.
* Passing from tiny errors, even locally in height, to the gauge.
* Reading off vertical jet estimates on the projection coefficients.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.Spec

open scoped FastVector ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {w v : Weight} {A B d : ℝ} {q : ℕ} {f : R3 → E}

/-! ### Projection -/

section Deriv

variable {f' : R3 → E}

theorem lowpass_hasDerivAt (w : Weight) {z : ℝ}
    (h : ∀ X : R2, HasDerivAt (fun t => f (put X t)) (f' (put X z)) z) (X : R2) :
    HasDerivAt (fun t => lowpass w f (put X t)) (lowpass w f' (put X z)) z := by
  simp only [lowpass_kernel, hor_put, put_2]
  exact HasDerivAt.fun_sum (fun _ _ => (h _).const_smul _)

theorem lowpass_timeDeriv (w : Weight) {g : ℝ → R3 → E} {s : Set ℝ} {t : ℝ}
    (h : ∀ x, HasDerivWithinAt (g · x) (f' x) s t) (x : R3) :
    HasDerivWithinAt (fun t => lowpass w (g t) x) (lowpass w f' x) s t := by
  simp only [lowpass_kernel]
  exact HasDerivWithinAt.fun_sum (fun _ _ => (h _).const_smul _)

end Deriv

theorem Weight.contDiff_kernel (w : Weight) (i : w.quad.Index) {n : ℕ∞ω} :
    ContDiff ℝ n (fun x => w.kernel x i) := by
  unfold kernel wave
  exact ContDiff.sum (fun k _ => contDiff_const.mul (contDiff_const.add
    (innerSL ℝ k).contDiff.neg).cos)

theorem lowpass_cxOn {T : Type*} [TopologicalSpace T] {s : Set T}
    (w : Weight) {f : T → R3 → E} {n : ℕ∞ω}
    (hf : ∀ X, SpatialContDiffOn n (fun t z => f t (put X z)) (s ×ˢ Set.univ)) :
    SpatialContDiffOn n (fun t => lowpass w (f t)) (s ×ˢ Set.univ) := by
  classical
  conv => arg 2; ext t x; rw [lowpass_kernel]
  generalize (Finset.univ : Finset w.quad.Index) = S
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact cxOn_const _
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hv : SpatialContDiffOn n (fun (_ : T) (x : R3) => x 2) (s ×ˢ Set.univ) :=
      cxOn_space fun _ _ _ => (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt
    refine (SpatialContDiffOn.smul ?_ ((hf (w.quad.pt i)).comp hv
      (fun _ hx => ⟨hx.1, Set.mem_univ _⟩))).add ih
    exact cxOn_space fun _ _ _ => ((w.contDiff_kernel i).comp hor.contDiff).contDiffAt

theorem lowpass_contDiff (w : Weight) {n : ℕ∞ω}
    (hf : ∀ X, ContDiff ℝ n (fun z => f (put X z))) :
    ContDiff ℝ n (lowpass w f) :=
  (lowpass_cxOn (T := ℝ) w (s := Set.univ) (f := fun _ => f) (fun X =>
    cxOn_space fun _ _ _ => (hf X).contDiffAt)).contDiff (Set.mem_univ 0)

theorem per_wave {D : ℕ} (L : ℝ) (i : Fin D → ℤ) (φ : ℝ) :
    IsPer L (wave (perFreq L i) φ) := by
  intro j x
  simpa [perChar, wave, Real.cos_add, dot_eq_inner] using
    congrArg (fun c : ℂ => c.re * Real.cos φ - c.im * Real.sin φ)
      (isPer_perChar L i j x)

theorem Low.hPer (hf : Low w f) {L : ℝ}
    (h : ∀ k ∈ w.low, ∃ i, k = perFreq L i) : HPer L f := by
  intro z j x
  rw [← hf.eq]
  simp only [lowpass, hor_put, put_2, project]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨i, rfl⟩ := h k hk
  rw [Weight.mode, Weight.mode, per_wave, per_wave]

theorem Gauge.Bounds.dJet (hf : (Vert w d q).Bounds f A)
    (hl : Low w f) (hs : ContDiff ℝ q f) (x : R3) :
    DJetAt q d f x ((10 * w.size) ^ q * A) := by
  induction q generalizing E A with
  | zero =>
    have h : ContDiff ℝ (↑(0 : ℕ)) (fun y => f (x + vertScale d y)) := hs.comp (by fun_prop)
    refine ⟨h.contDiffAt, ?_⟩
    simpa using hf.norm_le x
  | succ q ih =>
    have hd : Differentiable ℝ f := hs.differentiable (by simp)
    have hd' : fderiv ℝ (fun y => f (x + vertScale d y)) =
        (fun y => Spec.fderivD d f (x + vertScale d y)) := by
      funext y
      exact ((hd _).hasFDerivAt.comp y ((vertScale d).hasFDerivAt.const_add x)).fderiv
    have hu := ih (hf.fderivD hl hd) (hl.fderivD hd _) (contDiff_fderivD hs (by simp) d)
    rw [DJetAt, ← hd'] at hu
    refine (hu.of_fderiv ((hs.comp (by fun_prop)).contDiffAt)).weaken ?_

    rw [map_zero, add_zero, max_eq_right zero_le_one, one_mul]
    have hp : 1 ≤ (10 * w.size) ^ q * w.size :=
      one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) w.one_le_size))
        w.one_le_size
    exact (add_le_add_left
      ((hf.norm_le x).trans (le_mul_of_one_le_left hf.nonneg hp)) _).trans_eq (by ring)

/-! ### Characterization by vertical derivatives -/

section Deriv

variable {f' : R3 → E}

theorem vert_succ_deriv
    (hd : ∀ X z, HasDerivAt (fun t => f (put X t)) (f' (put X z)) z) :
    (Vert w d (q + 1)).Bounds f A ↔
      (Vert w d q).Bounds f A ∧ (Vert w d q).Bounds (fun x => d • f' x) A := by
  refine ⟨fun h => ⟨h.vert_le (Nat.le_succ _), h.vert_derivAt hd⟩,
    fun h => vert_succ.mpr ⟨h.1, fun y => ?_⟩⟩
  by_cases hy : y = 0
  · subst y
    unfold vdiff
    simp only [div_zero, zero_smul]
    exact (Vert w d q).zero.mono h.1.nonneg
  refine ((Vert w d q).ftc (g := fun t x => (d / y) • f (x + (t * y) • ez)) ?_
    (fun t _ => h.2.vert_shift ((t * y) • ez))).congr ?_
  · intro t _ x
    have hs : HasDerivAt (fun t => x 2 + t * y) y t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const y).const_add (x 2)
    have he := ((hd (hor x) _).scomp t hs).const_smul (d / y)
    simp only [Function.comp_def, put_add_right, put_hor, smul_smul, div_mul_cancel₀ _ hy] at he
    exact he
  · intro x
    simp [vdiff, smul_sub]

end Deriv

/-- Scaled vertical derivative. -/
def verticalRow (d : ℝ) (f : R3 → E) (i : ℕ) (z : ℝ) (X : R2) :=
  d ^ i • iteratedDeriv i (fun t => f (put X t)) z

@[simp]
lemma row_zero (d : ℝ) (f : R3 → E) (t : ℝ) :
    verticalRow d f 0 t = fun X => f (put X t) := by ext; simp [verticalRow]

def dropRow (d : ℝ) (f : R3 → E) (x : R3) := d • deriv (fun t => f (put (hor x) t)) (x 2)

lemma dropRow_put (X : R2) (t : ℝ) :
    dropRow d f (put X t) = d • deriv (fun z => f (put X z)) t := by simp [dropRow]

lemma row_succ (i t) :
    verticalRow d f (i + 1) t = verticalRow d (dropRow d f) i t := by
  ext
  simp only [verticalRow, iteratedDeriv_succ', pow_succ, dropRow_put,
    iteratedDeriv_fun_const_smul_field, smul_smul]

/-- Vertical gauge bound iff horizontal bounds at all heights on
scaled vertical derivatives through the given order. Pure vertical
differentiability suffices. -/
theorem vert_iter
    (hs : ∀ X, ContDiff ℝ q (fun t => f (put X t))) :
    (Vert w d q).Bounds f A ↔
      ∀ i ≤ q, ∀ z,
        (Hor w).Bounds (fun X => d ^ i • iteratedDeriv i (fun t => f (put X t)) z) A := by
  change _ ↔ ∀ i ≤ q, ∀ z, (Hor w).Bounds (verticalRow d f i z) A
  induction q generalizing f with
  | zero =>
    simp [vert_zero]
    rfl
  | succ q ih =>
    let g (x : R3) := deriv (fun t => f (put (hor x) t)) (x 2)
    have hd (X z) : HasDerivAt (fun t => f (put X t)) (g (put X z)) z := by
      simp only [g, hor_put, put_2]
      exact ((hs X).differentiable (by simp) z).hasDerivAt
    have hc X : ContDiff ℝ q (fun z => g (put X z)) := by
      simp only [g, hor_put, put_2]
      exact ((hs X).fderiv_right (by simp)).clm_apply contDiff_const
    have hv : ∀ X, ContDiff ℝ q (fun z => dropRow d f (put X z)) :=
      fun X => contDiff_const.smul (hc X)

    rw [vert_succ_deriv hd,
      show (fun x => d • g x) = dropRow d f from rfl,
      ih (fun X => (hs X).of_le (by simp)), ih hv]
    constructor
    · intro h i hi z
      cases i with
      | zero => exact h.1 _ (Nat.zero_le _) _
      | succ i => rw [row_succ]; exact h.2 i (by omega) _
    · exact fun h => ⟨fun i hi => h i (by omega),
        fun i hi z => by rw [← row_succ]; exact h _ (by omega) z⟩

lemma Channel.probe_row (c : Channel w) {z : ℝ}
    (hf : ∀ X, ContDiffAt ℝ q (fun t => f (put X t)) z) (d : ℝ) :
    c.probe (verticalRow d f q z) = d ^ q • iteratedDeriv q (fun t => c.probe (slice f t)) z := by
  obtain ⟨I, _, y, a, -, he⟩ := c.formula
  simp only [he, slice, verticalRow]
  rw [iteratedDeriv_fun_sum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_fun_const_smul_field, smul_comm]
  · exact fun i _ => contDiffAt_const.smul (hf _)

/-! ### Weakening and clipping -/

/-- `v` is obtained by clipping `w`. -/
structure Clip (w v : Weight) : Prop where
  le : v.cap ≤ w.cap
  cost (k : R2) : v.cost k = min (w.cost k) v.cap

theorem Weight.clip (w : Weight) (c : ℝ) (hc : 0 ≤ c) (hle : c ≤ w.cap) :
    ∃ v, Clip w v ∧ v.cap = c := by
  have e : (w.truncate hc).cap = c := min_eq_right hle
  exact ⟨_, ⟨min_le_left .., fun k => by rw [e]; rfl⟩, e⟩

section
variable {f : R2 → E}

theorem Clip.mem {k : R2} (h : Clip w v) (hk : k ∈ v.low) :
    k ∈ w.low ∧ v.cost k = w.cost k := by
  obtain ⟨e, hl⟩ := v.paid hk rfl ((h.cost k).trans (min_comm ..))
  exact ⟨w.mem_low.mpr (hl.trans_le h.le), e⟩

theorem Clip.size (h : Clip w v) : v.size ≤ w.size := by
  have hs : v.low ⊆ w.low := fun _ hk => (h.mem hk).1
  unfold Weight.size
  gcongr

theorem Gauge.Bounds.hor_weaken (hf : (Hor w).Bounds f A)
    (hc : v.cap ≤ w.cap) (hk : ∀ k, v.cost k ≤ w.cost k) : (Hor v).Bounds f A :=
  SheetBound.weaken hf hc hk

end

theorem Gauge.Bounds.vert_weaken (hf : (Vert w d q).Bounds f A)
    (hc : v.cap ≤ w.cap) (hk : ∀ k, v.cost k ≤ w.cost k) : (Vert v d q).Bounds f A := by
  induction q generalizing f with
  | zero => exact vert_zero.mpr fun z => (hf.vert_slice z).hor_weaken hc hk
  | succ q ih =>
    rw [vert_succ] at hf ⊢
    exact ⟨ih hf.1, fun h => ih (hf.2 h)⟩

theorem Gauge.Bounds.vert_clip (hf : (Vert w d q).Bounds f A) (h : Clip w v) :
    (Vert v d q).Bounds f A :=
  hf.vert_weaken h.le (fun k => (h.cost k).trans_le (min_le_left ..))

/-! ### Local approximation; channel estimates -/

theorem jet_vertical (hd : 0 < d) {X : R2} {z : ℝ} (hf : DJetAt q d f (put X z) A) :
    JetBoundAt q 1 d (fun t => f (put X t)) z A := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (d⁻¹ • ez)
  have hn : ‖L‖ * d ≤ 1 := by
    simp [L, norm_smul, abs_of_pos hd, hd.ne']
  have he (t : ℝ) : put X 0 + vertScale d (L t) = put X t := by
    change put X 0 + vertScale d (t • d⁻¹ • ez) = _
    rw [map_smul, map_smul, vertScale_ez, inv_smul_smul₀ hd.ne', ← put_add_right, zero_add]
  rw [← he] at hf
  simpa only [he] using hf.center.precomp L hn

private lemma row_weight (hd : 0 < d) (g : ℝ → E) (z : ℝ) (i : ℕ) :
    jetWeight 1 d i * ‖iteratedFDeriv ℝ i g z‖ = ‖d ^ i • iteratedDeriv i g z‖ / i.factorial := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    jetWeight, max_eq_right hd.le, max_self, Real.rpow_one, div_mul_eq_mul_div]

theorem row_term (hd : 0 < d) {g : ℝ → E} {z : ℝ} (hf : JetBoundAt q 1 d g z A)
    {i} (hi : i ≤ q) :
    ‖d ^ i • iteratedDeriv i g z‖ ≤ q.factorial * A := by
  have h := hf.term hi
  rw [row_weight hd, div_le_iff₀' (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hf.nonneg)

theorem jet_vertical_term (hd : 0 < d) {X : R2} {z : ℝ} (hf : DJetAt q d f (put X z) A)
    {i : ℕ} (hi : i ≤ q) :
    ‖d ^ i • iteratedDeriv i (fun t => f (put X t)) z‖ ≤ q.factorial * A :=
  row_term hd (jet_vertical hd hf) hi

theorem vertical_contDiff (hf : ContDiff ℝ q f) (X : R2) :
    ContDiff ℝ q (fun t => f (put X t)) :=
  hf.comp (contDiff_put.comp (contDiff_const.prodMk contDiff_id))

/-- Gauge bound on all of space using tiny errors (of which only the
vertical jet control is used); approximant may change with the height. -/
theorem vert_approx (hd : 0 < d) (hf : ContDiff ℝ q f)
    (ha : ∀ z : ℝ, ∃ g, ContDiff ℝ q g ∧ (Vert w d q).Bounds g A ∧ ∀ X : R2,
      DJetAt q d (fun x => f x - g x) (put X z) (B * Real.exp (-w.cap))) :
    (Vert w d q).Bounds f (A + q.factorial * B) := by
  rw [vert_iter (vertical_contDiff hf)]
  intro i hi z
  obtain ⟨g, hg, hb, he⟩ := ha z
  have hdg := ((vert_iter (vertical_contDiff hg)).mp hb) i hi z
  have tiny : Atom w (q.factorial * B)
      (fun X => d ^ i • iteratedDeriv i (fun t => f (put X t) - g (put X t)) z) :=
    .tiny fun X => (jet_vertical_term hd (he X) hi).trans_eq (mul_assoc ..).symm
  refine (hdg.add tiny.bounds).congr fun X => ?_
  have hij : (i : WithTop ℕ∞) ≤ q := by exact_mod_cast hi
  rw [iteratedDeriv_fun_sub ((vertical_contDiff hf X).of_le hij).contDiffAt
    ((vertical_contDiff hg X).of_le hij).contDiffAt, smul_sub, add_sub_cancel]

/-- Reading any projection channel, with its frequency discount. -/
theorem Channel.high (c : Channel w) (hf : (Vert w d q).Bounds f A) (hd : 0 < d)
    (hs : ∀ X, ContDiff ℝ q (fun t => f (put X t))) (z : ℝ) :
    JetBoundAt q 1 d (fun t => c.probe (slice f t)) z
      (((q : ℝ) + 1) * A * Real.exp (-c.cost)) := by
  let B := A * Real.exp (-c.cost)
  refine (jetAt_of_terms ?_ (fun _ => B) ?_).weaken ?_
  · obtain ⟨I, _, y, a, -, he⟩ := c.formula
    simp only [he, slice]
    exact (ContDiff.sum (fun _ _ => contDiff_const.smul (hs _))).contDiffAt
  · intro i hi
    rw [row_weight hd]
    refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos i)).trans ?_
    have hij : (i : WithTop ℕ∞) ≤ q := by exact_mod_cast hi
    rw [← c.probe_row (fun X => ((hs X).of_le hij).contDiffAt)]
    exact c.charge (((vert_iter hs).mp hf) i hi z)
  · simp [B, mul_assoc]

end VorticityPreparation.VortexLayer.Spec

end

end OAI.MathematicalPhysics.NavierStokes
