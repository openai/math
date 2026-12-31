module

public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcProof.SpectralCutoff
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Vector
public import OAI.Analysis.AsymptoticField.Param

import OAI.Analysis.AsymptoticField.MovingDomain.ArcProof.ChebyshevReconstruction
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import OAI.Analysis.AsymptoticField.FrequencyBand

/-!
# Pricing modes

Modes on a standard slit ellipse, multiplied by a capped exponential
weight. Two levels of prices; basic estimates and relationship
with Pilot fares; product estimates; weighted mode profiles.

For the shift estimates we care not just about the norm, but also about the
ordered size of the factors `step` connecting adjacent weights. The cap is
implemented by adding a constant to the reciprocal weight; like the exponential,
the constant satisfies a discrete super-solution inequality, admitting the same
sharp step bound (`step_sum`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function MovingDomain
open scoped FastCol

variable [Scale]

/-! ## Capped Chebyshev weights -/

section

open ArcProof

/-- An ellipse and a cap (at least one). -/
structure Cap where
  a : ℝ
  r : ℝ
  ellipse : Ellipse a r
  limit : ℝ
  limit_ge : 1 ≤ limit

namespace Cap
variable (p : Cap)

omit [Scale] in
lemma limit_pos : 0 < p.limit := zero_lt_one.trans_le p.limit_ge

lemma a_pos : 0 < fixed p.a := fixed_pos_iff.mpr p.ellipse.apos

/-- Add an exponential tail cutoff to the reciprocal weight. -/
def denominator (k : 𝓡) := damp p.r k + cpowN (-Real.log p.limit)

/-- Capped exponential. -/
def weight (k : 𝓡) := (p.denominator k)⁻¹

lemma r_pos : 0 < fixed p.r := fixed_pos_iff.mpr p.ellipse.rpos

private lemma ok (k) : ExpOK (-fixed p.r * |k|) :=
  damp_ok p.ellipse.rpos k

lemma thin (k) : ‖damp p.r k‖ ≤ 1 :=
  norm_cexp_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.r_pos.le) (abs_nonneg _))

lemma denominator_pos (k) : 0 < p.denominator k :=
  add_pos_of_nonneg_of_pos (cexp_nonneg _) (cpowN_pos _)

lemma weight_pos (k) : 0 < p.weight k := inv_pos.mpr (p.denominator_pos k)

lemma weight_ni : NearlyInternal p.weight :=
  ((ni_damp p.ellipse.rpos).add (NearlyInternalOn.const _)).inv fun k _ => (p.denominator_pos k).ne'

lemma norm_weight (k) :
    ‖p.weight k‖ = (max ‖damp p.r k‖ p.limit⁻¹)⁻¹ := by
  rw [weight, norm_inv, denominator, damp, norm_add_of_nonneg (cexp_nonneg _) (cpowN_pos _).le,
    norm_cpowN, Real.exp_neg, Real.exp_log p.limit_pos]

lemma limit_cost (k) : ‖p.weight k‖ ≤ p.limit := by
  rw [p.norm_weight]
  trop [p.limit_pos]

lemma floor_cost (k) : 1 ≤ ‖p.weight k‖ := by
  rw [p.norm_weight]; trop [p.thin k, p.limit_ge]

lemma submultiplicative (k l) :
    ‖p.weight k‖ ≤ ‖p.weight l‖ * ‖p.weight (k - l)‖ := by
  have : ‖damp p.r l‖ * ‖damp p.r (k - l)‖ ≤ ‖damp p.r k‖ := by
    rw [← norm_mul, damp, damp, ← cexp_add (p.ok l) (p.ok (k - l)), ← mul_add]
    exact norm_cexp_mono (p.ok k) (mul_le_mul_of_nonpos_left
      (by simpa using abs_add_le l (k - l)) (neg_nonpos.mpr p.r_pos.le))
  simp only [norm_weight]
  trop [this, p.limit_ge, p.thin l, p.thin (k - l)]

lemma low {k : 𝓡} {N : ℝ} (h : |k| ≤ fixed N) : ‖p.weight k‖ ≤ 1 := by
  have h' := norm_cexp_mono (p.ok k) (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr p.r_pos.le))
  rw [← fixed_neg, ← fixed_mul, cexp_fixed, norm_fixed (Real.exp_pos _).ne', fixed_neg] at h'
  change 1 ≤ ‖damp p.r k‖ at h'
  rw [norm_weight]
  trop [h', p.limit_pos]

lemma envelope_high {k} (hk : 1 < ‖k‖) : damp p.r k = 0 := by
  apply damp_zero p.ellipse.rpos
  by_contra! h
  have h' := norm_mono (abs_nonneg k) h.le
  rw [norm_abs_eq_norm] at h'
  exact hk.not_ge (h'.trans Nnorm)

/-- The shift cost including the half-width factor. -/
def step (k l) := fixed p.a / 2 * (p.weight k / p.weight l)

lemma step_nonneg (k l) : 0 ≤ p.step k l :=
  mul_nonneg (half_pos p.a_pos).le (div_pos (p.weight_pos k) (p.weight_pos l)).le

private lemma envelope_step_nonneg {k} (hk : 0 ≤ k) :
    damp p.r (k - 1) + damp p.r (k + 1) ≤ damp p.r k * (2 * fixed (Real.cosh p.r)) := by
  rw [damp_step p.ellipse.rpos hk]
  have hm : damp p.r (k - 1) ≤ damp p.r k * fixed (Real.exp p.r) := by
    rw [damp, damp, ← cexp_fixed, ← cexp_add (p.ok k) (ExpOK.fixed _)]
    refine cexp_le_cexp ((p.ok k).add (ExpOK.fixed _)) ?_
    rw [abs_of_nonneg hk]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (k - 1)) p.r_pos.le]
  refine (add_le_add_left hm _).trans_eq ?_
  have ht : fixed (2 : ℝ) = 2 := map_ofNat fixedHom _
  rw [← mul_add, Real.cosh_eq, fixed_div, ht, fixed_add, mul_div_cancel₀ _ (by norm_num)]

private lemma envelope_step (k) :
    damp p.r (k - 1) + damp p.r (k + 1) ≤ damp p.r k * (2 * fixed (Real.cosh p.r)) := by
  rcases le_total 0 k with hk | hk
  · exact p.envelope_step_nonneg hk
  · have h := p.envelope_step_nonneg (neg_nonneg.mpr hk)
    rw [show -k + 1 = -(k - 1) by ring, show -k - 1 = -(k + 1) by ring, add_comm] at h
    simpa only [damp_neg] using h

private lemma denominator_step (k) :
    p.denominator (k - 1) + p.denominator (k + 1) ≤
      p.denominator k * (2 * fixed (Real.cosh p.r)) := by
  unfold denominator
  rw [add_add_add_comm, add_mul]
  refine add_le_add (p.envelope_step k) ?_
  rw [← mul_assoc, mul_two]
  exact le_mul_of_one_le_right (add_pos (cpowN_pos _) (cpowN_pos _)).le
    (by simpa using fixed_le.mpr (Real.one_le_cosh p.r))

section

omit [Scale]

/-- Actual radius reached by the ellipse. -/
def radius : ℝ := p.a * Real.cosh p.r

lemma radius_pos : 0 < p.radius := mul_pos p.ellipse.apos (Real.cosh_pos _)
lemma radius_lt : p.radius < 1 := p.ellipse.small

end

lemma radius_small : fixed p.radius ≤ 1 := by simpa using fixed_le.mpr p.radius_lt.le

/-- Combined shift cost is truly ≤ a cosh r (a standard real strictly below one). -/
lemma step_sum (k) :
    p.step k (k - 1) + p.step k (k + 1) ≤ fixed p.radius := by
  have h := (div_le_iff₀' (p.denominator_pos k)).mpr (p.denominator_step k)
  rw [step, step, ← mul_add, radius, fixed_mul]
  unfold weight
  rw [inv_div_inv, inv_div_inv, ← add_div]
  exact (mul_le_mul_of_nonneg_left h (half_pos p.a_pos).le).trans_eq (by ring)

lemma step_small (k) : p.step k (k - 1) ≤ 1 ∧ p.step k (k + 1) ≤ 1 := by
  have h := (p.step_sum k).trans p.radius_small
  exact ⟨(le_add_of_nonneg_right (p.step_nonneg ..)).trans h,
    (le_add_of_nonneg_left (p.step_nonneg ..)).trans h⟩

def reset {c : ℝ} (hc : 1 ≤ c) : Cap := { p with limit := c, limit_ge := hc }

lemma grow {c d : ℝ} (hc : 1 ≤ c) (hd : 1 ≤ d) (h : c ≤ d * p.limit) (k) :
    ‖(p.reset hc).weight k‖ ≤ d * ‖p.weight k‖ := by
  rw [norm_weight, norm_weight]
  change (max ‖damp p.r k‖ c⁻¹)⁻¹ ≤ _
  trop [p.limit_ge, hc, hd, h]

instance : Nonempty Cap :=
  let h := Real.cosh_pos 1
  ⟨⟨(1 / 2) / Real.cosh 1, 1, ⟨by positivity, by norm_num, by
    rw [div_mul_cancel₀ _ h.ne']; norm_num⟩, 1, le_rfl⟩⟩

end Cap

inductive Grade where
  | weak
  | strong

def Grade.toll : Grade → 𝓡 → ℝ
  | weak, _ => 1
  | strong, k => max 1 ‖k‖

lemma Grade.one_le (g : Grade) (k) : 1 ≤ g.toll k := by cases g <;> simp [toll]

lemma Grade.pos (g : Grade) (k) : 0 < g.toll k := zero_lt_one.trans_le (g.one_le k)

end

/-! ## Weighted modes and shift identities -/

section

open ArcProof

namespace Cap

variable (p : Cap)
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Weighted Chebyshev mode. -/
def mode (k : 𝓡) (f : 𝓡 → X) : X := p.weight k • cheb f p.a k

variable [ModelVectorSpace X X₀] {f g : 𝓡 → X}

lemma mode_ni {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    {S : Set Z} {f : Z → 𝓡 → X} (hf : NearlyInternalOn (uncurry f) (S ×ˢ slit))
    {k : Z → 𝓡} (hk : NearlyInternalOn k S) :
    NearlyInternalOn (fun z => p.mode (k z) (f z)) S :=
  (p.weight_ni.after hk).smul (NearlyInternalOn.intervalIntegral_const
    (((NearlyInternalOn.const _).mul (hk.liftLeft.mul NearlyInternalOn.id.snd).ccos).smul
      (hf.compRight ((NearlyInternalOn.const _).mul NearlyInternalOn.id.ccos)
        fun _ _ => p.ellipse.mem_slit _)))

lemma functional (k) : IsNIFunctional slit (p.mode (X := X) k) where
  congr h := by simp only [mode, cheb, cosCoef, fun θ => h (p.ellipse.mem_slit θ)]
  add hf hg := by
    simp only [mode, cheb, cosCoef, smul_add, intervalIntegral_add
      (p.ellipse.ni hf k) (p.ellipse.ni hg k)]
  smul h c := by
    simp only [mode, cheb, cosCoef, smul_comm _ c, intervalIntegral_smul (p.ellipse.ni h k)]
  ni h := p.mode_ni h (.const _)

lemma mode_norm (k) (hf : RegularOn f slit) {A : ℝ}
    (hb : ∀ s ∈ ellPane p.a, ‖f s‖ ≤ A) :
    ‖p.mode k f‖ ≤ ‖p.weight k‖ * A := by
  rw [mode, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa [cheb, cosCoef] using p.ellipse.norm_cheb_sub_core hf.ni (.const 0)
    (fun θ => by simpa using hb _ (p.ellipse.mem_pane θ)) k

lemma mode_clm {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    [FiniteDimensional 𝓡 X] (k) (L : X →L[𝓡] Y) (hf : RegularOn f slit) :
    p.mode k (fun s => L (f s)) = L (p.mode k f) := by
  simp only [mode, map_smul, p.ellipse.cheb_clm hf.ni]

omit [ModelVectorSpace X X₀] in
private lemma neighbor (k l) (f : 𝓡 → X) :
    p.step k l • p.mode l f =
      (fixed p.a / 2 * p.weight k) • cheb f p.a l := by
  rw [step, mode, smul_smul, mul_assoc, div_mul_cancel₀ _ (p.weight_pos _).ne']

/-- The Chebyshev shift: multiplication by time. -/
lemma mode_shift (k) (hf : RegularOn f slit) :
    p.mode k (fun s => s • f s) =
      p.step k (k - 1) • p.mode (k - 1) f + p.step k (k + 1) • p.mode (k + 1) f := by
  have a := p.ellipse.ni hf.ni
  rw [neighbor, neighbor, ← smul_add]
  unfold mode cheb cosCoef
  rw [← intervalIntegral_add (a _) (a _), ← intervalIntegral_smul ((a _).add (a _)),
    ← intervalIntegral_smul (p.ellipse.ni (RegularOn.id.smul hf).ni k)]
  refine intervalIntegral_congr fun θ _ => ?_
  rw [smul_smul, smul_smul, ← add_smul, smul_smul]
  congr 1
  rw [sub_mul, add_mul, one_mul, ccos_add, ccos_sub]
  ring

/-- Differentiation in time.
To prove, integrate by parts (the boundary term vanishes
because of the whole-number frequency). -/
lemma mode_slope {k} (hk : k ∈ cInt) (hf : RegularOn f slit) (hg : RegularOn g slit)
    (hd : ∀ s ∈ slit, HasDerivAt f (g s) s) :
    k • p.mode k f =
      p.step k (k - 1) • p.mode (k - 1) g - p.step k (k + 1) • p.mode (k + 1) g := by
  let c := p.weight k * P⁻¹
  have hi : NearlyInternalOn (fun θ => (c * csin (k * θ)) • f (fixed p.a * ccos θ)) (uIcc 0 P) :=
    (((RegularOn.const _).mul (((RegularOn.const _).mul RegularOn.id).csin)).smul
      (hf.comp ((RegularOn.const _).mul regular_ccos) (fun _ _ => p.ellipse.mem_slit _))).ni.mono
        (subset_univ _)
  have a := p.ellipse.ni hf.ni k
  have b := p.ellipse.ni hg.ni
  rw [neighbor, neighbor, ← smul_sub]
  unfold mode cheb cosCoef
  rw [smul_smul, ← intervalIntegral_sub (b _) (b _), ← intervalIntegral_smul a,
    ← intervalIntegral_smul ((b _).sub (b _)), ← sub_eq_zero,
    ← intervalIntegral_sub ((NearlyInternalOn.const _).smul a)
      ((NearlyInternalOn.const _).smul ((b _).sub (b _))),
    intervalIntegral_eq_sub hi]
  · have : csin (k * P) = 0 := by rw [mul_comm, csin, wave_two_pi_mul hk, cim_one]
    simp [this]
  · intro θ _
    have hw : HasDerivAt (fun θ => fixed p.a * ccos θ) (fixed p.a * -csin θ) θ :=
      (hasDerivAt_ccos θ).const_mul _
    convert! ((((hasDerivAt_csin _).comp θ ((hasDerivAt_id' _).const_mul k)).const_mul c).smul
      ((hd _ (p.ellipse.mem_slit θ)).scomp θ hw)).hasDerivWithinAt using 1
    simp only [← sub_smul, smul_smul, comp_apply]
    rw [sub_eq_neg_add, ← neg_smul, sub_mul, add_mul, one_mul, ccos_add, ccos_sub]
    unfold c
    congr 2 <;> ring

end Cap

end

/-!
## Prices on a slit

Two levels: plain (weak) bound on weighted modes and a
strong price with an additional frequency factor.
-/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Bound on weighted modes, with extra decay in grade `.strong`. -/
structure Price (p : Cap) (d : Grade) (f : 𝓡 → X) (A : ℝ) : Prop where
  reg : RegularOn f slit
  bound : ∀ k ∈ cInt, d.toll k * ‖p.mode k f‖ ≤ A

variable {p : Cap} {d : Grade} {A B : ℝ} {f g : 𝓡 → X}

namespace Price

lemma mono (hf : Price p d f A) (ha : A ≤ B) : Price p d f B :=
  ⟨hf.reg, fun k hk => (hf.bound k hk).trans ha⟩

lemma cost (hf : Price p d f A) {k} (hk : k ∈ cInt) : ‖p.mode k f‖ ≤ A :=
  (le_mul_of_one_le_left (norm_nonneg _) (d.one_le _)).trans (hf.bound k hk)

lemma nonneg (hf : Price p d f A) : 0 ≤ A :=
  (norm_nonneg _).trans (hf.cost (zero_mem _))

lemma of_cost (hf : RegularOn f slit) (hb : ∀ k ∈ cInt, ‖p.mode k f‖ ≤ A) :
    Price p .weak f A :=
  ⟨hf, fun k hk => (one_mul _).trans_le (hb k hk)⟩

lemma weak (hf : Price p d f A) : Price p .weak f A :=
  of_cost hf.reg fun _ => hf.cost

lemma any (hf : Price p .strong f A) (d : Grade) : Price p d f A := by
  cases d
  · exact hf.weak
  · exact hf

lemma grow {c e} (hf : Price p d f A) (hc : 1 ≤ c) (he : 1 ≤ e) (h : c ≤ e * p.limit) :
    Price (p.reset hc) d f (e * A) := by
  refine ⟨hf.reg, fun k hk => ?_⟩
  have := hf.bound k hk
  rw [Cap.mode, norm_smul] at this
  rw [Cap.mode, norm_smul]
  change _ * (_ * ‖cheb f p.a k‖) ≤ _
  trop [d.pos k, hf.nonneg, he, p.grow hc he h k, this]

end Price

variable [ModelVectorSpace X X₀]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma Lin.mode [FiniteDimensional 𝓡 X] {L : X → Y} (h : Lin L) (p : Cap) (k)
    (hf : RegularOn f slit) : p.mode k (fun s => L (f s)) = L (p.mode k f) :=
  p.mode_clm k h.clm hf

lemma Lin.price [FiniteDimensional 𝓡 X] {L : X → Y} (h : Lin L)
    (hf : Price p d f A) : Price p d (fun s => L (f s)) A := by
  refine ⟨hf.reg.clm h.clm, fun k hk => ?_⟩
  rw [h.mode p k hf.reg]
  exact (mul_le_mul_of_nonneg_left (h.bound _) (d.pos _).le).trans (hf.bound k hk)

namespace Price

lemma congr (hf : Price p d f A) (he : EqOn g f slit) : Price p d g A :=
  ⟨hf.reg.congr he, fun k hk => by rw [(p.functional _).congr he]; exact hf.bound k hk⟩

lemma add (hf : Price p d f A) (hg : Price p d g B) :
    Price p d (fun s => f s + g s) (max A B) := by
  refine ⟨hf.reg.add hg.reg, fun k hk => ?_⟩
  rw [(p.functional k).add hf.reg.ni hg.reg.ni]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  trop [d.pos k, hf.nonneg, hg.nonneg, hf.bound k hk, hg.bound k hk]

lemma scale (hf : Price p d f A) (c : 𝓡) :
    Price p d (fun s => c • f s) (‖c‖ * A) := by
  refine ⟨(RegularOn.const _).smul hf.reg, fun k hk => ?_⟩
  rw [(p.functional k).smul hf.reg.ni, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.bound k hk) (norm_nonneg _)

lemma neg (hf : Price p d f A) : Price p d (fun s => -f s) A := by
  simpa using hf.scale (-1)

lemma sub (hf : Price p d f A) (hg : Price p d g B) :
    Price p d (fun s => f s - g s) (max A B) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma weak_local (hf : RegularOn f slit) (hb : ∀ s ∈ ellPane p.a, ‖f s‖ ≤ A) :
    Price p .weak f (p.limit * A) :=
  of_cost hf fun k _ => (p.mode_norm k hf hb).trans
    (mul_le_mul_of_nonneg_right (p.limit_cost _)
      ((norm_nonneg _).trans (hb _ (p.ellipse.mem_pane 0))))

lemma strong_local (hf : RegularOn f slit) (hb : ∀ s ∈ ellPane p.a, ‖f s‖ ≤ A)
    (hg : Price p d g A) (hd : ∀ s ∈ slit, HasDerivAt f (g s) s) :
    Price p .strong f A := by
  refine ⟨hf, fun k hk => ?_⟩
  rcases lt_or_ge ‖k‖ 1 with h | h
  · have hw : ‖p.weight k‖ ≤ 1 := by
      apply p.low (N := 1)
      rw [fixed_one]
      by_contra! hn
      apply h.not_ge
      simpa using norm_le_norm_of_abs_le_abs (show |(1 : 𝓡)| ≤ |k| by simpa using hn.le)
    rw [Grade.toll, max_eq_left h.le, one_mul]
    exact (p.mode_norm _ hf hb).trans
      (mul_le_of_le_one_left hg.nonneg hw)
  · rw [Grade.toll, max_eq_right h, ← norm_smul, p.mode_slope hk hf hg.reg hd]
    have hn l (hl : p.step k l ≤ 1) : ‖p.step k l‖ ≤ 1 := by
      simpa using norm_mono (p.step_nonneg ..) hl
    have : IsUltrametricDist X := ModelVectorSpace.ultraDist
    trop [hg.nonneg, hg.cost (sub_mem hk (one_mem _)), hg.cost (add_mem hk (one_mem _)),
      hn _ (p.step_small k).1, hn _ (p.step_small k).2]

lemma zero (p : Cap) (d) : Price p d (fun _ => (0 : X)) 0 :=
  ⟨.const _, fun k _ => by simp [(p.functional k).zero]⟩

lemma const (p : Cap) (d) (x : X) : Price p d (fun _ => x) ‖x‖ :=
  (strong_local (.const _) (fun _ _ => le_rfl) ((zero p .weak).mono (norm_nonneg x))
    (fun s _ => hasDerivAt_const s x)).any d

lemma time (p : Cap) (d) : Price p d (fun s => s) 1 :=
  (strong_local .id (fun _ h => norm_le_of_slit (p.ellipse.sub h))
    ((const p .weak 1).mono (by simp))
    (fun s _ => hasDerivAt_id' s)).any d

variable [FiniteDimensional 𝓡 X]

lemma of_fare (h : Fare f A) (p : Cap) (d) : Price p d f A := by
  apply any
  refine ⟨h.reg_slit, fun k hk => ?_⟩
  have hb : ‖cheb f p.a k‖ ≤ A * ‖ArcProof.damp p.r k‖ := h.cheb p.ellipse hk
  rw [Grade.toll, Cap.mode, norm_smul, p.norm_weight]
  rcases le_or_gt ‖k‖ 1 with h' | h'
  · trop [h', hb, h.nonneg, p.limit_pos]
  · trop [hb, h.nonneg, p.limit_pos,
      show ‖ArcProof.damp p.r k‖ = 0 by rw [p.envelope_high h', norm_zero]]

open Filter Topology in
lemma fare (h : ∀ p, Price p d f A) : Fare f A := by
  obtain ⟨q⟩ : Nonempty Cap := inferInstance
  refine fare_iff.mpr ⟨(h q).nonneg, (h q).reg.ni, fun a r e k hk => ?_⟩
  let Z := ‖cexp (-fixed r * |k|)‖
  have ht : Tendsto (fun c : ℝ => A * max Z c⁻¹) atTop (𝓝 (A * Z)) := by
    have hz : 0 ≤ Z := norm_nonneg _
    simpa only [max_eq_left hz] using
      (tendsto_const_nhds (x := A)).mul ((tendsto_const_nhds (x := Z)).max tendsto_inv_atTop_zero)
  refine ge_of_tendsto ht ((eventually_ge_atTop 1).mono fun c hc => ?_)
  let p : Cap := ⟨a, r, e, c, hc⟩
  have h' := (h p).cost hk
  rw [Cap.mode, norm_smul, p.norm_weight] at h'
  exact (inv_mul_le_iff₀' (by have : 0 < p.limit := p.limit_pos; positivity)).mp h'

end Price

end

/-!
## Product estimate

We estimate mode k of a real-valued function on the circle (`circle`).
Splitting k as j + (k−j), the exponential weight is submultiplicative.
In a strong × weak product, the strong factor supplies useful decay like
1/‖j‖. In a strong × strong product, one of j or k−j pays for the
required ‖k‖ and the other supplies decay. (`toll_center`.)

In either case `norm_pcf_diag` says such decay is enough. There is no
logarithmic loss in this field. See `Price.mul`.

Then we extend to arbitrary bilinear operations.
-/

section

variable {p : Cap} {d : Grade} {A B : ℝ}

open ArcProof

private lemma circle {p : Cap} {f : 𝓡 → 𝓡} (hf : RegularOn f slit) {k} (hk : k ∈ cInt) :
    ‖p.mode k f‖ = ‖p.weight k‖ * ‖pcf P (profile f p.a) k‖ := by
  rw [Cap.mode, norm_smul, norm_profile hf.ni p.ellipse hk]

private lemma toll_center (d : Grade) (k j : 𝓡) :
    ∃ v ∈ ({0, k} : Finset 𝓡),
      d.toll k * max 1 ‖j - v‖ ≤ max 1 ‖j‖ * d.toll (k - j) := by
  cases d
  · exact ⟨0, by simp, by simp [Grade.toll]⟩
  · rcases le_total ‖j‖ ‖k - j‖ with h | h
    · refine ⟨0, by simp, ?_⟩
      simp only [Grade.toll]
      trop [h]
    · refine ⟨k, by simp, ?_⟩
      rw [norm_sub_rev j]
      simp only [Grade.toll]
      trop [h]

lemma Price.mul {f g : 𝓡 → 𝓡}
    (hf : Price p .strong f A) (hg : Price p d g B) :
    Price p d (fun x => f x * g x) (A * B) := by
  have ni := profile_ni hf.reg.ni p.ellipse
  have nj := profile_ni hg.reg.ni p.ellipse
  refine ⟨hf.reg.mul hg.reg, fun k hk => ?_⟩
  have pos := zero_lt_one.trans_le (p.floor_cost k)
  let F x y := profile g p.a x * profile f p.a y
  have diag x : profile (fun y => f y * g y) p.a x = F x x :=
    (map_mul _ _ _).trans (mul_comm ..)
  rw [circle (hf.reg.mul hg.reg) hk, ← mul_assoc,
    ← le_div_iff₀' (mul_pos (d.pos k) pos), funext diag]
  have n : NearlyInternal (uncurry F) :=
    (nj.after NearlyInternalOn.id.fst).mul (ni.after NearlyInternalOn.id.snd)
  have hp x : Periodic (F x) P := fun y => congrArg (_ * ·) (profile_period y)
  refine norm_pcf_diag n hp Ppos {0, k} fun j hj => ?_
  let z := pcf P (profile f p.a) j
  have e x : pcf P (F x) j = z * profile g p.a x :=
    (pcf_cmul _ (short ni) j).trans (mul_comm ..)
  rw [funext e, pcf_cmul _ (short nj)]
  obtain ⟨v, hv, sl⟩ := toll_center d k j
  refine ⟨v, hv, ?_⟩
  have a := hf.bound j hj
  have b := hg.bound _ (sub_mem hk hj)
  rw [Grade.toll, circle hf.reg hj] at a
  rw [circle hg.reg (sub_mem hk hj)] at b
  dsimp only [z]
  trop [a, b, sl, pos, hf.nonneg, hg.nonneg, d.pos k, d.pos (k - j), p.submultiplicative k j]

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z]

lemma Price.of_lin {f : 𝓡 → X} (hf : RegularOn f slit)
    (h : ∀ (L : X → 𝓡), Lin L → Price p d (fun s => L (f s)) A) :
    Price p d f A := by
  refine ⟨hf, fun k hk => ?_⟩
  obtain ⟨L, -, hl, he⟩ := ModelVectorSpace.dc_norming (p.mode k f)
  rw [← he, ← p.mode_clm _ L hf]
  exact (h _ (Lin.of_clm hl)).bound k hk

lemma Price.smul {f : 𝓡 → 𝓡} {g : 𝓡 → X}
    (hf : Price p .strong f A) (hg : Price p d g B) :
    Price p d (fun s => f s • g s) (A * B) :=
  .of_lin (hf.reg.smul hg.reg) fun L hl => by
    simp only [hl.smul]
    exact hf.mul (hl.price hg)

lemma Bi.price {b : X → Y → Z} (h : Bi b) {f g}
    (hf : Price p .strong f A) (hg : Price p d g B) :
    Price p d (fun s => b (f s) (g s)) (A * B) :=
  resolve_moving (f := f) (F := fun s x => b x (g s))
    (fun w => Price p d w (A * B))
    (fun _ => ⟨fun _ _ => h.add_left .., fun _ _ => h.smul_left ..⟩)
    (fun _ _ h₁ h₂ => (h₁.add h₂).mono (max_le le_rfl le_rfl))
    (fun _ hx _ hl => ((Lin.of_clm hl).price hf).smul ((h.fix hx).price hg))

end

/-! ## Weighted mode profiles -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

namespace Cap

variable (p : Cap)

/-- View a weighted mode as a function of space or parameters. -/
def profile (f : 𝓡 → X → Y) (k : 𝓡) (x : X) : Y :=
  p.mode k (f · x)

variable {f : 𝓡 → X → Y}

lemma profile_ni (hf : RegularOn (uncurry f) (slit ×ˢ univ)) :
    NearlyInternal (uncurry (p.profile f)) :=
  p.mode_ni (hf.ni.swapPair.compLeft NearlyInternalOn.id.snd
    (fun _ _ => trivial)) NearlyInternalOn.id.fst

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

lemma profile_regular (hf : RegularOn (uncurry f) (slit ×ˢ univ)) (k) :
    Regular (p.profile f k) :=
  ((p.functional k).regularOn_joint_open isOpen_univ hf.swapPair).1

lemma profile_cds (hf : RegularOn (uncurry f) (slit ×ˢ univ)) (k) (vs x) :
    cds univ vs (p.profile f k) x = p.mode k (fun s => cds univ vs (f s) x) :=
  ((p.functional k).regularOn_joint_open isOpen_univ hf.swapPair).2 x trivial vs

lemma profile_dirDerivWithin (hf : RegularOn (uncurry f) (slit ×ˢ univ)) (k) (v x) :
    dirDerivWithin univ v (p.profile f k) x = p.mode k (fun s => dirDerivWithin univ v (f s) x) :=
  p.profile_cds hf k [v] x

end Cap

lemma Price.chord [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] {p : Cap} {d : Grade}
    {f : 𝓡 → X → Y} (hf : RegularOn (uncurry f) (slit ×ˢ univ))
    {x y} {A} (hb : ∀ t ∈ Icc (0 : 𝓡) 1,
      Price p d (fun s => dirDerivWithin univ (y - x) (f s) (x + t • (y - x))) A) :
    Price p d (fun s => f s y - f s x) A := by
  have hr z : RegularOn (f · z) slit := hf.holdRight trivial
  refine ⟨(hr y).sub (hr x), fun k hk => ?_⟩
  rw [(p.functional _).sub (hr y).ni (hr x).ni, ← le_div_iff₀' (d.pos k)]
  refine (p.profile_regular hf k).step_to_univ (fun t ht => ?_)
  rw [p.profile_dirDerivWithin hf, le_div_iff₀' (d.pos k)]
  exact (hb t ht).bound k hk

variable [ModelVectorSpace X X₀]

lemma Cap.tube {f : 𝓡 → X → Y} (p : Cap) (hf : RegularOn (uncurry f) (slit ×ˢ univ)) (r : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ s ∈ ellPane p.a, ∀ x, ‖x‖ ≤ r → ‖f s x‖ ≤ B :=
  kSet_Icc.tube_bound (hf.ni.mono (prod_mono_left p.ellipse.sub)) r

lemma Price.finite {f : 𝓡 → X → Y} (hf : RegularOn (uncurry f) (slit ×ˢ univ))
    (p : Cap) (r : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ x, ‖x‖ ≤ r → Price p .strong (f · x) B := by
  let g s x := dirDerivWithin univ 1 (f · x) s
  have hg : RegularOn (uncurry g) (slit ×ˢ univ) :=
    hf.sliceCds_left_prod isOpen_slit [1]
  obtain ⟨B, hb, h⟩ := p.tube hf r
  obtain ⟨C, -, k⟩ := p.tube hg r
  refine ⟨max B (p.limit * C), le_max_of_le_left hb, fun x hx => ?_⟩
  have hr : RegularOn (f · x) slit := hf.holdRight trivial
  have hs : RegularOn (g · x) slit := hg.holdRight trivial
  refine strong_local hr (fun s hs => le_max_of_le_left (h s hs x hx))
    ((weak_local hs (fun s ht => k s ht x hx)).mono (le_max_right ..)) ?_
  intro s hs
  rw [show g s x = _ from dirDerivWithin_one .., derivWithin_univ]
  exact (hr.regAt (isOpen_slit.mem_nhds hs)).diff.hasDerivAt

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
