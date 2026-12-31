module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Radial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.ODE.Gronwall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Gas ray calculus for linear response

Auxiliary to V.C6. We will use two forms of the linear gas equation:

* Global meaning across each radial chart, in signed (y,z) variables.
  Here y denotes radial variable in that chart (so, x when in E). The
  reduced variables are radial y and signed angular momentum z, relative to
  ray covector normalized by ray slot (-1). We distinguish the two signs of z
  to keep horizon tails smooth, and need the equation only when signed energy
  `e` (also relative to z) is in a fixed positive band.
* ODEs in branch/turn variables locally.

We give change of variables for unknowns, equations, and moments.
Also a domain-of-dependence lemma (`uniqueI`, `uniqueE`) for verifying
the global solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Radial
open scoped ContDiff FastInstances

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω}

/-! ### A form of linear ODE uniqueness in either direction -/

private lemma zero_go {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} {L : ℝ → E →L[ℝ] E}
    (hl : ContinuousOn L (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (L x (f x)) x)
    (ha : f a = 0) : f b = 0 := by
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hl
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    ha (K := c) (fun x hx => (L x).le_of_opNorm_le (hc x (Ico_subset_Icc_self hx)) _)
    b (right_mem_Icc.mpr hab)

lemma zero_flow {a b : ℝ} {f : ℝ → E} {L : ℝ → E →L[ℝ] E}
    (hl : ContinuousOn L (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (L x (f x)) x)
    (ha : f a = 0) : f b = 0 := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at hl hd; exact zero_go h hl hd ha
  rw [uIcc_of_ge h] at hl hd
  have hm : MapsTo Neg.neg (Icc (-a) (-b)) (Icc b a) := fun _ hx =>
    ⟨le_neg.mpr hx.2, neg_le.mpr hx.1⟩
  have H : f (- -b) = 0 := by
    apply zero_go (neg_le_neg h) (f := fun x => f (-x))
      (L := fun x => -L (-x)) ((hl.comp continuous_neg.continuousOn hm).neg)
    · intro x hx
      simpa [Function.comp_def] using (hd _ (hm hx)).scomp x (hasDerivAt_neg' x)
    · simpa
  simpa using H

namespace Ray
open scoped RealArith

def band := Icc (1.5 : ℝ) 2100
def core := Icc (1.7 : ℝ) 2000

lemma core_band : core ⊆ band := Icc_subset_Icc (by norm_num) (by norm_num)

variable {q z e : ℝ}

lemma band_pos (he : e ∈ band) : 0 < e := lt_of_lt_of_le (by norm_num) he.1
lemma band_disc (he : e ∈ band) (hq : -1 < q) : 0 < e^2 + 2*q := by
  linarith only [hq, pow_le_pow_left₀ (by norm_num) he.1 2]

def Live (q z : ℝ) : Prop := energy q z ∈ band

lemma Live.ne (hz : Live q z) : z ≠ 0 := by
  have h := band_pos hz
  rintro rfl; simp [energy] at h

lemma Live.opp (hz : Live q z) : ¬Live q (-z) := by
  intro h; have h' := band_pos h; rw [energy_neg] at h'
  exact (neg_pos.mp h').not_ge (band_pos hz).le

lemma Live.pos (hz : Live q z) (hq : q ≤ 0) : 0 < z := by
  rcases hz.ne.lt_or_gt with h|h
  · have h' := energy_pos hq (neg_pos.mpr h)
    rw [energy_neg] at h'
    exact False.elim ((neg_pos.mp h').not_ge (band_pos hz).le)
  · exact h

def speed (q z : ℝ) := z^2/2 + q

lemma speed_eq (q) (hz : z ≠ 0) : speed q z = z * (z - energy q z) := by
  rw [speed]; rarith [energy_mul q hz]

inductive Side
  | pass
  | tail
  deriving DecidableEq, Inhabited

open Side

def atZ : Side → ℝ → ℝ → ℝ
  | pass => plus
  | tail => minus

def sense (s : Side) : ℝ := if s = pass then 1 else -1
def side (q z : ℝ) : Side := if energy q z ≤ z then pass else tail

lemma atZ_side (q) (hz : z ≠ 0) : atZ (side q z) q (energy q z) = z := by
  rw [side]
  split
  · exact plus_energy hz ‹_›
  · exact minus_energy hz (le_of_not_ge ‹_›)

variable {s : Side}

lemma energy_atZ (hd : 0 < e^2 + 2*q) (h : atZ s q e ≠ 0) :
    energy q (atZ s q e) = e := by
  cases s
  · exact energy_plus' h hd.le
  · exact energy_minus' h hd.le

lemma side_atZ (hd : 0 < e^2 + 2*q) (h : atZ s q e ≠ 0) :
    side q (atZ s q e) = s := by
  rw [side, energy_atZ hd h]
  cases s <;> simp [atZ, plus, minus, (disc_pos hd), (disc_pos hd).le]

lemma speed_atZ (s) (hd : 0 < e^2 + 2*q) :
    speed q (atZ s q e) = sense s * atZ s q e * disc q e := by
  cases s <;> simp only [speed, atZ, plus, minus]
  · change _ = 1 * _ * _
    rarith [disc_sq hd.le]
  · change _ = -1 * _ * _
    rarith [disc_sq hd.le]

def factor (s : Side) (q e : ℝ) :=
  match s with
  | pass => plus q e * disc q e
  | tail => 2 * disc q e / plus q e

lemma factor_pos (s) (he : 0 < e) (hd : 0 < e^2 + 2*q) : 0 < factor s q e := by
  cases s
  · exact mul_pos (plus_pos _ he) (disc_pos hd)
  · exact div_pos (mul_pos zero_lt_two (disc_pos hd)) (plus_pos _ he)

lemma speed_factor (s) (he : 0 < e) (hd : 0 < e^2 + 2*q) :
    speed q (atZ s q e) = factor s q e * (if s = pass then 1 else q) := by
  rw [speed_atZ s hd]
  cases s
  · simp [sense, atZ, factor]
  · change -1 * minus q e * _ = (2 * disc q e / plus q e) * q
    rw [minus_eq he hd.le]
    ring

lemma factor_tail_zero (he : 0 < e) : factor tail 0 e = 1 := by
  change _ / plus 0 e = _
  rw [div_eq_one_iff_eq (plus_pos 0 he).ne', plus, disc,
    mul_zero, add_zero, Real.sqrt_sq he.le, two_mul]

section
variable {Q A : P → ℝ} {x : P}

lemma cd_atZ (s) (hq : ContDiffAt ℝ n Q x) (ha : ContDiffAt ℝ n A x)
    (hd : 0 < A x ^ 2 + 2*Q x) : ContDiffAt ℝ n (fun x => atZ s (Q x) (A x)) x := by
  cases s
  · exact contDiffAt_plus hq ha hd
  · exact contDiffAt_minus hq ha hd

lemma cd_factor (s) (hq : ContDiffAt ℝ n Q x) (ha : ContDiffAt ℝ n A x) (hp : 0 < A x)
    (hd : 0 < A x ^ 2 + 2*Q x) : ContDiffAt ℝ n (fun x => factor s (Q x) (A x)) x := by
  have h := contDiffAt_disc hq ha hd
  have h' := contDiffAt_plus hq ha hd
  cases s
  · exact h'.mul h
  · exact (contDiffAt_const.mul h).div h' (plus_pos _ hp).ne'

end

/-- Convert any branch-indexed family to signed-z values. -/
def fromBranch {α : Type} (q : ℝ) (f : Side → ℝ → α) (z : ℝ) : α :=
  f (side q z) (energy q z)

lemma fromBranch_atZ {α : Type} (f : Side → ℝ → α) (hd : 0 < e^2 + 2*q)
    (h : atZ s q e ≠ 0) : fromBranch q f (atZ s q e) = f s e := by
  rw [fromBranch, side_atZ hd h, energy_atZ hd h]

omit [NormedSpace ℝ P] in
lemma side_local {Q Z : P → ℝ} {x : P} (hq : ContinuousAt Q x) (hz : ContinuousAt Z x)
    (hn : Z x ≠ 0) (hd : 0 < energy (Q x) (Z x)^2 + 2*Q x) :
    ∀ᶠ y in 𝓝 x, side (Q y) (Z y) = side (Q x) (Z x) := by
  have he : ContinuousAt (fun y => energy (Q y) (Z y)) x :=
    (((hz.pow 2).div_const _).sub hq).div hz hn
  rcases lt_trichotomy (energy (Q x) (Z x)) (Z x) with h|h|h
  · filter_upwards [he.eventually_lt hz h] with y hy
    rw [side, side, ite_eq_left h.le, ite_eq_left hy.le]
  · rw [energy_sq _ hn, h, sub_self, sq, mul_zero] at hd
    exact False.elim ((lt_irrefl _ ) hd)
  · filter_upwards [hz.eventually_lt he h] with y hy
    rw [side, side, ite_eq_right h.not_ge, ite_eq_right hy.not_ge]

lemma cd_fromBranch {Q Z : P → ℝ} {f : Side → P → ℝ → E} {x : P}
    (hq : ContDiffAt ℝ n Q x) (hz : ContDiffAt ℝ n Z x)
    (hn : Z x ≠ 0) (hd : 0 < energy (Q x) (Z x)^2 + 2*Q x)
    (hf : ContDiffAt ℝ n (Function.uncurry (f (side (Q x) (Z x))))
      (x, energy (Q x) (Z x))) :
    ContDiffAt ℝ n (fun x => fromBranch (Q x) (fun s => f s x) (Z x)) x := by
  apply (hf.comp (f := fun x => (x, energy (Q x) (Z x))) x
    (contDiffAt_id.prodMk (contDiffAt_energy hq hz hn))).congr_of_eventuallyEq
  filter_upwards [side_local hq.continuousAt hz.continuousAt hn hd] with y hy
  rw [fromBranch, hy]
  rfl

/-! ### Transport field -/

def vector (Q : ℝ → ℝ) (y z : ℝ) : ℝ × ℝ := (speed (Q y) z, deriv Q y * z)

def sweep (Q : ℝ → ℝ) (f : ℝ × ℝ → E) (y z : ℝ) :=
  fderiv ℝ f (y,z) (vector Q y z)

variable {Q : ℝ → ℝ} {f : ℝ × ℝ → E} {y : ℝ}

lemma deriv_atZ (s) (hq : DifferentiableAt ℝ Q y) (hd : 0 < e^2 + 2*Q y) :
    HasDerivAt (fun x => atZ s (Q x) e)
      (sense s * deriv Q y / disc (Q y) e) y := by
  cases s
  · simpa [sense, atZ] using deriv_plus hq.hasDerivAt (hasDerivAt_const y e) hd
  · simpa [sense, atZ] using deriv_minus hq.hasDerivAt (hasDerivAt_const y e) hd

lemma branch_sweep (hq : DifferentiableAt ℝ Q y) (hd : 0 < e^2 + 2*Q y)
    (hf : DifferentiableAt ℝ f (y, atZ s (Q y) e)) :
    DifferentiableAt ℝ (fun x => f (x, atZ s (Q x) e)) y ∧
    speed (Q y) (atZ s (Q y) e) • deriv (fun x => f (x, atZ s (Q x) e)) y =
      sweep Q f y (atZ s (Q y) e) := by
  have h := hf.hasFDerivAt.comp_hasDerivAt (f := fun x => (x, atZ s (Q x) e)) y
    ((hasDerivAt_id' y).prodMk (deriv_atZ s hq hd))
  rw [Function.comp_def] at h
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv, ← map_smul, sweep]
  congr 1
  refine Prod.ext (mul_one _) ?_
  change speed _ _ * _ = _
  dsimp only [vector]
  rw [speed_atZ s hd, ← mul_div_assoc, div_eq_iff (disc_pos hd).ne']
  cases s <;> simp [sense] <;> ring

lemma fromBranch_sweep {g : Side → ℝ → ℝ → E}
    (hq : DifferentiableAt ℝ Q y) (hd : 0 < e^2 + 2*Q y)
    (hne : atZ s (Q y) e ≠ 0) (hf : DifferentiableAt ℝ f (y, atZ s (Q y) e))
    (heq : f =ᶠ[𝓝 (y, atZ s (Q y) e)] fun v =>
      fromBranch (Q v.1) (fun s => g s v.1) v.2) :
    sweep Q f y (atZ s (Q y) e) = speed (Q y) (atZ s (Q y) e) • deriv (fun x => g s x e) y := by
  rw [← (branch_sweep hq hd hf).2]
  have ht := (deriv_atZ s hq hd).continuousAt
  have h : (fun x => f (x, atZ s (Q x) e)) =ᶠ[𝓝 y] fun x => g s x e := by
    have hp : ContinuousAt (fun x => e^2 + 2*Q x) y :=
      continuousAt_const.add (continuousAt_const.mul hq.continuousAt)
    filter_upwards [(continuousAt_id.prodMk_nhds ht).eventually heq,
      ht.eventually_ne hne, hp.eventually (lt_mem_nhds hd)] with x hx hx' hx''
    exact hx.trans (fromBranch_atZ _ hx'' hx')
  rw [h.deriv_eq]

def turnCoord (Q : ℝ → ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Q v.1, v.2 - energy (Q v.1) v.2)

lemma turn_sweep {g : ℝ × ℝ → E} (hq : DifferentiableAt ℝ Q y) (hz : z ≠ 0)
    (hf : DifferentiableAt ℝ f (y,z)) (hg : DifferentiableAt ℝ g (turnCoord Q (y,z)))
    (heq : f =ᶠ[𝓝 (y,z)] g ∘ turnCoord Q) :
    sweep Q f y z = (deriv Q y * z) • fderiv ℝ g (turnCoord Q (y,z))
      ((turnCoord Q (y,z)).2, 1) := by
  let r := vector Q y z
  let Y (s : ℝ) := y + s * r.1
  let Z (s : ℝ) := z + s * r.2
  let v s := (Y s, Z s)
  have hy : HasDerivAt Y r.1 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const r.1).const_add y
  have hz' : HasDerivAt Z r.2 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const r.2).const_add z
  have Y0 : Y 0 = y := by simp [Y]
  have Z0 : Z 0 = z := by simp [Z]
  have v0 : v 0 = (y,z) := Prod.ext Y0 Z0
  have hv : HasDerivAt v r 0 := hy.prodMk hz'
  have hQ : HasDerivAt (fun s => Q (Y s)) (deriv Q y * r.1) 0 :=
    HasDerivAt.comp 0 (by rw [Y0]; exact hq.hasDerivAt) hy
  have hr : deriv Q y * r.1 = (z - energy (Q y) z) * r.2 := by
    change _ * speed _ _ = _ * (deriv Q y * z)
    rw [speed_eq _ hz]
    ring
  have he : HasDerivAt (fun s => energy (Q (Y s)) (Z s)) 0 0 := by
    apply (deriv_energy hQ hz' (Z0.symm ▸ hz)).congr_deriv
    rw [Y0, Z0, hr, sub_self, zero_div]
  have ht : HasDerivAt (turnCoord Q ∘ v)
      ((deriv Q y * z) • ((turnCoord Q (y,z)).2, 1)) 0 := by
    apply (hQ.prodMk (hz'.sub he)).congr_deriv
    rw [sub_zero, hr, mul_comm _ r.2]
    exact Prod.ext rfl (mul_one _).symm
  have h1 : HasDerivAt (f ∘ v) (sweep Q f y z) 0 :=
    HasFDerivAt.comp_hasDerivAt (l' := fderiv ℝ f (y,z)) 0 (by rw [v0]; exact hf.hasFDerivAt) hv
  rw [← map_smul]
  apply h1.unique
  refine (HasFDerivAt.comp_hasDerivAt (l := g) 0 ?_ ht).congr_of_eventuallyEq ?_
  · rw [Function.comp_apply,v0]; exact hg.hasFDerivAt
  · exact hv.continuousAt.eventually (show _ from v0.symm ▸ heq)

/-! ### Ray uniqueness

In comparing gas responses, we obtain finite-dimensional errors solving a
linear homogeneous equation on the live band. `Homog` collects the needed
assumptions. `uniqueI`: if error vanishes at launch, it vanishes everywhere.
`uniqueE`: similarly, assuming also vanishing on negative z beyond horizon,
where there is no background matter.
-/

structure Homog (Q : ℝ → ℝ) (S : Set ℝ)
    (L : ℝ × ℝ → E →L[ℝ] E) (f : ℝ × ℝ → E) : Prop where
  dq {y : ℝ} : y ∈ S → DifferentiableAt ℝ Q y
  cont {y z : ℝ} : y ∈ S → Live (Q y) z → ContinuousAt L (y,z)
  diff {y z : ℝ} : y ∈ S → Live (Q y) z → DifferentiableAt ℝ f (y,z)
  eqn {y z : ℝ} : y ∈ S → Live (Q y) z → sweep Q f y z = L (y,z) (f (y,z))

variable {L : ℝ × ℝ → E →L[ℝ] E} {S : Set ℝ}

private lemma along_branch (hf : Homog Q S L f)
    {a b : ℝ} (hs : uIcc a b ⊆ S)
    (he : e ∈ band)
    (hd : ∀ x ∈ uIcc a b, 0 < e^2 + 2*Q x)
    (hn : ∀ x ∈ uIcc a b, atZ s (Q x) e ≠ 0)
    (ha : ∀ z, Live (Q a) z → f (a,z) = 0) :
    f (b, atZ s (Q b) e) = 0 := by
  let Z x := atZ s (Q x) e
  have live (x) (hx : x ∈ uIcc a b) : Live (Q x) (Z x) := by
    unfold Live Z; rw [energy_atZ (hd x hx) (hn x hx)]; exact he
  have hn' (x) (hx : x ∈ uIcc a b) : speed (Q x) (Z x) ≠ 0 := by
    unfold Z
    rw [speed_atZ s (hd x hx)]
    exact mul_ne_zero (mul_ne_zero (by cases s <;> simp [sense]) (hn x hx))
      (disc_pos (hd x hx)).ne'
  apply zero_flow (a := a) (f := fun x => f (x, Z x))
    (L := fun x => (speed (Q x) (Z x))⁻¹ • L (x, Z x))
  · intro x hx
    have hq := hf.dq (hs hx)
    have hz : ContinuousAt Z x := (deriv_atZ s hq (hd x hx)).continuousAt
    have hc : ContinuousAt (fun x => speed (Q x) (Z x)) x :=
      ((hz.pow 2).div_const _).add hq.continuousAt
    exact ((hc.inv₀ (hn' x hx)).smul ((hf.cont (hs hx) (live x hx)).comp
      (f := fun x => (x, Z x)) (continuousAt_id.prodMk hz))).continuousWithinAt
  · intro x hx
    obtain ⟨df,eq⟩ := branch_sweep (hf.dq (hs hx)) (hd x hx) (hf.diff (hs hx) (live x hx))
    apply df.hasDerivAt.congr_deriv
    rw [smul_apply, ← hf.eqn (hs hx) (live x hx), ← eq, inv_smul_smul₀ (hn' x hx)]
  · exact ha _ (live a left_mem_uIcc)

private lemma along_nonneg (hf : Homog Q S L f)
    {a : ℝ} (hs : uIcc a y ⊆ S)
    (ha : ∀ z, Live (Q a) z → f (a,z) = 0)
    (hq : ∀ x ∈ uIcc a y, 0 ≤ Q x) (hz : Live (Q y) z)
    (hp : z < 0 → ∀ x ∈ uIcc a y, 0 < Q x) :
    f (y,z) = 0 := by
  rw [← atZ_side (Q y) hz.ne]
  refine along_branch hf hs hz (fun x hx => band_disc hz ?_) ?_ ha
  · linarith only [hq x hx]
  intro x hx
  rcases hz.ne.lt_or_gt with h|h
  · cases side (Q y) z
    · exact (plus_pos _ (band_pos hz)).ne'
    exact minus_ne (hp h x hx).ne' (band_pos hz)
  rw [side, ite_eq_left (energy_lt (hq y right_mem_uIcc) h).le]
  exact (plus_pos _ (band_pos hz)).ne'

lemma uniqueE (hf : Homog Q S L f)
    (hs : OrdConnected S)
    {a c : ℝ} (has : a ∈ S) (hc : c < a)
    (ha : ∀ z, Live (Q a) z → f (a,z) = 0)
    (hq : ∀ x ∈ S, 0 ≤ Q x)
    (hp : ∀ x ∈ S, c < x → 0 < Q x)
    (ht : ∀ y ∈ S, y ≤ c → ∀ z < 0, Live (Q y) z → f (y,z) = 0)
    (hy : y ∈ S) (hz : Live (Q y) z) : f (y,z) = 0 := by
  by_cases h : y ≤ c ∧ z < 0
  · exact ht y hy h.1 z h.2 hz
  have hm := hs.uIcc_subset has hy
  apply along_nonneg hf hm ha (fun x hx => hq x (hm hx)) hz
  intro hn x hx
  exact hp x (hm hx) ((lt_min hc (not_le.mp (fun he => h ⟨he,hn⟩))).trans_le hx.1)

/-- On the incoming half of I we invert Q, also useful for the turn coordinate. -/
structure Rising (n : ℕ∞ω) (Q : ℝ → ℝ) (c : ℝ) : Prop where
  order : n ≠ 0
  cd {y : ℝ} : y ≤ c → ContDiffAt ℝ n Q y
  pos {y : ℝ} : y ≤ c → 0 < deriv Q y
  zero : Q c = 0
  low (q : ℝ) : ∃ y ≤ c, Q y ≤ q

namespace Rising

variable {c : ℝ} (r : Rising n Q c)

include r

lemma cont_deriv (hy : y ≤ c) : ContinuousAt (deriv Q) y :=
  (r.cd hy).continuousAt_fderiv r.order |>.clm_apply continuousAt_const

lemma extension : ∃ d, c < d ∧ StrictMonoOn Q (Iio d) := by
  have hdc : ∀ᶠ x in 𝓝 c, 0 < deriv Q x :=
    (r.cont_deriv le_rfl).eventually (lt_mem_nhds (r.pos le_rfl))
  obtain ⟨l,d,⟨hl,hd⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hdc
  have hp (x : ℝ) (hx : x < d) : 0 < deriv Q x := by
    rcases le_total x c with hxc|hcx
    · exact r.pos hxc
    · exact h ⟨hl.trans_le hcx,hx⟩
  refine ⟨d, hd, strictMonoOn_of_deriv_pos (convex_Iio d)
    (fun x hx => ?_) (fun x hx => hp x (show x ∈ Iio d from interior_subset hx))⟩
  exact (differentiableAt_of_deriv_ne_zero (hp x hx).ne').continuousAt.continuousWithinAt

lemma mono : StrictMonoOn Q (Iic c) := by
  obtain ⟨_,h,hm⟩ := r.extension
  exact hm.mono (Iic_subset_Iio.mpr h)

lemma nonpos (hy : y ≤ c) : Q y ≤ 0 :=
  (r.mono.monotoneOn hy self_mem_Iic hy).trans_eq r.zero

def back : ℝ → ℝ := Function.invFunOn Q (Iio r.extension.choose)

lemma back_left_ev (hy : y ≤ c) : ∀ᶠ x in 𝓝 y, r.back (Q x) = x := by
  have h := r.extension.choose_spec
  filter_upwards [gt_mem_nhds (hy.trans_lt h.1)] with x hx
  exact h.2.injOn.leftInvOn_invFunOn hx

lemma back_left (hy : y ≤ c) : r.back (Q y) = y := (r.back_left_ev hy).self_of_nhds

private lemma onto (hq : q ≤ 0) : ∃ y ≤ c, Q y = q := by
  obtain ⟨x,hx,hl⟩ := r.low q
  have h : ContinuousOn Q (Icc x c) :=
    fun y hy => (r.cd hy.2).continuousAt.continuousWithinAt
  obtain ⟨y, hy, eq⟩ := intermediate_value_Icc hx h ⟨hl,hq.trans_eq r.zero.symm⟩
  exact ⟨y,hy.2,eq⟩

lemma back_le (hq : q ≤ 0) : r.back q ≤ c := by
  obtain ⟨y,hy,rfl⟩ := r.onto hq
  rwa [r.back_left hy]

lemma back_right (hq : q ≤ 0) : Q (r.back q) = q := by
  obtain ⟨y,hy,rfl⟩ := r.onto hq
  rw [r.back_left hy]

lemma cd_back (hq : q ≤ 0) : ContDiffAt ℝ n r.back q := by
  obtain ⟨y,hy,rfl⟩ := r.onto hq
  have h := (r.cd hy).differentiableAt r.order |>.hasDerivAt.hasFDerivAt_equiv (r.pos hy).ne'
  exact ((r.cd hy).to_localInverse h r.order).congr_of_eventuallyEq
    (((r.cd hy).hasStrictFDerivAt' h r.order).localInverse_unique (r.back_left_ev hy))

lemma deriv_back (hq : q ≤ 0) : HasDerivAt r.back (deriv Q (r.back q))⁻¹ q := by
  have hd := (r.cd_back hq).differentiableAt r.order |>.hasDerivAt
  obtain ⟨y,hy,rfl⟩ := r.onto hq
  have he : HasDerivAt (r.back ∘ Q) 1 y :=
    (hasDerivAt_id y).congr_of_eventuallyEq (r.back_left_ev hy)
  have he' := (hd.comp _ ((r.cd hy).differentiableAt r.order).hasDerivAt).unique he
  rw [r.back_left hy, ← eq_inv_of_mul_eq_one_left he']
  exact hd

end Rising

private lemma along_turn {c : ℝ} (r : Rising n Q c) (hf : Homog Q S L f)
    (hs : Iic c ⊆ S)
    (hc : ∀ z, Live (Q c) z → f (c,z) = 0)
    (hy : y ≤ c) (hz : Live (Q y) z) :
    f (y,z) = 0 := by
  let e := energy (Q y) z
  have hp := hz.pos (r.nonpos hy)
  let a := 2*e
  have hza : z ≤ a := by
    unfold a e
    apply le_of_mul_le_mul_right _ hp
    rarith [energy_mul (Q y) hz.ne, r.nonpos hy]
  have hpos (x) (hx : x ∈ uIcc a z) : 0 < x := hp.trans_le (by
    rw [uIcc_of_ge hza] at hx; exact hx.1)
  let q (x : ℝ) := x^2/2 - e*x
  have hn (x) (hx : x ∈ uIcc a z) : q x ≤ 0 := by
    have h0 := hpos x hx
    rw [uIcc_of_ge hza] at hx
    unfold q
    rarith [mul_le_mul_of_nonneg_right (show x ≤ 2*e from hx.2) h0.le]
  let Y x := r.back (q x)
  have hY (x) (hx : x ∈ uIcc a z) : Y x ≤ c := r.back_le (hn x hx)
  have live (x) (hx : x ∈ uIcc a z) : Live (Q (Y x)) x := by
    have he : energy (q x) x = e := (energy_eq_iff (hpos x hx).ne').mpr (by unfold q; ring)
    unfold Live Y; rw [r.back_right (hn x hx), he]; exact hz
  let m x := deriv Q (Y x) * x
  have mp (x) (hx : x ∈ uIcc a z) : 0 < m x := mul_pos (r.pos (hY x hx)) (hpos x hx)
  let v x := (Y x,x)
  have hd (x) (hx : x ∈ uIcc a z) :
      HasDerivAt v ((m x)⁻¹ • vector Q (Y x) x) x := by
    have hi := hasDerivAt_id' x
    have dq : HasDerivAt q (x-e) x :=
      (((hi.pow 2).div_const 2).sub (hi.const_mul e)).congr_deriv (by norm_num)
    apply (((r.deriv_back (hn x hx)).comp x dq).prodMk hi).congr_deriv
    apply Prod.ext
    · change (deriv Q (Y x))⁻¹ * (x-e) = (m x)⁻¹ * speed (Q (Y x)) x
      have sp : speed (Q (Y x)) x = x*(x-e) := by
        rw [speed, show Q (Y x) = _ from r.back_right (hn x hx)]
        unfold q; ring
      rw [sp]
      unfold m
      rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (hpos x hx).ne']
    · exact (inv_mul_cancel₀ (mp x hx).ne').symm
  have A : Y a = c := by
    have h : q a = Q c := by rw [r.zero]; unfold q a; ring
    unfold Y; rw [h, r.back_left le_rfl]
  have Z : Y z = y := by
    have h : q z = Q y := by
      unfold q e; rw [energy_mul _ hz.ne]; ring
    unfold Y; rw [h, r.back_left hy]
  rw [← Z]
  apply zero_flow (a := a) (f := f ∘ v) (L := fun x => (m x)⁻¹ • L (v x))
  · intro x hx
    have ht := (hd x hx).continuousAt
    have ht' : ContinuousAt Y x := ht.fst
    have hm : ContinuousAt m x := ((r.cont_deriv (hY x hx)).comp ht').mul continuousAt_id
    have hl := hf.cont (hs (hY x hx)) (live x hx)
    exact ((hm.inv₀ (mp x hx).ne').smul (hl.comp (f := v) ht)).continuousWithinAt
  · intro x hx
    have hs' := hs (hY x hx)
    apply ((hf.diff hs' (live x hx)).hasFDerivAt.comp_hasDerivAt
      (f := v) x (hd x hx)).congr_deriv
    rw [map_smul, ← sweep, hf.eqn hs' (live x hx), smul_apply]
    rfl
  · have h := live a left_mem_uIcc
    rw [A] at h
    change f (Y a,a) = _
    rw [A, hc _ h]

lemma uniqueI (hf : Homog Q S L f)
    (hs : OrdConnected S)
    {a c : ℝ} (has : a ∈ S) (hc : c < a) (hsc : Iic c ⊆ S)
    (ha : ∀ z, Live (Q a) z → f (a,z) = 0)
    (r : Rising n Q c)
    (hp : ∀ x ∈ S, c < x → 0 < Q x)
    (hy : y ∈ S) (hz : Live (Q y) z) : f (y,z) = 0 := by
  have hpos (y) (hy : y ∈ S) (hcy : c ≤ y) (z) (hz : Live (Q y) z) : f (y,z) = 0 := by
    have hm := hs.uIcc_subset has hy
    refine along_nonneg hf hm ha ?_ hz ?_
    · intro x hx
      rcases ((le_min hc.le hcy).trans hx.1).eq_or_lt with rfl|h
      · exact r.zero.ge
      exact (hp x (hm hx) h).le
    · intro hn x hx
      rcases hcy.eq_or_lt with rfl|h
      · exact False.elim (hn.not_ge (hz.pos r.zero.le).le)
      exact hp x (hm hx) ((lt_min hc h).trans_le hx.1)
  rcases le_total c y with h|h
  · exact hpos y hy h z hz
  exact along_turn r hf hsc (hpos c (hsc self_mem_Iic) le_rfl) h hz

/-! ### Signed moments

Our moment integrand will be computed only on live band and then
reflected. Actual stress identity verified by reflection symmetry.
-/

lemma live_compact (q : ℝ) : IsCompact {z | Live q z} := by
  let B := band ∩ {e : ℝ | 0 ≤ e^2 + 2*q}
  have hB : IsCompact B :=
    isCompact_Icc.inter_right (isClosed_le continuous_const
      ((continuous_id'.pow 2).add continuous_const))
  let C := if q = 0 then ∅ else B
  have hC : IsCompact C := by unfold C; split; exact isCompact_empty; exact hB
  have hdisc : Continuous (disc q) := ((continuous_id'.pow 2).add continuous_const).sqrt
  suffices h : {z | Live q z} = plus q '' B ∪ minus q '' C by
    rw [h]
    exact (hB.image (continuous_id'.add hdisc)).union (hC.image (continuous_id'.sub hdisc))
  ext z
  constructor
  · intro (hz : Live q z)
    have he : energy q z ∈ B := ⟨hz, (sq_nonneg _).trans_eq (energy_sq q hz.ne).symm⟩
    rcases le_total (energy q z) z with h|h
    · exact .inl ⟨_,he,plus_energy hz.ne h⟩
    have hm := minus_energy hz.ne h
    have hn : q ≠ 0 := by
      intro heq
      rw [heq] at hm hz
      rw [minus_zero (band_pos hz).le] at hm
      exact hz.ne hm.symm
    exact .inr ⟨_, by unfold C; rwa [ite_eq_right hn], hm⟩
  · rintro (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · change energy q _ ∈ band
      rw [energy_plus (band_pos he.1) he.2]
      exact he.1
    unfold C at he
    split at he
    · exact False.elim he
    · next hn =>
      change energy q _ ∈ band
      rw [energy_minus hn (band_pos he.1) he.2]
      exact he.1

/-- Integrate on positive z using even extension of band integrand;
includes polar Jacobian z. -/
def polar (q : ℝ) (F : ℝ → E) (z : ℝ) : E :=
  let V := {z | Live q z}.indicator F
  z • (V z + V (-z))

def moment (q : ℝ) (F : ℝ → E) : E :=
  ∫ z in Ioi 0, polar q F z

lemma polar_live (F : ℝ → E) (hz : Live q z) :
    polar q F z = z • F z := by
  simp [polar, hz, hz.opp, Set.indicator]

lemma polar_dead (F : ℝ → E) (hz : ¬Live q z) (hn : ¬Live q (-z)) :
    polar q F z = 0 := by simp [polar,hz,hn,Set.indicator]

lemma polar_odd (q) (F : ℝ → E) (z) : polar q F (-z) = -polar q F z := by
  unfold polar; simp [add_comm]

variable {F G : ℝ → E}

lemma polar_integrable (hf : ContinuousOn F {z | Live q z}) : Integrable (polar q F) := by
  let S := {z | Live q z}
  let g := S.indicator (fun z => z • F z)
  have hg (z) : g z = z • S.indicator F z := by
    by_cases hz : z ∈ S <;> simp [g,hz]
  have eq : polar q F = fun z => g z - g (-z) := by
    funext z
    rw [hg,hg,neg_smul, sub_neg_eq_add, ← smul_add]
    rfl
  have hc := live_compact q
  have hi : Integrable g := (integrable_indicator_iff hc.measurableSet).mpr
    ((continuousOn_id.smul hf).integrableOn_compact hc)
  rw [eq]
  exact hi.sub ((Measure.measurePreserving_neg _).integrable_comp_of_integrable hi)

lemma moment_add (hf : ContinuousOn F {z | Live q z}) (hg : ContinuousOn G {z | Live q z}) :
    moment q (fun z => F z + G z) = moment q F + moment q G := by
  unfold moment
  rw [← integral_add (polar_integrable hf).integrableOn (polar_integrable hg).integrableOn]
  congr 1
  funext z
  simp only [polar, indicator_add, smul_add]
  exact add_add_add_comm ..

lemma moment_smul (q c : ℝ) (F : ℝ → E) :
    moment q (fun z => c • F z) = c • moment q F := by
  unfold moment
  rw [← integral_smul]
  congr 1
  funext z
  simp only [polar, indicator_const_smul_apply, ← smul_add]
  exact smul_comm ..

lemma moment_congr (h : ∀ z, Live q z → F z = G z) : moment q F = moment q G := by
  have e : {z | Live q z}.indicator F = {z | Live q z}.indicator G :=
    indicator_congr (fun z hz => h z hz)
  simp only [moment,polar,e]

def jac (s : Side) (q e : ℝ) := atZ s q e ^ 2 / disc q e

lemma jac_tail_zero (he : 0 < e) : jac tail 0 e = 0 := by
  rw [jac, atZ, minus_zero he.le, sq, zero_mul, zero_div]

lemma cd_jac {Q A : P → ℝ} {x : P}
    (s) (hq : ContDiffAt ℝ n Q x) (ha : ContDiffAt ℝ n A x)
    (hd : 0 < A x ^ 2 + 2*Q x) :
    ContDiffAt ℝ n (fun x => jac s (Q x) (A x)) x :=
  ((cd_atZ s hq ha hd).pow 2).div (contDiffAt_disc hq ha hd) (disc_pos hd).ne'

lemma moment_band (hq : -1 < q) (hf : ContinuousOn F {z | Live q z})
    {g : Side → ℝ → E} (hg : ∀ s e, e ∈ band → atZ s q e ≠ 0 → F (atZ s q e) = g s e) :
    moment q F = ∫ e in band, jac pass q e • g pass e + jac tail q e • g tail e := by
  have hsup (z) (_ : 0 < z) (hn : polar q F z ≠ 0) : |energy q z| ∈ band := by
    by_cases h : Live q z
    · rw [abs_of_pos (band_pos h)]; exact h
    by_cases ht : Live q (-z)
    · rw [← abs_neg, ← energy_neg, abs_of_pos (band_pos ht)]
      exact ht
    exact False.elim (hn (polar_dead F h ht))
  refine (integral_band_odd (B := band) isCompact_Icc (fun _ => band_pos)
    (fun _ he => band_disc he hq) (polar_integrable hf).integrableOn hsup (polar_odd q F)).trans ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro e he
  have aux (s) : (atZ s q e / disc q e) • polar q F (atZ s q e) = jac s q e • g s e := by
    rw [jac, sq]
    by_cases h : atZ s q e = 0
    · rw [h, zero_mul, zero_div, zero_smul, zero_smul]
    have hl : Live q (atZ s q e) := by
      rw [Live, energy_atZ (band_disc he hq) h]; exact he
    rw [polar_live _ hl, hg s e he h, smul_smul, div_mul_eq_mul_div]
  exact congrArg₂ (· + ·) (aux pass) (aux tail)

def tbox := Icc (-2101 : ℝ) 2101

lemma turn_box {d : ℝ} (hq : q < 0) (hd : Live q (plus (-q) d)) :
    d ∈ tbox := by
  rw [Live, energy_turn hq] at hd
  have h := abs_lt_disc (neg_pos.mpr hq) d
  exact abs_le.mp (h.le.trans (hd.2.trans (by norm_num)))

lemma turn_d (hq : q < 0) (d) :
    plus (-q) d - energy q (plus (-q) d) = d := by
  rw [energy_turn hq, plus, add_sub_cancel_right]

lemma turn_z (hq : q < 0) (hz : 0 < z) :
    plus (-q) (z - energy q z) = z := by
  rw [energy_sub_neg q hz.ne']
  exact plus_energy hz.ne' (energy_lt (neg_pos.mpr hq).le hz).le

lemma moment_turn (hq : q < 0)
    (hg : ∀ d ∈ tbox, Live q (plus (-q) d) → F (plus (-q) d) = G d)
    (h0 : ∀ d ∈ tbox, ¬Live q (plus (-q) d) → G d = 0) :
    moment q F = ∫ d in tbox, jac pass (-q) d • G d := by
  have dead (d) : ¬Live q (-plus (-q) d) := by
    intro h
    exact (neg_pos.mp (h.pos hq.le)).not_ge (plus_pos_of_pos (neg_pos.mpr hq) d).le
  rw [moment, integral_turn hq]
  rw [← integral_indicator (show MeasurableSet tbox from measurableSet_Icc)]
  congr 1
  funext d
  by_cases hd : Live q (plus (-q) d)
  · rw [indicator_of_mem (turn_box hq hd), polar_live _ hd, hg d (turn_box hq hd) hd,
      smul_smul, div_mul_eq_mul_div, jac, sq, atZ]
  rw [polar_dead _ hd (dead d), smul_zero]
  by_cases hm : d ∈ tbox
  · rw [indicator_of_mem hm, h0 d hm hd, smul_zero]
  rw [indicator_of_notMem hm]

lemma moment_true {F G : ℝ → E}
    (hl : ∀ z, Live q z → F z = G z)
    (hn : ∀ z, G (-z) = G z)
    (h0 : ∀ z, 0 < z → ¬Live q z → ¬Live q (-z) → G z = 0) :
    moment q F = ∫ z in Ioi 0, z • G z := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz; change polar q F z = z • G z
  by_cases h : Live q z
  · rw [polar_live _ h, hl z h]
  by_cases h' : Live q (-z)
  · apply neg_injective
    rw [← polar_odd, polar_live _ h', hl (-z) h', hn, neg_smul]
  rw [polar_dead _ h h', h0 z hz h h', smul_zero]

/-! ### Some sweep rules -/

lemma sweep_congr {f g : ℝ × ℝ → E}
    (h : f =ᶠ[𝓝 (y,z)] g) : sweep Q f y z = sweep Q g y z := by
  rw [sweep, sweep, h.fderiv_eq]

lemma sweep_add {f g : ℝ × ℝ → E} (Q)
    (hf : DifferentiableAt ℝ f (y,z)) (hg : DifferentiableAt ℝ g (y,z)) :
    sweep Q (fun x => f x + g x) y z = sweep Q f y z + sweep Q g y z := by
  rw [sweep, fderiv_fun_add hf hg]; rfl

lemma sweep_sub {f g : ℝ × ℝ → E} (Q)
    (hf : DifferentiableAt ℝ f (y,z)) (hg : DifferentiableAt ℝ g (y,z)) :
    sweep Q (fun x => f x - g x) y z = sweep Q f y z - sweep Q g y z := by
  rw [sweep, fderiv_fun_sub hf hg]; rfl

lemma sweep_clm (L : E →L[ℝ] P) (Q) (hf : DifferentiableAt ℝ f (y,z)) :
    sweep Q (fun x => L (f x)) y z = L (sweep Q f y z) := by
  change sweep Q (L ∘ f) y z = _
  rw [sweep, (L.hasFDerivAt.comp _ hf.hasFDerivAt).fderiv]
  rfl

lemma sweep_smul {g : ℝ × ℝ → ℝ} (Q)
    (hg : DifferentiableAt ℝ g (y,z)) (hf : DifferentiableAt ℝ f (y,z)) :
    sweep Q (fun x => g x • f x) y z =
      g (y,z) • sweep Q f y z + sweep Q g y z • f (y,z) := by
  rw [sweep, fderiv_fun_smul hg hf]
  rfl

lemma sweep_fst {g : ℝ → E} (Q) (hg : DifferentiableAt ℝ g y) :
    sweep Q (fun x => g x.1) y z = speed (Q y) z • deriv g y := by
  change sweep Q (g ∘ Prod.fst) y z = _
  rw [sweep, (hg.hasDerivAt.hasFDerivAt.comp (y,z) hasFDerivAt_fst).fderiv]
  rfl

/-! ### Application to spherical shots -/

variable {S₀ : Shot} {lo : ℝ}

lemma rising_of_shot (hs : S₀.Frozen lo) (hn : n ≠ 0)
    (hq : ∀ y, y < S₀.Y - S₀.h → ContDiffAt ℝ n S₀.I.q y) :
    Rising n S₀.I.q S₀.c where
  order := hn
  cd hy := hq _ (lt_of_le_of_lt hy hs.c_lt)
  pos := by
    intro y hy
    rw [(hs.frozenI y (lt_of_le_of_lt hy hs.c_lt)).dq.deriv]
    exact neg_pos.mpr (hs.kI_neg y hy)
  zero := hs.qI_c
  low q := by
    have h : -4 - |q| ≤ -4 := sub_le_self _ (abs_nonneg _)
    refine ⟨_,h.trans hs.c_lower.le,?_⟩
    rw [(hs.core _ h).q]
    linarith only [neg_abs_le q, sq_nonneg |q|, abs_nonneg q]

def Peak (q z : ℝ) : Prop := energy q z ∈ core

lemma Peak.live (h : Peak q z) : Live q z := core_band h

private lemma pc (hs : S₀.Frozen lo) : S₀.prim ⊆ core :=
  hs.primary.trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))

private lemma sc (hs : S₀.Frozen lo) : S₀.sec ⊆ core :=
  hs.secondary.trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))

lemma peak_I (hs : S₀.Frozen lo) (hy : y < S₀.Y - S₀.h) (hz : 0 < z)
    (hf : S₀.I.f y z ≠ 0) :
    Peak (S₀.I.q y) z ∨ Peak (S₀.I.q y) (-z) := by
  rcases (hs.gasI y hy z hz).mp (((hs.frozenI y hy).f_nonneg z).lt_of_ne hf.symm) with h|h
  · exact .inl (pc hs h)
  · right
    rw [Peak, energy_neg]
    exact sc hs h

lemma peak_E (hs : S₀.Frozen lo) (hl : lo < y) (hy : y < S₀.Y - S₀.c)
    (h0 : S₀.E.q S₀.h = 0) (hz : 0 < z) (hf : S₀.E.f y z ≠ 0) :
    Peak (S₀.E.q y) z ∨ (Peak (S₀.E.q y) (-z) ∧ S₀.h < y) := by
  rcases (hs.gasE y hl hy z hz).mp (((hs.frozenE y hl hy).f_nonneg z).lt_of_ne hf.symm) with h|h
  · exact .inl (sc hs h.1)
  · right
    rw [Peak, energy_neg]
    exact ⟨pc hs h.1, h.2.resolve_right (not_not.mpr h0)⟩

end Ray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
