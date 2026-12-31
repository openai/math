module

public import OAI.Analysis.AsymptoticField.MVT
public import OAI.Analysis.AsymptoticField.Derivative
public import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.NI
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology

variable [Scale]
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀]
variable [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

section
variable {S : Set X} {x v : X} {f : X → Y}

/-! ### Symmetry

Estimate a mixed difference on a small square by MVT twice.
Hence after dividing by the squared step we have a symmetric
formula for the second derivative as a limit. -/

private theorem mixed_error (hf : RegularOn f S) (hu : UniqueDiffOn 𝓡 S)
    (w : X) (t : 𝓡) (m : Y) (ε : ℝ)
    (hs : ∀ r ∈ uIcc 0 t, ∀ s ∈ uIcc 0 t, x + r • w + s • v ∈ S)
    (hm : ∀ r ∈ uIcc 0 t, ∀ s ∈ uIcc 0 t,
      ‖dirDerivWithin S v (dirDerivWithin S w f) (x + r • w + s • v) - m‖ ≤ ε) :
    ‖f (x + t • w + t • v) - f (x + t • w) - (f (x + t • v) - f x) - t ^ 2 • m‖ ≤ ‖t‖ ^ 2 * ε := by
  -- Apply MVT along w to g(z) := f(z+t∙v) - f(z), then along v to ∂_w f.
  let T := {z | z ∈ S ∧ z + t • v ∈ S}
  let g (z : X) := f (z + t • v) - f z
  have ht : T ⊆ S := fun _ hz => hz.1
  have ha : MapsTo (· + t • v) T S := fun _ hz => hz.2
  have hg : NearlyInternalOn g T :=
    (hf.ni.comp (NearlyInternalOn.id.add (.const _)) ha).sub (hf.ni.mono ht)
  let D := fderivWithin 𝓡 f S
  have hd z (hz : z ∈ T) : HasFDerivWithinAt g (D (z + t • v) - D z) T z :=
    ((hf.diff _ hz.2).hasFDerivWithinAt.comp z
      (hasFDerivWithinAt_id _ _ |>.add_const _) ha).sub
      ((hf.diff _ hz.1).hasFDerivWithinAt.mono ht)
  rw [sq, sq, ← smul_smul, mul_assoc]
  have hs' r (hr : r ∈ uIcc 0 t) : x + r • w ∈ T :=
    ⟨by simpa using hs r hr _ left_mem_uIcc, hs r hr _ right_mem_uIcc⟩
  refine hg.dc_segment hd hs' fun r hr => ?_
  have hc := hf.cd hu w
  exact hc.ni.dc_segment (fun y hy => (hc.diff y hy).hasFDerivWithinAt) (hs r hr) (hm r hr)

private theorem mixed_limit (hf : RegularOn f S) (hu : IsOpen S) (hx : x ∈ S) (v w : X) :
    Tendsto (fun t : 𝓡 => (t ^ 2)⁻¹ •
      (f (x + t • w + t • v) - f (x + t • w) - (f (x + t • v) - f x)))
      (𝓝[≠] 0) (𝓝 (dirDerivWithin S v (dirDerivWithin S w f) x)) := by
  let g := dirDerivWithin S v (dirDerivWithin S w f)
  have hg : ContinuousAt g x :=
    ((hf.cd hu.uniqueDiffOn w).cd hu.uniqueDiffOn v).continuousOn.continuousAt (hu.mem_nhds hx)
  have ht : Tendsto (fun p : 𝓡 × 𝓡 => x + p.1 • w + p.2 • v) (𝓝 0) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, h⟩ := Metric.eventually_nhds_iff.mp (ht.eventually
    ((hu.eventually_mem hx).and (hg.eventually (Metric.ball_mem_nhds _ (half_pos he)))))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hd),
    self_mem_nhdsWithin] with t ht (hn : t ≠ 0)
  rw [Metric.mem_ball, dist_zero_right] at ht
  have hs (r) (hr : r ∈ uIcc 0 t) (s) (hs : s ∈ uIcc 0 t) : dist (r, s) 0 < δ := by
    rw [dist_zero_right, Prod.norm_def]
    exact (max_le (dc_norm_step hr) (dc_norm_step hs)).trans_lt ht
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (pow_ne_zero 2 hn))
  rw [dist_eq_norm, ← norm_smul, smul_sub, smul_inv_smul₀ (pow_ne_zero _ hn), norm_pow]
  apply mixed_error hf hu.uniqueDiffOn _ _ _ _ (fun r hr s hs' => (h (hs r hr s hs')).1)
  intro r hr s hs'
  rw [← dist_eq_norm]
  exact (Metric.mem_ball.mp (h (hs r hr s hs')).2).le

theorem RegularAt.dirDerivWithin_comm (hf : RegularAt f x) (v w : X) :
    AsymptoticField.dirDerivWithin univ v (AsymptoticField.dirDerivWithin univ w f) x =
      AsymptoticField.dirDerivWithin univ w (AsymptoticField.dirDerivWithin univ v f) x := by
  obtain ⟨U, ho, hx, hr⟩ := hf
  have hn := ho.mem_nhds hx
  change AsymptoticField.cds univ [v, w] f x = AsymptoticField.cds univ [w, v] f x
  rw [← cds_of_mem_nhds hn, ← cds_of_mem_nhds hn]
  refine tendsto_nhds_unique (mixed_limit hr ho hx v w) ?_
  refine (mixed_limit hr ho hx w v).congr fun t => ?_
  rw [add_right_comm x]
  congr 1
  abel

theorem RegularAt.cds_perm (hf : RegularAt f x) {vs ws : List X} (h : vs.Perm ws) :
    AsymptoticField.cds univ vs f x = AsymptoticField.cds univ ws f x := by
  induction h generalizing x with
  | nil => rfl
  | @cons a vs ws _ ih =>
    have he : AsymptoticField.cds univ vs f =ᶠ[𝓝 x] AsymptoticField.cds univ ws f :=
      hf.eventually.mono fun _ => ih
    exact cds_congr_nhds he [a]
  | swap a b vs => exact (hf.cds vs).dirDerivWithin_comm b a
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

theorem RegularAt.cds_comm (hf : RegularAt f x) (vs ws : List X) :
    AsymptoticField.cds univ vs (AsymptoticField.cds univ ws f) x =
      AsymptoticField.cds univ ws (AsymptoticField.cds univ vs f) x := by
  rw [← cds_append, ← cds_append]
  exact hf.cds_perm List.perm_append_comm

theorem RegularAt.cds_dirDerivWithin (hf : RegularAt f x) (vs : List X) (v : X) :
    AsymptoticField.cds univ vs (AsymptoticField.dirDerivWithin univ v f) x =
      AsymptoticField.dirDerivWithin univ v (AsymptoticField.cds univ vs f) x :=
  hf.cds_comm vs [v]

namespace RegularOn

theorem cds_perm (hf : RegularOn f S) (hu : UniqueDiffOn 𝓡 S) (hx : x ∈ S)
    (hc : x ∈ closure (interior S)) {vs ws : List X} (h : vs.Perm ws) :
    AsymptoticField.cds S vs f x = AsymptoticField.cds S ws f x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hc
  refine tendsto_nhds_unique (((hf.cds hu vs).continuousOn x hx).mono interior_subset) ?_
  refine (((hf.cds hu ws).continuousOn x hx).mono interior_subset).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  have hn := mem_interior_iff_mem_nhds.mp hy
  rw [cds_of_mem_nhds hn, cds_of_mem_nhds hn]
  exact ((hf.regAt hn).cds_perm h).symm

theorem dirDerivWithin_comm (hf : RegularOn f S) (hu : UniqueDiffOn 𝓡 S) (hx : x ∈ S)
    (hc : x ∈ closure (interior S)) (v w : X) :
    AsymptoticField.dirDerivWithin S v (AsymptoticField.dirDerivWithin S w f) x =
      AsymptoticField.dirDerivWithin S w (AsymptoticField.dirDerivWithin S v f) x :=
  hf.cds_perm hu hx hc (.swap w v [])

end RegularOn

section
variable {t : 𝓡} {A : ℝ}

/-! ### Taylor bound

For exponential Taylor polynomials, differentiation simply shifts
the coefficient list. For a derivative chain on an interval starting
at zero, we estimate the remainder by induction: use MVT and that
shift. Then apply on line segments. -/

@[no_expose]
private def polySum (n : ℕ) (u : ℕ → Y) (t : 𝓡) : Y :=
  ∑ k ∈ Finset.range n, (t ^ k / k.factorial) • u k

private theorem polySum_deriv (n : ℕ) (u : ℕ → Y) (s : 𝓡) :
    HasDerivAt (polySum (n + 1) u) (polySum n (fun k => u (k + 1)) s) s := by
  unfold polySum
  simp only [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_smul]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun k _ => ?_)
  apply HasDerivAt.smul_const
  have h := (hasDerivAt_pow (k + 1) s).div_const (k + 1).factorial
  have hn : ((k + 1 : ℕ) : 𝓡) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simpa only [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_div_mul_left _ _ hn]
    using h

private theorem polySum_ni (n : ℕ) (u : ℕ → Y) {I : Set 𝓡} : NearlyInternalOn (polySum n u) I := by
  unfold polySum
  simp only [div_eq_mul_inv]
  fun_prop

/-- Taylor remainder, in a form not requiring regularity: derivative chain
in one variable, each member NI. As in the mean value theorem we only require
hypotheses on the closed (order-)segment. -/
theorem ni_taylor_le (f : ℕ → 𝓡 → Y) {n : ℕ}
    (ni : ∀ i, NearlyInternalOn (f i) (uIcc 0 t))
    (hd : ∀ i s, s ∈ uIcc 0 t → HasDerivWithinAt (f i) (f (i + 1) s) (uIcc 0 t) s)
    (hb : ∀ s ∈ uIcc 0 t, ‖f n s‖ ≤ A) :
    ‖f 0 t - ∑ k ∈ Finset.range n, (t ^ k / k.factorial) • f k 0‖ ≤ ‖t‖ ^ n * A := by
  induction n generalizing f t with
  | zero => simpa using hb t right_mem_uIcc
  | succ n ih =>
    let u k := f k 0
    let g (s : 𝓡) := f 0 s - polySum (n + 1) u s
    have hg : NearlyInternalOn g (uIcc 0 t) := (ni 0).sub (polySum_ni _ _)
    have hd' s (hs : s ∈ uIcc 0 t) : HasDerivWithinAt g
        (f 1 s - polySum n (fun k => u (k + 1)) s) (uIcc 0 t) s :=
      (hd 0 _ hs).sub (polySum_deriv n u s).hasDerivWithinAt
    have hz : g 0 = 0 := by simp [g, polySum, Finset.sum_range_succ', u]
    rw [pow_succ', mul_assoc]
    suffices ‖g t - g 0‖ ≤ ‖t - 0‖ * (‖t‖ ^ n * A) by simpa only [hz, sub_zero]
    refine hg.norm_sub_le' hd' fun s hs => ?_
    have h := uIcc_subset_uIcc_left hs
    refine (ih (fun i => f (i + 1)) (fun i => (ni _).mono h)
      (fun i r hr => (hd _ _ (h hr)).mono h) (fun _ hr => hb _ (h hr))).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (dc_norm_step hs) _)
      ((norm_nonneg _).trans (hb _ hs))

namespace RegularOn

theorem taylor_le (hf : RegularOn f S) (hu : UniqueDiffOn 𝓡 S) (n : ℕ)
    (hseg : ∀ s ∈ uIcc 0 t, x + s • v ∈ S)
    (h : ∀ s ∈ uIcc 0 t, ‖AsymptoticField.cds S (List.replicate n v) f (x + s • v)‖ ≤ A) :
    ‖f (x + t • v) - ∑ k ∈ Finset.range n,
      (t ^ k / k.factorial) • AsymptoticField.cds S (List.replicate k v) f x‖ ≤ ‖t‖ ^ n * A := by
  let D i := AsymptoticField.cds S (List.replicate i v) f
  have hr i : RegularOn (D i) S := hf.cds hu _
  have hd i s (hs : s ∈ uIcc 0 t) : HasDerivWithinAt (fun r => D i (x + r • v))
      (D (i + 1) (x + s • v)) (uIcc 0 t) s := by
    unfold D
    rw [List.replicate_succ]
    exact dirDerivWithin_along ((hr i).diff _ (hseg s hs)) (dc_affine x v s).hasDerivWithinAt hseg
  simpa only [zero_smul, add_zero] using! ni_taylor_le (fun i r => D i (x + r • v))
    (fun i => (hr i).ni.comp (by fun_prop) hseg) hd (n := n) h

theorem taylor_le_open (hf : RegularOn f S) (hs : IsOpen S) (n : ℕ)
    (hseg : ∀ s ∈ uIcc 0 t, x + s • v ∈ S)
    (h : ∀ s ∈ uIcc 0 t, ‖AsymptoticField.cds univ (List.replicate n v) f (x + s • v)‖ ≤ A) :
    ‖f (x + t • v) - ∑ k ∈ Finset.range n,
      (t ^ k / k.factorial) • AsymptoticField.cds univ (List.replicate k v) f x‖ ≤ ‖t‖ ^ n * A := by
  have hx : x ∈ S := by simpa using hseg 0 left_mem_uIcc
  simp only [← cds_of_mem_nhds (hs.mem_nhds hx)]
  apply hf.taylor_le hs.uniqueDiffOn n hseg
  intro s hs'
  rw [cds_of_mem_nhds (hs.mem_nhds (hseg s hs'))]
  exact h s hs'

/-- Convergence via uniform bounds on all directional derivatives along
a segment whose parameter has norm less than one. -/
theorem tendsto_taylor_open (hf : RegularOn f S) (hs : IsOpen S) (ht : ‖t‖ < 1)
    (hseg : ∀ s ∈ uIcc 0 t, x + s • v ∈ S)
    (h : ∀ s ∈ uIcc 0 t, ∀ n, ‖AsymptoticField.cds univ (List.replicate n v) f (x + s • v)‖ ≤ A) :
    Tendsto (fun n => ∑ k ∈ Finset.range n,
      (t ^ k / k.factorial) • AsymptoticField.cds univ (List.replicate k v) f x)
      atTop (𝓝 (f (x + t • v))) := by
  have lim : Tendsto (fun n : ℕ => ‖t‖ ^ n * A) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t) ht).mul_const A
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim)
  rw [norm_sub_rev]
  exact hf.taylor_le_open hs n hseg (fun s hs => h s hs n)

/-- Variant putting the scale into the direction vector in the conclusion. -/
theorem tendsto_taylor_open' (hf : RegularOn f S) (hs : IsOpen S)
    {y} (hy : y = x + t • v) (ht : ‖t‖ < 1)
    (hseg : ∀ s ∈ uIcc 0 t, x + s • v ∈ S)
    (h : ∀ s ∈ uIcc 0 t, ∀ n, ‖AsymptoticField.cds univ (List.replicate n v) f (x + s • v)‖ ≤ A) :
    Tendsto (fun n => ∑ k ∈ Finset.range n,
      (k.factorial : 𝓡)⁻¹ • AsymptoticField.cds univ (List.replicate k (y - x)) f x)
      atTop (𝓝 (f y)) := by
  subst y
  have hx : x ∈ S := by simpa using hseg 0 left_mem_uIcc
  have eq k : AsymptoticField.cds univ (List.replicate k (t • v)) f x =
      t ^ k • AsymptoticField.cds univ (List.replicate k v) f x := by
    simpa using (hf.regAt (hs.mem_nhds hx)).cdr.cds_smul_dirs (List.replicate k v) t
  simp only [add_sub_cancel_left, eq, smul_smul, inv_mul_eq_div]
  exact hf.tendsto_taylor_open hs ht hseg h

/-- Propagation of vanishing. -/
theorem zero_taylor_open (hf : RegularOn f S) (hs : IsOpen S) (ht : ‖t‖ < 1)
    (hseg : ∀ s ∈ uIcc 0 t, x + s • v ∈ S)
    (h : ∀ s ∈ uIcc 0 t, ∀ n, ‖AsymptoticField.cds univ (List.replicate n v) f (x + s • v)‖ ≤ A)
    (hzero : ∀ n, AsymptoticField.cds univ (List.replicate n v) f x = 0) :
    f (x + t • v) = 0 := by
  have ht := hf.tendsto_taylor_open hs ht hseg h
  simp only [hzero, smul_zero, Finset.sum_const_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem quadratic_open (hf : RegularOn f S) (hs : IsOpen S)
    (hseg : ∀ s ∈ uIcc 0 t, x + s • v ∈ S)
    (h : ∀ s ∈ uIcc 0 t, ‖AsymptoticField.dirDerivWithin univ v
      (AsymptoticField.dirDerivWithin univ v f) (x + s • v)‖ ≤ A) :
    ‖f (x + t • v) - f x - t • AsymptoticField.dirDerivWithin univ v f x‖ ≤ ‖t‖ ^ 2 * A := by
  simpa [Finset.sum_range_succ, AsymptoticField.cds, ← sub_sub] using hf.taylor_le_open hs 2 hseg h

theorem quadratic_one (hf : RegularOn f S) (hs : IsOpen S)
    (hseg : ∀ s ∈ uIcc (0 : 𝓡) 1, x + s • v ∈ S)
    (h : ∀ s ∈ uIcc (0 : 𝓡) 1, ‖AsymptoticField.dirDerivWithin univ v
      (AsymptoticField.dirDerivWithin univ v f) (x + s • v)‖ ≤ A) :
    ‖f (x + v) - f x - AsymptoticField.dirDerivWithin univ v f x‖ ≤ A := by
  simpa using hf.quadratic_open hs hseg h

end RegularOn
end

open Metric in
/-- Propagate vanishing from an open subinterval, at distance less than jet radius. -/
theorem RegularOn.taylor_zero {S : Set 𝓡} {s t : 𝓡} {p : 𝓡 → Y}
    (hp : RegularOn p S) (hs : IsOpen S)
    {r A : ℝ} (j : ∀ t ∈ S, JetBound (closedBall 0 r) p t A)
    (hst : uIcc s t ⊆ S) (ht : ‖t - s‖ < r)
    (h : p =ᶠ[𝓝 s] fun _ => 0) : p t = 0 := by
  let v := cpowN (Real.log r)
  have hv : 0 < v := cpowN_pos _
  have vnorm : ‖v‖ = r := norm_cpowN_log ((norm_nonneg _).trans_lt ht)
  let b := (t - s) / v
  have hb : ‖b‖ < 1 :=
    (norm_div ..).trans_lt ((div_lt_one (norm_pos_iff.mpr hv.ne')).mpr (ht.trans_eq vnorm.symm))
  have eq : s + b • v = t := by rw [smul_eq_mul, div_mul_cancel₀ _ hv.ne', add_sub_cancel]
  have sub (a) (ha : a ∈ uIcc 0 b) : s + a • v ∈ S := by
    have m : Monotone (fun a : 𝓡 => s + a • v) := monotone_const.add (monotone_id.mul_const hv.le)
    exact hst (by simpa only [eq, zero_smul, add_zero] using m.mapsTo_uIcc ha)
  rw [← eq]
  refine hp.zero_taylor_open hs hb sub (A := A) (fun a ha n => ?_) (fun _ => cds_zero_near h _)
  exact (j _ (sub a ha)).bound _
    (fun _ hx => (List.mem_replicate.mp hx).2 ▸ mem_closedBall_zero_iff.mpr vnorm.le)

/-! ### Thickness -/

/-- Invariant under small steps in the directions in `P`. -/
def JetThick (S P : Set X) : Prop :=
  ∀ x ∈ S, ∀ v ∈ P, ∀ t : 𝓡, ‖t‖ < 1 → x + t • v ∈ S

/-- Weaker thickness: along the order-segment of some step of each small norm.
Allows one-sided domains. -/
def JetStep (S P : Set X) : Prop :=
  ∀ x ∈ S, ∀ v ∈ P, ∀ r : ℝ, 0 < r → r < 1 →
    ∃ t : 𝓡, ‖t‖ = r ∧ ∀ s ∈ uIcc 0 t, x + s • v ∈ S

variable {T P : Set X} {A B : ℝ}

theorem JetThick.step (h : JetThick S P) : JetStep S P := by
  intro x hx v hv r hr hr'
  have he := norm_cpowN_log hr
  exact ⟨_, he, fun s hs => h x hx v hv s ((dc_norm_step hs).trans_lt (he.trans_lt hr'))⟩

theorem JetThick.isOpen (h : JetThick S P) (hp : P ∈ 𝓝 0) : IsOpen S := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨t, ht0, ht⟩ := NormedField.exists_norm_lt 𝓡 zero_lt_one
  have hh : Tendsto (fun y => t⁻¹ • (y - x)) (𝓝 x) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine mem_of_superset (hh hp) fun y (hy : t⁻¹ • (y - x) ∈ P) => ?_
  simpa [smul_inv_smul₀ (norm_pos_iff.mp ht0)] using h x hx _ hy t ht

theorem JetThick.prod {T Q : Set Y} (h : JetThick S P) (h' : JetThick T Q) :
    JetThick (S ×ˢ T) (P ×ˢ Q) :=
  fun _ hx _ hv _ ht => ⟨h _ hx.1 _ hv.1 _ ht, h' _ hx.2 _ hv.2 _ ht⟩

theorem JetThick.ball [IsUltrametricDist X] (x : X) (r : ℝ) :
    JetThick (Metric.ball x r) {v | ‖v‖ ≤ r} :=
  fun _ hy _ hv _ ht => step_ball_small' hy hv ht

theorem JetThick.univ : JetThick univ P :=
  fun _ _ _ _ _ _ => trivial

section
variable [IsUltrametricDist X]

theorem JetThick.closedBall (x : X) (r : ℝ) :
    JetThick (Metric.closedBall x r) {v | ‖v‖ ≤ r} :=
  fun _ hy _ hv _ ht => step_closedBall' hy hv ht.le

theorem JetThick.box (r : ℝ) : JetThick {x : X | ‖x‖ ≤ r} {v | ‖v‖ ≤ r} :=
  fun _ hy _ hv _ ht => step_box hy hv ht.le

end

/-! In one dimension we have criteria even at interval endpoints. -/

/-- It suffices, at each point, to have room in *one* direction. -/
theorem JetStep.of_segments {S P : Set 𝓡}
    (h : ∀ x ∈ S, ∀ v ∈ P, ∃ y, uIcc x y ⊆ S ∧ ‖v‖ ≤ ‖y - x‖) :
    JetStep S P := by
  intro x hx v hv r hr hr'
  by_cases hz : v = 0
  · exact ⟨_, norm_cpowN_log hr, fun _ _ => by simpa [hz]⟩
  obtain ⟨y, hy, hd⟩ := h x hx v hv
  let b := (y - x) / v -- time to reach y
  have hb : 1 ≤ ‖b‖ := by
    rwa [norm_div, le_div_iff₀ (norm_pos_iff.mpr hz), one_mul]
  have hp := zero_lt_one.trans_le hb
  let a := cpowN (Real.log (r / ‖b‖))
  have ha : ‖a‖ = r / ‖b‖ := norm_cpowN_log (div_pos hr hp)
  have ha1 : a ∈ Icc 0 1 := by
    refine ⟨(cpowN_pos _).le, le_of_not_gt fun g => ?_⟩
    have h := ha.trans_lt ((div_lt_one hp).mpr (hr'.trans_le hb))
    exact h.not_ge (by simpa using norm_mono zero_le_one g.le)
  refine ⟨a * b, by rw [norm_mul, ha, div_mul_cancel₀ _ hp.ne'], fun s hs => hy ?_⟩
  rw [← segment_eq_uIcc, segment_eq_image'] at hs ⊢
  obtain ⟨u, hu, rfl⟩ := hs
  refine ⟨u * a, ⟨mul_nonneg hu.1 ha1.1, (mul_le_of_le_one_right hu.1 ha1.2).trans hu.2⟩, ?_⟩
  simp [mul_assoc, b, div_mul_cancel₀ _ hz]

/-- In an interval it's enough to provide endpoints sufficiently far apart.
Here the hypothesis doesn't require compactness or closed endpoints. -/
theorem JetStep.of_ordConnected {S P : Set 𝓡} (h : OrdConnected S)
    (hd : ∀ v ∈ P, ∃ a ∈ S, ∃ b ∈ S, ‖v‖ ≤ ‖b - a‖) :
    JetStep S P := by
  apply JetStep.of_segments
  intro x hx v hv
  obtain ⟨a, ha, b, hb, d⟩ := hd v hv
  rw [← sub_add_sub_cancel b x a] at d
  rcases le_max_iff.mp (d.trans (IsUltrametricDist.norm_add_le_max ..)) with d | d
  · exact ⟨b, h.uIcc_subset hx hb, d⟩
  · exact ⟨a, h.uIcc_subset hx ha, d.trans_eq (norm_sub_rev ..)⟩

theorem JetStep.of_isLowerSet {S P : Set 𝓡} (h : IsLowerSet S) : JetStep S P :=
  JetStep.of_segments fun x hx v _ =>
    ⟨x - |v|, h.ordConnected.uIcc_subset hx (h (sub_le_self x (abs_nonneg v)) hx), by
      rw [norm_sub_rev, sub_sub_cancel, norm_abs_eq_norm]⟩

theorem JetStep.of_isUpperSet {S P : Set 𝓡} (h : IsUpperSet S) : JetStep S P :=
  JetStep.of_segments fun x hx v _ =>
    ⟨x + |v|, h.ordConnected.uIcc_subset hx (h (le_add_of_nonneg_right (abs_nonneg v)) hx), by
      rw [add_sub_cancel_left, norm_abs_eq_norm]⟩

/-! ### Interpolation

For one direction at a time, the sequence of sup norms in successive derivatives
cannot increase. Indeed,
if `M n < q * M (n + 1)` with `q < 1`, estimate the degree-one Taylor expansion
of the n-th derivative with steps `r` slightly smaller than `q`. The linear
term is too large so must be cancelled by the remainder: thus
`M (n + 1) ≤ r * M (n + 2)`. This propagates the strict inequality, contradicting
boundedness.
-/

omit [Scale] in
private theorem sup_descent (M : ℕ → ℝ) (hn : ∀ n, 0 ≤ M n) (hb : ∀ n, M n ≤ B)
    (h : ∀ n, ∀ r : ℝ, 0 < r → r < 1 →
      r * M (n + 1) ≤ max (M n) (r ^ 2 * M (n + 2))) : M 1 ≤ M 0 := by
  by_contra! hf
  have hpos := (hn 0).trans_lt hf
  obtain ⟨q, hq, hq'⟩ := exists_between ((div_lt_one hpos).mpr hf)
  have hq0 := (div_nonneg (hn _) hpos.le).trans_lt hq
  have step (n) : M n < q * M (n + 1) := by
    induction n with
    | zero => exact (div_lt_iff₀ hpos).mp hq
    | succ n ih =>
      have hp : 0 < M (n + 1) := pos_of_mul_pos_right ((hn n).trans_lt ih) hq0.le
      obtain ⟨r, hr, hrq⟩ := exists_between ((div_lt_iff₀ hp).mpr ih)
      have hr0 := (div_nonneg (hn _) hp.le).trans_lt hr
      have e := (le_max_iff.mp (h n r hr0 (hrq.trans hq'))).resolve_left
        ((div_lt_iff₀ hp).mp hr).not_ge
      rw [sq, mul_assoc, mul_le_mul_iff_right₀ hr0] at e
      exact e.trans_lt (mul_lt_mul_of_pos_right hrq
        (pos_of_mul_pos_right (hp.trans_le e) hr0.le))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq').mul_const B
  rw [zero_mul] at ht
  apply hpos.not_ge
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro n
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb (n + 1)) (pow_nonneg hq0.le n))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (step _).le (pow_nonneg hq0.le _))

private theorem derivative_descent (g : ℕ → X → Y)
    (hr : ∀ n, RegularOn (g n) S) (hu : UniqueDiffOn 𝓡 S)
    (hd : ∀ n, dirDerivWithin S v (g n) = g (n + 1))
    (ht : T ⊆ S) (hp : JetStep T P) (hv : v ∈ P)
    (hb : ∀ n, ∀ y ∈ T, ‖g n y‖ ≤ B) (ha : ∀ y ∈ T, ‖g 0 y‖ ≤ A)
    (hx : x ∈ T) : ‖g 1 x‖ ≤ A := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have : Nonempty T := ⟨⟨x, hx⟩⟩
  let M n := ⨆ y : T, ‖g n y‖
  have hM (n) {y} (hy : y ∈ T) : ‖g n y‖ ≤ M n :=
    le_ciSup (f := fun z : T => ‖g n z‖) ⟨B, forall_mem_range.mpr fun z => hb n z z.2⟩ ⟨y, hy⟩
  apply (hM 1 hx).trans
  refine le_trans ?_ (show M 0 ≤ A from ciSup_le fun y => ha y y.2)
  refine sup_descent M (fun n => (norm_nonneg _).trans (hM n hx))
    (fun n => ciSup_le fun y => hb n y y.2) ?_
  intro n r hr0 hr'
  rw [← le_div_iff₀' hr0]
  apply ciSup_le
  rintro ⟨y, hy⟩
  rw [le_div_iff₀' hr0]
  obtain ⟨t, rfl, hs⟩ := hp y hy v hv r hr0 hr'
  have hlin := (hr n).dc_linearize hu (A := M (n + 2)) (fun s h => ht (hs s h))
  rw [hd, hd] at hlin
  rw [← norm_smul]
  have he := um_sub' (um_sub (hM n (hs _ right_mem_uIcc)) (hM n hy))
    (hlin (fun s h => hM _ (hs s h)))
  rwa [sub_sub_cancel] at he

namespace RegularOn

theorem interp_cds (hf : RegularOn f S) (hu : UniqueDiffOn 𝓡 S)
    (ht : T ⊆ S) (hp : JetStep T P)
    (hb : ∀ y ∈ T, ∀ vs, (∀ v ∈ vs, v ∈ P) → ‖AsymptoticField.cds S vs f y‖ ≤ B)
    (ha : ∀ y ∈ T, ‖f y‖ ≤ A) :
    ∀ y ∈ T, ∀ vs, (∀ v ∈ vs, v ∈ P) → ‖AsymptoticField.cds S vs f y‖ ≤ A := by
  intro y hy vs
  induction vs generalizing y with
  | nil => exact fun _ => ha y hy
  | cons v vs ih =>
    intro hv
    rw [List.forall_mem_cons] at hv
    let g n := AsymptoticField.cds S (List.replicate n v ++ vs) f
    have hd (n) : AsymptoticField.dirDerivWithin S v (g n) = g (n + 1) := by
      simp only [g, List.replicate_succ, List.cons_append, cds_cons]
    suffices ‖g 1 y‖ ≤ A by simpa [g]
    refine derivative_descent g (fun _ => hf.cds hu _) hu hd ht hp hv.1
      (B := B) ?_ (fun x hx => ih x hx hv.2) hy
    intro n x hx
    refine hb x hx _ fun w hw => ?_
    rcases List.mem_append.mp hw with h | h
    · rw [(List.mem_replicate.mp h).2]; exact hv.1
    · exact hv.2 _ h

/-- A bounded jet gets the pointwise bound of the function, by thickness. -/
theorem interp (hf : RegularOn f S) (hs : IsOpen S)
    (ht : T ⊆ S) (hp : JetStep T P)
    (hb : ∀ y ∈ T, JetBound P f y B)
    (ha : ∀ y ∈ T, ‖f y‖ ≤ A) :
    ∀ y ∈ T, JetBound P f y A := by
  refine fun y hy => ⟨(hb y hy).reg, fun vs hv => ?_⟩
  rw [← cds_of_mem_nhds (hs.mem_nhds (ht hy))]
  refine hf.interp_cds hs.uniqueDiffOn ht hp (B := B) ?_ ha y hy vs hv
  intro x hx vs h
  rw [cds_of_mem_nhds (hs.mem_nhds (ht hx))]
  exact (hb x hx).bound vs h

theorem interp_segment (hf : RegularOn f S) (hs : IsOpen S)
    (hseg : ∀ t : 𝓡, 0 ≤ t → ‖t‖ < 1 → x + t • v ∈ S)
    (hb : ∀ t : 𝓡, 0 ≤ t → ‖t‖ < 1 → JetBound {v} f (x + t • v) B)
    (ha : ∀ t : 𝓡, 0 ≤ t → ‖t‖ < 1 → ‖f (x + t • v)‖ ≤ A) :
    ∀ t : 𝓡, 0 ≤ t → ‖t‖ < 1 → JetBound {v} f (x + t • v) A := by
  let T := (fun t => x + t • v) '' {t : 𝓡 | 0 ≤ t ∧ ‖t‖ < 1}
  have hp : JetStep T {v} := by
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩ _ rfl r hr hr'
    have he := norm_cpowN_log hr
    refine ⟨_, he, fun s hs => ⟨t + s, ⟨?_, ?_⟩, by simp only [add_smul, add_assoc]⟩⟩
    · rw [uIcc_of_le (cpowN_pos _).le] at hs
      exact add_nonneg ht hs.1
    · exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
        (max_lt ht' ((dc_norm_step hs).trans_lt (he.trans_lt hr')))
  intro t ht ht'
  refine hf.interp hs ?_ hp (B := B) ?_ ?_ _ ⟨t, ⟨ht, ht'⟩, rfl⟩
  · rintro _ ⟨s, ⟨h, h'⟩, rfl⟩; exact hseg s h h'
  · rintro _ ⟨s, ⟨h, h'⟩, rfl⟩; exact hb s h h'
  · rintro _ ⟨s, ⟨h, h'⟩, rfl⟩; exact ha s h h'

end RegularOn

/-! ### Joint NI with a symbol bound -/

theorem dc_scale_word (hp : P ∈ 𝓝 0) (vs : List X) :
    ∃ c : 𝓡, c ≠ 0 ∧ ∀ w ∈ vs.map (c • ·), w ∈ P := by
  have h : ∀ᶠ c : 𝓡 in 𝓝[≠] 0, ∀ w ∈ vs, c • w ∈ P := by
    apply (eventually_all_finite vs.finite_toSet).mpr
    intro w _
    apply mem_nhdsWithin_of_mem_nhds
    exact (Continuous.tendsto' (f := fun c : 𝓡 => c • w) (by fun_prop) 0 0 (zero_smul ..)) hp
  obtain ⟨c, hc, h⟩ := (eventually_mem_nhdsWithin.and h).exists
  refine ⟨c, hc, fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact h v hv

variable {Z : Type} {Z₀ : ℕ → Type}
variable [Model Z Z₀]
variable {W : Set Z} {g : X → Z → Y}

private theorem NearlyInternalOn.dirDerivWithin_of_second {F : Z → X → Y}
    (hg : NearlyInternalOn (fun p => F p.1 p.2) (W ×ˢ S))
    (hr : ∀ z ∈ W, RegularOn (F z) S)
    (hs : IsOpen S) (hp : JetThick S P) (hv : v ∈ P)
    (hb : ∀ z ∈ W, ∀ x ∈ S, ‖dirDerivWithin univ v (dirDerivWithin univ v (F z)) x‖ ≤ A) :
    NearlyInternalOn (fun p => dirDerivWithin univ v (F p.1) p.2) (W ×ˢ S) := by
  -- Difference quotients converge uniformly since we can step and
  -- the error is uniformly controlled by the second derivative.
  refine ni_limit_secant (f := fun p t => F p.1 (p.2 + t • v)) (A := A)
    (fun t ht => hg.compRight (id.add (.const (t • v))) (fun _ hx => hp _ hx _ hv _ ht)) ?_
  rintro ⟨z, x⟩ ⟨hz, hx⟩ t ht
  rw [zero_smul, add_zero]
  have seg := fun r hr => hp x hx v hv r ((dc_norm_step hr).trans_lt ht)
  exact (hr z hz).quadratic_open hs seg (fun _ hr => hb z hz _ (seg _ hr))

/-- Joint nearly-internality of spatial derivatives from a symbol bound
(positive orders suffice) and thickness. We assume a jet width containing
a neighborhood of zero, so we can take all derivatives after rescaling. -/
theorem NearlyInternalOn.cds_of_pos {F : Z → X → Y}
    (hg : NearlyInternalOn (fun p => F p.1 p.2) (W ×ˢ S))
    (hr : ∀ z ∈ W, RegularOn (F z) S)
    (hs : IsOpen S) (hp : P ∈ 𝓝 0) (hth : JetThick S P)
    (hb : ∀ z ∈ W, ∀ x ∈ S, ∀ vs, (∀ v ∈ vs, v ∈ P) → vs ≠ [] →
      ‖cds univ vs (F z) x‖ ≤ A)
    (vs : List X) :
    NearlyInternalOn (fun p => cds univ vs (F p.1) p.2) (W ×ˢ S) := by
  have aux (vs : List X) (hv : ∀ v ∈ vs, v ∈ P) :
      NearlyInternalOn (fun p => cds univ vs (F p.1) p.2) (W ×ˢ S) := by
    induction vs with
    | nil => exact hg
    | cons v vs ih =>
      rw [List.forall_mem_cons] at hv
      exact (ih hv.2).dirDerivWithin_of_second (F := fun z => cds univ vs (F z))
        (fun z hz => (hr z hz).cds_univ hs vs) hs hth hv.1
        (fun z hz x hx => hb z hz x hx (v :: v :: vs)
          (List.forall_mem_cons.mpr ⟨hv.1, List.forall_mem_cons.mpr hv⟩) (by simp))
  obtain ⟨c, hc, hv⟩ := dc_scale_word hp vs
  refine ((const (c ^ vs.length)⁻¹).smul (aux _ hv)).congr fun p hp => ?_
  dsimp only
  rw [((hr _ hp.1).regAt (hs.mem_nhds hp.2)).cdr.cds_smul_dirs, inv_smul_smul₀ (pow_ne_zero _ hc)]

theorem NearlyInternalOn.cds_cjet_right {f : Z → X → Y}
    (hg : NearlyInternalOn (fun p => f p.1 p.2) (W ×ˢ S))
    (hr : ∀ z ∈ W, RegularOn (f z) S) (hp : P ∈ 𝓝 0) (hth : JetThick S P)
    (hb : ∀ z ∈ W, ∀ x ∈ S, JetBound P (f z) x A) (vs : List X) :
    NearlyInternalOn (fun p => cds univ vs (f p.1) p.2) (W ×ˢ S) :=
  hg.cds_of_pos hr (hth.isOpen hp) hp hth
    (fun z hz x hx ws hw _ => (hb z hz x hx).bound ws hw) vs

theorem NearlyInternalOn.cds_cjet (hg : NearlyInternalOn (fun p => g p.1 p.2) (S ×ˢ W))
    (hr : ∀ z ∈ W, RegularOn (fun x => g x z) S)
    (hs : IsOpen S) (hp : P ∈ 𝓝 0) (hth : JetThick S P)
    (hb : ∀ z ∈ W, ∀ x ∈ S, JetBound P (fun y => g y z) x A)
    (vs : List X) :
    NearlyInternalOn (fun p => cds univ vs (fun x => g x p.2) p.1) (S ×ˢ W) := by
  exact (hg.swapPair.cds_of_pos (F := fun z x => g x z) hr hs hp hth
    (fun z hz x hx ws hw _ => (hb z hz x hx).bound ws hw) vs).swapPair

end

/-! ### Limits

Classical result: uniform convergence of derivatives (plus pointwise convergence
of values) gives convergence to a differentiable limit. As we use MVT along short
segments, the content here is for NI functions and on star-local domains. We ask
just for the Cauchy property in each direction; this also suffices in operator
norm by finite dimensionality.

Hence also regularity in the limit, assuming uniform Cauchy for all derivatives.
Finally, by thickness and derivative interpolation, if we have uniform all-orders
bounds *a priori*, we can relax the convergence hypothesis to uniform convergence
of the values. -/

variable [FiniteDimensional 𝓡 X]
variable {S : Set X} {f : X → Y} {F : ℕ → X → Y}

private theorem cauchyD (hc : ∀ v, UniformCauchySeqOn (fun n => dirDerivWithin S v (F n)) atTop S) :
    UniformCauchySeqOn (fun n => fderivWithin 𝓡 (F n) S) atTop S := by
  let b := Module.finBasis 𝓡 X
  obtain ⟨C, hC, h⟩ := b.exists_opNorm_le (F := Y)
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
  have hd := div_pos (half_pos he) hC
  choose N hN using fun i => Metric.uniformCauchySeqOn_iff.mp (hc (b i)) _ hd
  refine ⟨Finset.univ.sup N, fun m hm n hn x hx => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (h hd.le (fun i => ?_))
    ((mul_div_cancel₀ _ hC.ne').trans_lt (half_lt_self he))
  have hi := Finset.le_sup (f := N) (Finset.mem_univ i)
  have hv := hN i _ (hi.trans hm) _ (hi.trans hn) _ hx
  rw [dist_eq_norm] at hv
  exact hv.le

theorem diff_of_uniformCauchy (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
    (hn : ∀ n, NearlyInternalOn (F n) S) (hd : ∀ n, DifferentiableOn 𝓡 (F n) S)
    (hc : ∀ v, UniformCauchySeqOn (fun n => dirDerivWithin S v (F n)) atTop S)
    (ht : ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    DifferentiableOn 𝓡 f S ∧
      ∀ v, TendstoUniformlyOn (fun n => dirDerivWithin S v (F n)) (dirDerivWithin S v f) atTop S := by
  let D n := fderivWithin 𝓡 (F n) S
  let L x := atTop.limUnder (fun n => D n x)
  have : CompleteSpace Y := ModelVectorSpace.complete
  have hL (x) (hx : x ∈ S) (v : X) : Tendsto (fun n => D n x v) atTop (𝓝 (L x v)) :=
    ((ContinuousLinearMap.apply 𝓡 Y v).continuous.tendsto _).comp
      ((cauchyD hc).cauchySeq hx).tendsto_limUnder
  suffices hh : ∀ x ∈ S, HasFDerivWithinAt f (L x) S x by
    refine ⟨fun x hx => (hh x hx).differentiableWithinAt,
      fun v => (hc v).tendstoUniformlyOn_of_tendsto fun x hx => ?_⟩
    rw [dirDerivWithin, (hh x hx).fderivWithin (hu x hx)]
    exact hL x hx v
  intro x hx
  rw [hasFDerivWithinAt_iff_isLittleO]
  refine .of_bound fun ε he => ?_
  obtain ⟨n, hN⟩ := Metric.uniformCauchySeqOn_iff.mp (cauchyD hc) ε he
  filter_upwards [eventually_mem_nhdsWithin, hs x hx,
    (hd n x hx).hasFDerivWithinAt.isLittleO.bound he] with y hy hseg hr
  apply le_of_tendsto ((((ht y hy).sub (ht x hx)).sub (hL x hx (y - x))).norm)
  filter_upwards [eventually_ge_atTop n] with m hm
  -- The fixed remainder minus a uniformly small remainder.
  let E z := D n z - D m z
  have hE (z) (hz : z ∈ S) : ‖E z (y - x)‖ ≤ ε * ‖y - x‖ := by
    have hb := hN n le_rfl m hm z hz
    rw [dist_eq_norm] at hb
    exact (E z).le_of_opNorm_le hb.le _
  have hD (z) (hz : z ∈ S) : HasFDerivWithinAt (fun z => F n z - F m z) (E z) S z :=
    (hd n z hz).hasFDerivWithinAt.sub (hd m z hz).hasFDerivWithinAt
  rw [← uIcc_of_le zero_le_one] at hseg
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have hb := ((hn n).sub (hn m)).dc_segment hD hseg (fun t ht =>
    um_sub (hE _ (hseg t ht)) (hE x hx))
  simp only [norm_one, one_mul, one_smul, add_sub_cancel, E, D, sub_apply] at hb
  refine le_trans (le_of_eq (congrArg norm ?_)) (um_sub hr hb)
  simp only [D]
  abel

theorem regularOn_of_uniformCauchy (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
    (h : ∀ n, RegularOn (F n) S)
    (hc : ∀ vs, UniformCauchySeqOn (fun n => cds S vs (F n)) atTop S)
    (ht : ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    RegularOn f S ∧ ∀ vs, TendstoUniformlyOn (fun n => cds S vs (F n)) (cds S vs f) atTop S := by
  have hr vs n := (h n).cds hu vs
  have step vs (ht : TendstoUniformlyOn (fun n => cds S vs (F n)) (cds S vs f) atTop S) :=
    diff_of_uniformCauchy hs hu (fun n => (hr vs n).ni) (fun n => (hr vs n).diff)
      (fun v => hc (v :: vs)) (fun _ hx => ht.tendsto_at hx)
  have ht' vs : TendstoUniformlyOn (fun n => cds S vs (F n)) (cds S vs f) atTop S := by
    induction vs with
    | nil => exact (hc []).tendstoUniformlyOn_of_tendsto ht
    | cons v vs ih => exact (step vs ih).2 v
  exact ⟨(regularOn_iff_cds hu).mpr (fun vs =>
    ⟨niOn_of_tendstoUniformlyOn (fun n => (hr vs n).ni) (ht' vs), (step vs (ht' vs)).1⟩), ht'⟩

omit [FiniteDimensional 𝓡 X] in
private theorem open_limit (hs : IsOpen S) (vs : List X)
    (ht : TendstoUniformlyOn (fun n => cds S vs (F n)) (cds S vs f) atTop S) :
    TendstoUniformlyOn (fun n => cds univ vs (F n)) (cds univ vs f) atTop S :=
  (ht.congr (Eventually.of_forall fun _ _ hx => cds_of_mem_nhds (hs.mem_nhds hx) vs)).congr_right
    fun _ hx => cds_of_mem_nhds (hs.mem_nhds hx) vs

theorem regularOn_of_uniformCauchy_open (hs : IsOpen S)
    (h : ∀ n, RegularOn (F n) S)
    (hc : ∀ vs, UniformCauchySeqOn (fun n => cds univ vs (F n)) atTop S)
    (ht : ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    RegularOn f S ∧
      ∀ vs, TendstoUniformlyOn (fun n => cds univ vs (F n)) (cds univ vs f) atTop S := by
  have hc' vs : UniformCauchySeqOn (fun n => cds S vs (F n)) atTop S := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
    obtain ⟨N, h⟩ := Metric.uniformCauchySeqOn_iff.mp (hc vs) ε he
    exact ⟨N, fun n hn m hm x hx => by
      simpa only [cds_of_mem_nhds (hs.mem_nhds hx)] using h n hn m hm x hx⟩
  obtain ⟨hf, hh⟩ := regularOn_of_uniformCauchy (.of_isOpen hs) hs.uniqueDiffOn h hc' ht
  exact ⟨hf, fun vs => open_limit hs vs (hh vs)⟩

variable {P : Set X} {A : ℝ}

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] in
/-- If a sequence is Cauchy in all jet bounds on a neighborhood of directions,
then for each word it is Cauchy in that derivative. Here `S` is the set where
we control differences; `T` can e.g. be `S` or `univ`. -/
theorem uniformCauchy_cds {T : Set X} (hp : P ∈ 𝓝 0)
    (hr : ∀ n x, x ∈ S → CDR (F n) T x)
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ S, ∀ vs, (∀ v ∈ vs, v ∈ P) →
      ‖cds T vs (F n) x - cds T vs (F m) x‖ ≤ ε)
    (vs : List X) :
    UniformCauchySeqOn (fun n => cds T vs (F n)) atTop S := by
  obtain ⟨c, hc', hv⟩ := dc_scale_word hp vs
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
  have hp := norm_pos_iff.mpr (pow_ne_zero vs.length hc')
  have he' := mul_pos hp he
  obtain ⟨N, hN⟩ := hc _ (half_pos he')
  refine ⟨N, fun n hn m hm x hx => ?_⟩
  rw [dist_eq_norm, ← mul_lt_mul_iff_right₀ hp, ← norm_smul, smul_sub,
    ← (hr n x hx).cds_smul_dirs, ← (hr m x hx).cds_smul_dirs]
  exact (hN n hn m hm x hx _ hv).trans_lt (half_lt_self he')

theorem regularOn_limit_jetNorm (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
    (hp : P ∈ 𝓝 0) (hstep : JetStep S P)
    (h : ∀ n, RegularOn (F n) S)
    (hj : ∀ n x, x ∈ S → ∀ vs, (∀ v ∈ vs, v ∈ P) → ‖cds S vs (F n) x‖ ≤ A)
    (ht : TendstoUniformlyOn F f atTop S) :
    RegularOn f S ∧
      (∀ x ∈ S, ∀ vs, (∀ v ∈ vs, v ∈ P) → ‖cds S vs f x‖ ≤ A) ∧
      ∀ vs, TendstoUniformlyOn (fun n => cds S vs (F n)) (cds S vs f) atTop S := by
  suffices hc : ∀ vs, UniformCauchySeqOn (fun n => cds S vs (F n)) atTop S by
    obtain ⟨hf, hh⟩ := regularOn_of_uniformCauchy hs hu h hc (fun _ hx => ht.tendsto_at hx)
    exact ⟨hf, fun x hx vs hv => le_of_tendsto ((hh vs).tendsto_at hx).norm
      (Eventually.of_forall fun n => hj n x hx vs hv), hh⟩
  apply uniformCauchy_cds hp (fun n x hx => (h n).cdr hu hx)
  intro ε he
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp ht.uniformCauchySeqOn ε he
  refine ⟨N, fun n hn m hm x hx vs hv => ?_⟩
  rw [← ((h n).cdr hu hx).cds_sub ((h m).cdr hu hx)]
  refine ((h n).sub (h m)).interp_cds hu Subset.rfl hstep (B := A) ?_ ?_ x hx _ hv
  · intro y hy l hl
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    rw [((h n).cdr hu hy).cds_sub ((h m).cdr hu hy)]
    exact um_sub (hj n y hy l hl) (hj m y hy l hl)
  · intro y hy
    rw [← dist_eq_norm]
    exact (hN n hn m hm y hy).le

/-- Passage to uniform limits with bounded jets. -/
theorem regularOn_limit_cjet (hs : IsOpen S) (hp : P ∈ 𝓝 0) (hstep : JetStep S P)
    (h : ∀ n, RegularOn (F n) S) (hj : ∀ n, ∀ x ∈ S, JetBound P (F n) x A)
    (ht : TendstoUniformlyOn F f atTop S) :
    RegularOn f S ∧ (∀ x ∈ S, JetBound P f x A) ∧
      ∀ vs, TendstoUniformlyOn (fun n => cds univ vs (F n)) (cds univ vs f) atTop S := by
  obtain ⟨hf, hb, hh⟩ := regularOn_limit_jetNorm (.of_isOpen hs) hs.uniqueDiffOn hp hstep h
    (A := A) (fun n x hx vs hv => by
      rw [cds_of_mem_nhds (hs.mem_nhds hx)]
      exact (hj n x hx).bound vs hv) ht
  refine ⟨hf, fun x hx => ⟨hf.regAt (hs.mem_nhds hx), fun vs hv => ?_⟩,
    fun vs => open_limit hs vs (hh vs)⟩
  rw [← cds_of_mem_nhds (hs.mem_nhds hx)]
  exact hb x hx vs hv

end AsymptoticField

end

end OAI.Analysis
