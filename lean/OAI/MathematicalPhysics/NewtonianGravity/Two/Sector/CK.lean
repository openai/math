module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sector.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic

import OAI.MathematicalPhysics.NewtonianGravity.Two.Watson
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Exponential accuracy by Cauchy iteration (W4)

Analytic system (at the origin) for `y=(h,n)`, prime denoting `d/dp`:

    h = Φ(y, u, D² y'),   n' = Ψ(u, y),   n(w) = b,

where `u=(x,p)`, `x=(w,m)` includes parameters and `D=(p²-w²)/2`.
Assume `Φ(y,0,0)=0` near `y=0`. For `|w|<8ρ`, use `p`-disks
of decreasing radius between `16ρ` and `8ρ`. Thanks to the `D²`,
a Cauchy loss of a large constant times `ρ^4` in radius suffices for
the iteration step to be contracting. We can take order `ρ⁻³` steps, giving
exponential accuracy (`CK.solve`).

This will be used with `h` a loop, to approximate directly a trajectory
profile rather than a normal form, after elimination of the mean action
component.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sector

open scoped CB OAI.MathematicalPhysics.NewtonianGravity.FastNormed

public lemma snd_deriv {E F : Type} [CB E] [CB F] {f : ℂ → E × F} {f' z}
    (h : HasDerivAt f f' z) : HasDerivAt (fun t => (f t).2) f'.2 z :=
  (ContinuousLinearMap.snd ℂ E F).hasFDerivAt.comp_hasDerivAt z h

/-! ## Integrals -/

variable {E F : Type} [CB E] [CB F]

private def average (f : ℂ → F) := ∫ t : ℝ in 0..1, f t

private theorem hol_average (f : E × ℂ → F) {x : E}
    (h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, AnalyticAt ℂ f (x, t)) :
    AnalyticAt ℂ (fun y => average (fun z => f (y, z))) x := by
  have hc : Continuous (fun p : E × ℝ => (p.1, (p.2 : ℂ))) :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  obtain ⟨s, v, hs, -, hxs, hv, sub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x))
      (isCompact_uIcc (a := (0 : ℝ)) (b := 1))
      ((isOpen_analyticAt ℂ f).preimage hc)
      (by rintro ⟨y, t⟩ ⟨(rfl : y = x), ht⟩; exact h _ ht)
  have hs' {y} (hy : y ∈ s) {t} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      AnalyticAt ℂ f (y, t) := sub (show (y, t) ∈ s ×ˢ v from ⟨hy, hv ht⟩)
  refine AnalyticOnNhd.intervalIntegral (f := fun y t => f (y, t)) hs ?_ ?_ x (hxs rfl)
  · exact fun _p hp =>
      ((hs' hp.1 hp.2).continuousAt.comp_of_eq hc.continuousAt rfl).continuousWithinAt
  · intro t ht y hy
    apply DifferentiableAt.differentiableWithinAt
    cd [hs' hy ht]

private def along (w p z : ℂ) := w + z * (p - w)

private lemma segment {w p : ℂ} {R t : ℝ} (hw : ‖w‖ < R) (hp : ‖p‖ < R)
    (ht : t ∈ uIcc 0 1) : ‖along w p t‖ < R :=
  mem_ball_zero_iff.mp <| (convex_ball (0 : ℂ) R).add_smul_sub_mem
    (mem_ball_zero_iff.mpr hw) (mem_ball_zero_iff.mpr hp)
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)

private def prim (f : ℂ → F) (w p : ℂ) :=
  (p - w) • average (fun z => f (along w p z))

private lemma prim_self (f : ℂ → F) (w : ℂ) : prim f w w = 0 := by
  rw [prim, sub_self, zero_smul]

private lemma prim_eq {f g : ℂ → F} {R : ℝ} {w p : ℂ}
    (hc : ∀ z : ℂ, ‖z‖ < R → ContinuousAt f z)
    (hg : ∀ z : ℂ, ‖z‖ < R → HasDerivAt g (f z) z)
    (hw : ‖w‖ < R) (hp : ‖p‖ < R) :
    prim f w p = g p - g w := by
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => along w p r) (p - w) t := by
    apply HasDerivAt.comp_ofReal
    unfold along
    simpa only [one_mul] using
      (((hasDerivAt_id' _).mul_const (p - w)).const_add w)
  rw [prim, average, ← intervalIntegral.integral_smul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => g (along w p t))]
  · simp only [along, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_mul,
      add_zero, add_sub_cancel]
  · intro t ht
    exact HasDerivAt.scomp (h := fun t => along w p t) t
      (hg _ (segment hw hp ht)) (hd t)
  · apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (continuousAt_const.smul
      ((hc _ (segment hw hp ht)).comp_of_eq (hd t).continuousAt rfl)).continuousWithinAt

private lemma prim_deriv {f : ℂ → F} {R : ℝ} {w p : ℂ}
    (hf : ∀ z, ‖z‖ < R → AnalyticAt ℂ f z) (hw : ‖w‖ < R) (hp : ‖p‖ < R) :
    HasDerivAt (prim f w) (f p) p := by
  have : DifferentiableOn ℂ f (ball 0 R) := fun z hz =>
    (hf z (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
  obtain ⟨g, hg⟩ := this.isExactOn_ball
  have dg z (hz : ‖z‖ < R) : HasDerivAt g (f z) z := hg z (mem_ball_zero_iff.mpr hz)
  refine ((dg p hp).sub_const (g w)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hp)] with z hz
  exact prim_eq (fun t ht => (hf t ht).continuousAt) dg hw (mem_ball_zero_iff.mp hz)

/-- A division lemma for use later. -/
public lemma divide {f : E × ℂ → F} (h : AnalyticAt ℂ f 0) :
    ∃ g : E × ℂ → F, AnalyticAt ℂ g 0 ∧
      ∀ᶠ p in 𝓝 0, p.2 • g p = f p - f (p.1, 0) := by
  let d (q : E × ℂ) := deriv (fun z => f (q.1, z)) q.2
  have hd (q) (hq : AnalyticAt ℂ f q) : AnalyticAt ℂ d q := by
    unfold d
    cd [hq]
  let k (q : (E × ℂ) × ℂ) := d (q.1.1, along 0 q.1.2 q.2)
  refine ⟨_, hol_average k ?_, ?_⟩
  · intro t _
    unfold k along
    cd [hd 0 h]
    simp
  obtain ⟨R, hR, hr⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  filter_upwards [ball_mem_nhds (0 : E × ℂ) hR] with ⟨e, z⟩ hz
  obtain ⟨he, hz⟩ : ‖e‖ < R ∧ ‖z‖ < R := max_lt_iff.mp (mem_ball_zero_iff.mp hz)
  have hf (t) (ht : ‖t‖ < R) : AnalyticAt ℂ f (e, t) :=
    hr (mem_ball_zero_iff.mpr (max_lt he ht))
  have hc (t) (ht : ‖t‖ < R) : AnalyticAt ℂ (fun u => d (e, u)) t := by
    cd [hd _ (hf t ht)]
  have dg (t) (ht : ‖t‖ < R) : HasDerivAt (fun u => f (e, u)) (d (e, t)) t := by
    apply DifferentiableAt.hasDerivAt
    cd [hf t ht]
  have a := prim_eq (fun t ht => (hc t ht).continuousAt) dg
    (w := 0) (by rwa [norm_zero]) hz
  rw [prim, sub_zero] at a
  exact a

/-! ## Local bounds -/

private lemma lip {H : Type} [CB H] {f : E × F → H} (hf : AnalyticAt ℂ f 0)
    (hz : ∀ᶠ x in 𝓝 0, f (x, 0) = 0) :
    ∃ K : ℝ, ∃ r > 0, ∀ z z' : E × F, ‖z‖ ≤ r → ‖z'‖ ≤ r →
      dist (f z) (f z') ≤ dist z.1 z'.1 / 4 + K * dist z.2 z'.2 := by
  let L := fderiv ℂ f 0
  have h (x) : L (x, 0) = 0 := by
    have h := OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.diffEq ℂ
      (show (fun y => f (y, 0)) =ᶠ[𝓝 0] fun _ => 0 from hz) x
    fd [hf] at h
    · exact h
    · rfl
  have bound := hf.hasStrictFDerivAt.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp bound
  refine ⟨‖L‖ + 1 / 4, r, hr, fun z z' hz hz' => ?_⟩
  have a : ‖f z - f z' - L (z - z')‖ ≤ 1 / 4 * ‖z - z'‖ :=
    hb (show (z, z') ∈ closedBall 0 r from mem_closedBall_zero_iff.mpr (max_le hz hz'))
  have b : ‖L (z - z')‖ ≤ ‖L‖ * dist z.2 z'.2 := by
    have : z - z' = (z.1 - z'.1, 0) + (0, z.2 - z'.2) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    rw [this, map_add, h, zero_add, dist_eq_norm]
    refine (L.le_opNorm _).trans ?_
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  rw [← dist_eq_norm z z', Prod.dist_eq] at a
  est [a, b]

/-! ## System -/

@[expose] public section

/-- The system of analytic germs (see header). `Φ` takes arguments grouped
as `(y,u,D²y')`, `Ψ` as `(u,y)`, with `u=(x,p)`. -/
structure CK (M H B : Type) [CB M] [CB H] [CB B] where
  Φ : (H × B) × ((ℂ × M) × ℂ) × (H × B) → H
  Ψ : ((ℂ × M) × ℂ) × H × B → B
  holΦ : AnalyticAt ℂ Φ 0
  holΨ : AnalyticAt ℂ Ψ 0
  nil : ∀ᶠ y in 𝓝 0, Φ (y, 0) = 0

end

namespace CK

public abbrev Family (M H B : Type) := (((ℂ × M) × B) × ℂ) → H × B

variable {M H B : Type} [CB M] [CB H] [CB B] (S : CK M H B)

/-- Accuracy `ε` of both equations. -/
@[expose] public def Approx (u : (ℂ × M) × ℂ) (y dy : H × B) (ε : ℝ) : Prop :=
  dist (S.Φ (y, u, D u.1.1 u.2 ^ 2 • dy)) y.1 ≤ ε ∧ dist dy.2 (S.Ψ (u, y)) ≤ ε

private structure Patch where
  A : ℝ
  r : ℝ
  big : 1 ≤ A
  pos : 0 < r
  le_one : r ≤ 1
  holΦ z : ‖z‖ ≤ r → AnalyticAt ℂ S.Φ z
  holΨ z : ‖z‖ ≤ r → AnalyticAt ℂ S.Ψ z
  lipΦ z z' : ‖z‖ ≤ r → ‖z'‖ ≤ r →
    dist (S.Φ z) (S.Φ z') ≤ dist z.1 z'.1 / 4 + A * dist z.2 z'.2
  lipΨ z z' : ‖z‖ ≤ r → ‖z'‖ ≤ r → dist (S.Ψ z) (S.Ψ z') ≤ A * dist z z'
  normΨ z : ‖z‖ ≤ r → ‖S.Ψ z‖ ≤ A

private lemma patch {η : ℝ} (hη : 0 < η) : ∃ P : Patch S, P.r ≤ η := by
  obtain ⟨K, s, hs, hl⟩ := lip S.holΦ S.nil
  obtain ⟨L, U, hU, hl'⟩ := S.holΨ.hasStrictFDerivAt.exists_lipschitzOnWith
  let A := max (‖S.Ψ 0‖ + 1) (max K (L : ℝ))
  have hA : ‖S.Ψ 0‖ + 1 ≤ A := le_max_left _ _
  obtain ⟨t, ht, ht'⟩ := nhds_basis_closedBall.mem_iff.mp S.holΦ.eventually_analyticAt
  have h : ∀ᶠ z in 𝓝 0, AnalyticAt ℂ S.Ψ z ∧ ‖S.Ψ z‖ ≤ A ∧ z ∈ U :=
    S.holΨ.eventually_analyticAt.and
      ((S.holΨ.continuousAt.norm.eventually (ge_mem_nhds (by est [hA]))).and hU)
  obtain ⟨u, hu, hu'⟩ := nhds_basis_closedBall.mem_iff.mp h
  let r := min (min s t) (min u (min η 1))
  obtain ⟨⟨hrs, hrt⟩, hru, hrη, hr1⟩ :=
    show (r ≤ s ∧ r ≤ t) ∧ r ≤ u ∧ r ≤ η ∧ r ≤ 1 from by
      simp only [← le_min_iff]
      exact le_rfl
  have use z (hz : ‖z‖ ≤ r) : AnalyticAt ℂ S.Ψ z ∧ ‖S.Ψ z‖ ≤ A ∧ z ∈ U :=
    hu' (mem_closedBall_zero_iff.mpr (hz.trans hru))
  refine ⟨⟨A, r, by est [hA], by unfold r; positivity, hr1, ?_,
    fun z hz => (use z hz).1, ?_, ?_, fun z hz => (use z hz).2.1⟩, hrη⟩
  · exact fun z hz => ht' (mem_closedBall_zero_iff.mpr (hz.trans hrt))
  · intro z z' hz hz'
    apply (hl z z' (hz.trans hrs) (hz'.trans hrs)).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left _ _)) dist_nonneg)
  · intro z z' hz hz'
    exact (hl'.dist_le_mul z (use z hz).2.2 z' (use z' hz').2.2).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) dist_nonneg)

/-! ## The iteration -/

private def weight (f : Family M H B) (z : ((ℂ × M) × B) × ℂ) :=
  D z.1.1.1 z.2 ^ 2 • deriv (fun p => f (z.1, p)) z.2

private def slow (f : Family M H B) (z) :=
  S.Ψ ((z.1.1, z.2), f z)

private def update (f : Family M H B) : Family M H B := fun z =>
  (S.Φ (f z, (z.1.1, z.2), weight f z),
   z.1.2 + prim (fun p => slow S f (z.1, p)) z.1.1.1 z.2)

private def iter (n : ℕ) : Family M H B := (update S)^[n] (fun _ => 0)

private lemma step (n : ℕ) : iter S (n + 1) = update S (iter S n) :=
  Function.iterate_succ_apply' ..

private lemma root (f : Family M H B) (x : ℂ × M) (b : B) :
    (update S f ((x, b), x.1)).2 = b := by
  simp only [update, prim_self, add_zero]

variable {S}

-- Constant for the Cauchy loss; step contraction with factor 1/2.
private def gain (A : ℝ) := 4 * 16 ^ 4 * A

private structure Regime (P : Patch S) (x : ℂ × M) (b : B) (ρ h : ℝ) : Prop where
  pos : 0 < ρ
  loss : h = gain P.A * ρ ^ 4
  speed : ‖x.1‖ < 8 * ρ
  sx : P.A * ‖x‖ ≤ P.r / 4
  sb : ‖b‖ ≤ P.r / 2
  small : P.A * (16 * ρ) ≤ P.r / 4

private structure Good (P : Patch S) (x : ℂ × M) (b : B) (ρ h R : ℝ)
    (f : Family M H B) : Prop extends Regime P x b ρ h where
  low : 8 * ρ ≤ R
  high : R ≤ 16 * ρ
  hol {p} : ‖p‖ < R → AnalyticAt ℂ f ((x, b), p)
  norm {p} : ‖p‖ < R → ‖f ((x, b), p)‖ ≤ P.r

variable {P : Patch S} {x : ℂ × M} {b : B} {ρ h R : ℝ}
  {f g : Family M H B} {p : ℂ}

private lemma gain_pos {A : ℝ} (h : 1 ≤ A) : 0 < gain A := by
  unfold gain
  est [h]

private lemma Regime.hp (HR : Regime P x b ρ h) : 0 < h := by
  rw [HR.loss]
  exact mul_pos (gain_pos P.big) (pow_pos HR.pos _)

namespace Good

variable (hf : Good P x b ρ h R f)
include hf

private lemma w : ‖x.1‖ < R := hf.speed.trans_le hf.low

private lemma small_u (hp : ‖p‖ < R) : P.A * ‖(x, p)‖ ≤ P.r / 4 := by
  rw [Prod.norm_mk]
  est [hf.sx, hp.trans_le hf.high, hf.small, P.big]

private lemma smallΨ (hp : ‖p‖ < R) : ‖((x, p), f ((x, b), p))‖ ≤ P.r :=
  max_le (by est [hf.small_u hp, P.big]) (hf.norm hp)

private lemma less (hp : ‖p‖ < R - h) : ‖p‖ < R :=
  hp.trans (sub_lt_self R hf.hp)

/-- The scaled Cauchy estimate costs `1/(4A)` with this disk loss. -/
private lemma cauchy {d : ℂ → E} {C : ℝ}
    (hd : ∀ z, ‖z‖ < R → DifferentiableAt ℂ d z)
    (hC : ∀ z, ‖z‖ < R → ‖d z‖ ≤ C) (hp : ‖p‖ < R - h) :
    P.A * ‖D x.1 p ^ 2 • deriv d p‖ ≤ C / 4 := by
  have hz {z} (hz : z ∈ closedBall p h) : ‖z‖ < R := by
    est [hp, mem_closedBall.mp hz]
  have est1 : ‖deriv d p‖ ≤ C / h := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hf.hp
      (DifferentiableOn.diffContOnCl ?_) (fun z h => hC z (hz (sphere_subset_closedBall h)))
    exact fun z h =>
      (hd z (hz (closure_ball_subset_closedBall h))).differentiableWithinAt
  have hD : ‖D x.1 p‖ ≤ (16 * ρ) ^ 2 := by
    rw [D, norm_div, Complex.norm_ofNat]
    apply (div_le_div_of_nonneg_right (norm_sub_le ..) (by norm_num)).trans
    rw [norm_pow, norm_pow]
    est [(hf.less hp).trans_le hf.high, hf.w.trans_le hf.high]
  have : P.A * ‖D x.1 p‖ ^ 2 ≤ h / 4 := by
    rw [hf.loss, gain]
    est [hD, P.big]
  rw [norm_smul, norm_pow, ← mul_assoc]
  est [this, est1, hf.hp]

private lemma slice {p} (hp : ‖p‖ < R) :
    DifferentiableAt ℂ (fun z => f ((x, b), z)) p := by
  cd [hf.hol hp]

private lemma small_v (hp : ‖p‖ < R - h) :
    P.A * ‖((x, p), weight f ((x, b), p))‖ ≤ P.r / 4 := by
  have hv : P.A * ‖weight f ((x, b), p)‖ ≤ P.r / 4 :=
    hf.cauchy (fun _ => hf.slice) (fun _ => hf.norm) hp
  rw [Prod.norm_mk]
  est [hv, hf.small_u (hf.less hp)]

private lemma smallΦ (hp : ‖p‖ < R - h) :
    ‖(f ((x, b), p), (x, p), weight f ((x, b), p))‖ ≤ P.r :=
  max_le (hf.norm (hf.less hp)) (by est [hf.small_v hp, P.big])

/-! ### Behavior of one step -/

private lemma slow_hol (hp : ‖p‖ < R) : AnalyticAt ℂ (slow S f) ((x, b), p) := by
  unfold slow
  cd [P.holΨ _ (hf.smallΨ hp), hf.hol hp]

private lemma slow_d (hp : ‖p‖ < R) :
    HasDerivAt (fun z => (update S f ((x, b), z)).2) (slow S f ((x, b), p)) p := by
  have hs z (hz : ‖z‖ < R) : AnalyticAt ℂ (fun u => slow S f ((x, b), u)) z := by
    cd [hf.slow_hol hz]
  exact (prim_deriv hs hf.w hp).const_add b

private lemma next_hol (hp : ‖p‖ < R - h) :
    AnalyticAt ℂ (update S f) ((x, b), p) := by
  unfold update
  apply AnalyticAt.prod
  · have hw : AnalyticAt ℂ (weight f) ((x, b), p) := by
      unfold weight D
      cd [hf.hol (hf.less hp)]
    cd [P.holΦ _ (hf.smallΦ hp), hf.hol (hf.less hp), hw]
  · apply AnalyticAt.add (by cd)
    apply AnalyticAt.smul (by cd)
    refine hol_average (x := ((x, b), p))
      (fun q => slow S f (q.1.1, along q.1.1.1.1 q.1.2 q.2)) ?_
    intro t ht
    unfold along
    cd [hf.slow_hol (segment hf.w (hf.less hp) ht)]
    rfl

private lemma mvt {d d' : ℂ → E} {C : ℝ}
    (hd : ∀ z, ‖z‖ < R → HasDerivAt d (d' z) z)
    (hC : ∀ z, ‖z‖ < R → ‖d' z‖ ≤ C) (hp : ‖p‖ < R) :
    ‖d p‖ ≤ ‖d x.1‖ + C * ‖p - x.1‖ := by
  have a := (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z (mem_ball_zero_iff.mp hz)).hasDerivWithinAt)
    (fun z hz => hC z (mem_ball_zero_iff.mp hz))
    (mem_ball_zero_iff.mpr hf.w) (mem_ball_zero_iff.mpr hp)
  est [a]

private lemma length (hp : ‖p‖ < R) : P.A * ‖p - x.1‖ ≤ P.r / 2 := by
  est [hf.small, hp.trans_le hf.high, hf.w.trans_le hf.high, P.big]

private lemma next_norm (hp : ‖p‖ < R - h) :
    ‖update S f ((x, b), p)‖ ≤ P.r := by
  apply max_le
  · have hz : S.Φ 0 = 0 := S.nil.self_of_nhds
    have hb := P.lipΦ _ 0 (hf.smallΦ hp) (by rw [norm_zero]; exact P.pos.le)
    simp only [hz, Prod.fst_zero, Prod.snd_zero, dist_zero_right] at hb
    apply hb.trans
    est [hf.norm (hf.less hp), hf.small_v hp]
  · have hb := hf.mvt (fun z => hf.slow_d)
      (fun z hz => P.normΨ _ (hf.smallΨ hz)) (hf.less hp)
    rw [root] at hb
    est [hb, hf.sb, hf.length (hf.less hp)]

private lemma next {R' : ℝ} (hR : R' = R - h) (low : 8 * ρ ≤ R') :
    Good P x b ρ h R' (update S f) := by
  subst R'
  exact ⟨hf.toRegime, low, (sub_le_self R hf.hp.le).trans hf.high, hf.next_hol, hf.next_norm⟩

variable (hg : Good P x b ρ h R g)
include hg

private lemma slow_lip (hp : ‖p‖ < R) :
    dist (slow S f ((x, b), p)) (slow S g ((x, b), p)) ≤
      P.A * dist (f ((x, b), p)) (g ((x, b), p)) := by
  refine (P.lipΨ _ _ (hf.smallΨ hp) (hg.smallΨ hp)).trans ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]

private lemma contract {δ : ℝ}
    (hδ : ∀ z, ‖z‖ < R → dist (f ((x, b), z)) (g ((x, b), z)) ≤ δ)
    (hp : ‖p‖ < R - h) :
    dist (update S f ((x, b), p)) (update S g ((x, b), p)) ≤ δ / 2 := by
  have hp' := hf.less hp
  rw [Prod.dist_eq]
  apply max_le
  · have hv : P.A * dist (weight f ((x, b), p)) (weight g ((x, b), p)) ≤ δ / 4 := by
      unfold weight
      rw [dist_eq_norm, ← smul_sub, ← deriv_fun_sub (hf.slice hp') (hg.slice hp')]
      exact hf.cauchy (fun z hz => (hf.slice hz).sub (hg.slice hz))
        (fun z hz => by rw [← dist_eq_norm]; exact hδ z hz) hp
    apply (P.lipΦ _ _ (hf.smallΦ hp) (hg.smallΦ hp)).trans
    dsimp only
    nth_rw 2 [Prod.dist_eq]
    rw [dist_self, max_eq_right dist_nonneg]
    est [hv, hδ p hp']
  · rw [dist_eq_norm]
    apply (hf.mvt (fun z hz => (hf.slow_d hz).fun_sub (hg.slow_d hz))
      (C := P.A * δ) ?_ hp').trans
    · rw [root, root, sub_self, norm_zero]
      have hδ0 := dist_nonneg.trans (hδ p hp')
      est [hf.length hp', hδ0, P.le_one]
    · intro z hz
      rw [← dist_eq_norm]
      exact (hf.slow_lip hg hz).trans
        (mul_le_mul_of_nonneg_left (hδ z hz) (by est [P.big]))

end Good

/-! ## Many steps -/

namespace Regime

variable (hr : Regime P x b ρ h)
include hr

private lemma good (n : ℕ) (lo : 8 * ρ ≤ R) (hi : R + n * h ≤ 16 * ρ) :
    Good P x b ρ h R (iter S n) := by
  induction n generalizing R with
  | zero =>
    change Good _ _ _ _ _ _ (fun _ => 0)
    exact ⟨hr, lo, by simpa using hi, fun _ => analyticAt_const,
      fun _ => by rw [norm_zero]; exact P.pos.le⟩
  | succ n ih =>
    rw [step]
    rw [Nat.cast_succ] at hi
    refine (ih (R := R + h) ?_ ?_).next (add_sub_cancel_right R h).symm lo
    · est [lo, hr.hp]
    · est [hi]

private lemma succ (n : ℕ) (lo : 8 * ρ ≤ R) (hi : R + (n + 1 : ℝ) * h ≤ 16 * ρ)
    (hp : ‖p‖ < R) :
    dist (iter S (n + 1) ((x, b), p)) (iter S n ((x, b), p)) ≤ (1 / 2) ^ n := by
  induction n generalizing R p with
  | zero =>
    rw [pow_zero, show iter S 0 = fun _ => 0 from rfl, dist_zero_right]
    exact ((hr.good _ lo (by rwa [Nat.cast_add, Nat.cast_one])).norm hp).trans P.le_one
  | succ n ih =>
    conv_lhs =>
      lhs
      rw [step S (n + 1)]
    conv_lhs =>
      rhs
      rw [step S n]
    rw [Nat.cast_succ] at hi
    have lo' : 8 * ρ ≤ R + h := by est [lo, hr.hp]
    have hi' : R + h + (n + 1 : ℝ) * h ≤ 16 * ρ := by est [hi]
    rw [pow_succ, mul_one_div]
    exact (hr.good _ lo' (by rwa [Nat.cast_add, Nat.cast_one])).contract
      (hr.good n lo' (by est [hi', hr.hp])) (fun z => ih lo' hi')
      (by rwa [add_sub_cancel_right])

private lemma approx (n : ℕ) (lo : 8 * ρ ≤ R) (hi : R + ((n : ℝ) + 1 + 1) * h ≤ 16 * ρ)
    (hp : ‖p‖ < R) {ε : ℝ} (he : P.A * (1 / 2) ^ n ≤ ε) :
    let F := iter S (n + 1)
    AnalyticAt ℂ F ((x, b), p) ∧ ‖F ((x, b), p)‖ ≤ P.r ∧
    ∃ dy, HasDerivAt (fun z => F ((x, b), z)) dy p ∧
      S.Approx (x, p) (F ((x, b), p)) dy ε := by
  have hi' : R + (n + 1 : ℝ) * h ≤ 16 * ρ := by est [hi, hr.hp]
  have gf := hr.good n lo (by est [hi', hr.hp])
  have g := hr.good (n + 1) lo (by rwa [Nat.cast_add, Nat.cast_one])
  have hd := (g.slice hp).hasDerivAt
  refine ⟨g.hol hp, g.norm hp, _, hd, ?_, ?_⟩
  · have a := hr.succ (n + 1) lo (by rwa [Nat.cast_add, Nat.cast_one]) hp
    rw [step S (n + 1), pow_succ, Prod.dist_eq] at a
    refine (le_of_max_le_left a).trans ?_
    est [he, P.big, pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
  · have hd' : HasDerivAt (fun z => (iter S (n + 1) ((x, b), z)).2)
        (slow S (iter S n) ((x, b), p)) p := by
      rw [step]
      exact gf.slow_d hp
    rw [(snd_deriv hd).unique hd', dist_comm]
    exact (g.slow_lip gf hp).trans ((mul_le_mul_of_nonneg_left (hr.succ n lo hi' hp)
      (by est [P.big])).trans he)

end Regime

private lemma count {K A : ℝ} (hK : 0 < K) (hA : 1 ≤ A) :
    ∃ d > 0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ n : ℕ,
      8 * ρ + (n + 1 + 1 : ℝ) * (K * ρ ^ 4) ≤ 16 * ρ ∧
      A * (1 / 2) ^ n ≤ Real.exp (-d / ρ ^ 3) := by
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have ht : Tendsto (fun ρ => K * ρ ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero] using
      ((show Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0)
        from tendsto_id.mono_left nhdsWithin_le_nhds).pow 3).const_mul K
  have hβ := div_pos hl hK
  refine ⟨_, half_pos hβ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ht.eventually (ge_mem_nhds zero_lt_one),
    Watson.decay.absorb (m := 3) (by decide) (half_lt_self hβ) A]
    with ρ (hp : 0 < ρ) hs ha
  let n := ⌈(K * ρ ^ 3)⁻¹⌉₊
  have hi : n < (K * ρ ^ 3)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨n, ?_, (mul_le_mul_of_nonneg_left ?_ (by est [hA])).trans ha⟩
  · have hx : 0 < K * ρ ^ 3 := by positivity
    have : (n + 1 + 1 : ℝ) * (K * ρ ^ 3) ≤ 8 := by
      generalize K * ρ ^ 3 = x at hs hi hx ⊢
      est [hs, hi, hx]
    est [this, hp]
  · have hlo : (K * ρ ^ 3)⁻¹ ≤ n := Nat.le_ceil _
    have h : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [h, ← Real.exp_nat_mul, Watson.decay, Real.exp_le_exp]
    est [hlo, hl]

variable (S)

/-- Approximate solution with exponential accuracy. -/
public theorem solve (η : ℝ) (hη : 0 < η) :
    ∃ d > 0, ∃ r > 0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ F : Family M H B,
      ∀ (x : ℂ × M) (b : B), ‖x.1‖ < 8 * ρ → ‖x.2‖ < r → ‖b‖ < r →
        (F ((x, b), x.1)).2 = b ∧
        ∀ p : ℂ, ‖p‖ < 8 * ρ →
          AnalyticAt ℂ F ((x, b), p) ∧ ‖F ((x, b), p)‖ ≤ η ∧
          ∃ dy, HasDerivAt (fun z => F ((x, b), z)) dy p ∧
            S.Approx (x, p) (F ((x, b), p)) dy (Real.exp (-d / ρ ^ 3)) := by
  obtain ⟨P, hP⟩ := patch S hη
  obtain ⟨d, hd, hev⟩ := count (gain_pos P.big) P.big
  let r := P.r / 4 / P.A
  have rp : 0 < r := by unfold r; est [P.pos, P.big]
  refine ⟨d, hd, r, rp, ?_⟩
  have hs : r * P.A ≤ P.r / 4 := by unfold r; est [P.big]
  filter_upwards [hev, Ioc_mem_nhdsGT (show 0 < r / 16 by positivity)]
    with ρ ⟨n, hi, he⟩ ⟨hρ, hρ'⟩
  refine ⟨iter S (n + 1), fun x b hw hm hb => ?_⟩
  constructor
  · rw [step, root]
  have hr : Regime P x b ρ (gain P.A * ρ ^ 4) := by
    have hx : ‖x‖ ≤ r := max_le (by est [hρ', hw]) hm.le
    exact ⟨hρ, rfl, hw, by est [hx, hs, P.big], by est [hb, hs, P.big],
      by est [hρ', hs, P.big]⟩
  intro p hp
  obtain ⟨a, g, c⟩ := hr.approx n le_rfl hi hp he
  exact ⟨a, g.trans hP, c⟩

end CK
end OAI.MathematicalPhysics.NewtonianGravity.Two.Sector
