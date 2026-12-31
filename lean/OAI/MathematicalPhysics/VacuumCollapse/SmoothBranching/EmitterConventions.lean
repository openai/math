module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsAJ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Convex.Continuous

/-!
# Jacobi exponent: independence of conventions (Ia3.1)

See `Obs.Conventions` below. Applies on *every* final null geodesic per `Obs.Jacobi`,
not just the maximizing ray. No maximality or vacuum needed.

Compared with `Lor.j` (`Obs.AJ`), allow:
* replacing the geodesic by one with the same tail, including changes of starting
  point and of affine units;
* changing the initial norm to any norm on screen data (position + velocity),
  described in any initial orthonormal screen basis.

Screen data use normal representatives as in `Emitter.Screen.Defs`. We differentiate
forward. Thus for norms specified w.r.t. remaining affine time, precompose the initial
norm with negation in the velocity slot. (At the output this doesn't change the size
by its defining formula.)

## Route

* Apply `units` to pass the log limit along any pair of final null geodesics sharing a
  tail with affine parameter change (as in `Lor.SameTail`).
* Apply `initial_norm` to use instead any initial orthonormal basis (exists: `basis`)
  with any norm on coefficient space. This changes only the unit-ball constraint,
  at the chosen start; see `Lor.jUsing`.

Proof: `common_tail` gives control at all small remaining times by a fixed factor. On
a fixed subtail use the chain rule for the covariant Jacobi system (`jac_pull`);
the scaled final output is unchanged, and because the same fixed subtail works
for all endpoints the change of initial data costs a fixed bound (`pull_bound`).
Use both directions, then squeeze using `HasExponent.compare`. Nothing depends on
uniformity in affine speed. Similarly `norm_compare` compares the operator norms
by fixed factors; `sandwich` reduces the initial ball comparison to the compact
unit ball on coefficient space (using continuity of arbitrary seminorms there).
No compactness of the set of spacetime representatives is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
section
open Filter Set Topology
variable {N : Mfd 4}

@[expose] public section

namespace Screen

/-- Orthogonal coordinates (position false, velocity true). On normal representatives
these are screen coordinates in the basis `e` (`Screen.ONB.decompose`). -/
def coords (g : Mat 4 4) (e : Fin 2 → V 4) (w : V 4 × V 4) : Bool → V 2 :=
  fun b i => bil g (e i) (cond b w.2 w.1)

end Screen

open Screen

namespace Lor

/-- Like `jacNorm`, with a custom initial norm (on normal representatives). -/
def jacNormUsing (g : Lor N) (γ : ℝ → Tangent N) (a b s : ℝ)
    (χ : V 4 × V 4 → ℝ) : ℝ :=
  sSup {z | ∃ w,
    g.IsJacPair γ (uIcc a b) w ∧
    Screen.Normal (g.mat (γ a).base) (γ a).vec (w a) ∧
    χ (w a) ≤ 1 ∧
    size (g.mat (γ b).base) s (w b) = z}

/-- Like `j`, with a custom initial norm, specified on orthogonal coordinates. -/
def jUsing (g : Lor N) (M : Set N) (p : Tangent N) (L : ℝ)
    (e : Fin 2 → V 4) (ν : Seminorm ℝ (Bool → V 2)) (s : ℝ) : ℝ :=
  Real.log (g.jacNormUsing (g.flow M p) 0 (L - s) s (ν ∘ coords (g.mat p.base) e)) / Real.log s

end Lor

namespace Obs

/-- The Jacobi exponent is independent of affine units, starting point
and initial norm. See file header. Applies directly to the rays in `Obs.Jacobi`. -/
class Conventions : Prop where
  units {N : Mfd 4} {g : Lor N} {M : Set N} (hg : g.Regular 2 M)
    {p q : Tangent N} {L L' : ℝ} (hp : g.FinalNull M p L) (hq : g.FinalNull M q L')
    (c : ℝ) (hc : 0 < c)
    (tail : ∀ᶠ s in 𝓝[>] (0 : ℝ), g.flow M q (L' - s) = c • g.flow M p (L - c * s))
    {j : ℝ} (hj : Tendsto (g.j M p L) (𝓝[>] 0) (𝓝 j)) :
    Tendsto (g.j M q L') (𝓝[>] 0) (𝓝 j)
  basis {N : Mfd 4} {g : Lor N} {M : Set N} (hg : g.Regular 2 M)
    {p : Tangent N} {L : ℝ} (hp : g.FinalNull M p L) :
    ∃ e, ONB (g.mat p.base) p.vec e
  initial_norm {N : Mfd 4} {g : Lor N} {M : Set N} (hg : g.Regular 2 M)
    {p : Tangent N} {L : ℝ} (hp : g.FinalNull M p L)
    {e : Fin 2 → V 4} (he : ONB (g.mat p.base) p.vec e)
    (ν : Seminorm ℝ (Bool → V 2)) (hν : ∀ x, x ≠ 0 → 0 < ν x)
    {j : ℝ} (hj : Tendsto (g.j M p L) (𝓝[>] 0) (𝓝 j)) :
    Tendsto (g.jUsing M p L e ν) (𝓝[>] 0) (𝓝 j)

end Obs
end

open Screen

namespace Obs.Conventions
open scoped RealArith

/-! ## Log exponents -/

open Real (log)

local notation "tip" => 𝓝[>] (0 : ℝ)

private lemma log_neg : ∀ᶠ s in tip, log s < 0 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  exact Real.log_neg hs.1 hs.2

private lemma scale_tip {c : ℝ} (hc : 0 < c) : Tendsto (fun s => c * s) tip tip := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [mul_zero, id_eq] using
      ((tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).const_mul c)
  · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hc hs

private lemma log_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s => log (c * s) / log s) tip (𝓝 1) := by
  have h := (tendsto_const_nhds (x := log c)).div_atBot Real.tendsto_log_nhdsGT_zero
  rw [← zero_add (1 : ℝ)]
  apply (h.add_const 1).congr'
  filter_upwards [self_mem_nhdsWithin, log_neg] with s hs hlog
  rw [Real.log_mul hc.ne' (ne_of_gt hs), add_div, div_self hlog.ne]

private def HasExponent (f : ℝ → ℝ) (j : ℝ) : Prop :=
  Tendsto (fun s => log (f s) / log s) tip (𝓝 j)

private lemma HasExponent.scale {f : ℝ → ℝ} {j c : ℝ}
    (h : HasExponent f j) (hc : 0 < c) : HasExponent (fun s => f (c * s)) j := by
  unfold HasExponent at *
  rw [← mul_one j]
  apply ((h.comp (scale_tip hc)).mul (log_ratio hc)).congr'
  filter_upwards [(scale_tip hc).eventually log_neg] with s hlog
  exact div_mul_div_cancel₀ hlog.ne

private lemma slope_le {s a b : ℝ} (hs : log s < 0) (hb : 0 < b) (h : b ≤ a) :
    log a / log s ≤ log b / log s := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right (Real.log_le_log hb h) (inv_nonpos.mpr hs.le)

private lemma HasExponent.compare {f g : ℝ → ℝ} {j A B : ℝ} (h : HasExponent f j)
    (ha : 0 < A) (hb : 0 < B)
    (cmp : ∀ᶠ s in tip, 0 < f s ∧ f s * A ≤ g s ∧ g s ≤ f s * B) :
    HasExponent g j := by
  have same (c) (hc : 0 < c) : Tendsto (fun s => log (f s * c) / log s) tip (𝓝 j) := by
    rw [← add_zero j]
    apply (Tendsto.add h ((tendsto_const_nhds (x := log c)).div_atBot
      Real.tendsto_log_nhdsGT_zero)).congr'
    filter_upwards [cmp] with s hs
    rw [Real.log_mul hs.1.ne' hc.ne', add_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (same B hb) (same A ha) <;>
    filter_upwards [cmp, log_neg] with s hs hn
  · exact slope_le hn ((mul_pos hs.1 ha).trans_le hs.2.1) hs.2.2
  · exact slope_le hn (mul_pos hs.1 ha) hs.2.1

/-! ## Change of affine units -/

variable {g : Lor N} {γ δ : ℝ → Tangent N}
variable {I J : Set ℝ} {f : ℝ → ℝ} {c : ℝ}

private def pull (c : ℝ) (x : V 4 × V 4) : V 4 × V 4 := (x.1, c • x.2)

private lemma jac_pull [ConnectAPI] {w : ℝ → V 4 × V 4} (hw : g.IsJacPair γ I w)
    (der : ∀ t ∈ J, HasDerivWithinAt f c J t)
    (maps : MapsTo f J I)
    (tail : ∀ t ∈ J, δ t = c • γ (f t)) :
    g.IsJacPair δ J (fun t => pull c (w (f t))) := by
  suffices g.IsJacPair (fun t => c • γ (f t)) J (fun t => pull c (w (f t))) from
    this.congr (fun t ht => tail t ht) (fun _ _ => rfl)
  intro t ht
  obtain ⟨dx, dy⟩ := hw _ (maps ht)
  refine ⟨dx.comp (der t ht) maps, ?_⟩
  dsimp only [pull, Tangent.smul_base, Tangent.smul_vec]
  rw [Mfd.riemannOp_linear1.map_smul, Mfd.riemannOp_linear2.map_smul]
  exact (dy.comp (der t ht) maps).const_smul c

section

variable {G : Mat 4 4} {v : V 4} {x : V 4 × V 4}

/-- On the final screen there is no loss. -/
private lemma size_pull (s : ℝ) : size G s (pull c x) = size G (c * s) x := by
  rw [size, size, pull, bil_smul_left, bil_smul_right]
  congr 1
  ring

private lemma normal_pull (hx : Normal G v x) : Normal G (c • v) (pull c x) := by
  simp only [Normal, pull, bil_smul_left, bil_smul_right, hx.1, hx.2, mul_zero, and_self]

/-- At a fixed start the cost is bounded. -/
private lemma size_pull_bound (hc : 0 < c) (hx : Normal G v x)
    (h : Lorentz G) (hv : bil G v v = 0) (hn : v ≠ 0) :
    size G 1 (pull c x) ≤ (1 + c) * size G 1 x := by
  have h₁ := h.perp_nonneg' hv.le hn hx.1
  have h₂ := h.perp_nonneg' hv.le hn hx.2
  rw [size_pull, mul_one]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (size_nonneg ..))
  rw [mul_pow, hx.size_sq h hv hn, hx.size_sq h hv hn]
  rarith [hc * h₁, hc * h₂, sq_nonneg c * h₁, h₂]

end

/-- Bound the norm on γ up to any common-tail endpoint, by the norm from a fixed point
on δ. Work with maximizing Jacobi data on γ and pull them to δ. -/
private lemma pull_bound [ConnectAPI] [CurvatureAPI]
    (h : g.ScreenPath γ I) (k : g.ScreenPath δ J)
    (hc : 0 < c) (der : ∀ t ∈ J, HasDerivWithinAt f c J t)
    (maps : MapsTo f J I)
    (tail : ∀ t ∈ J, δ t = c • γ (f t))
    (h0 : 0 ∈ I) {a t : ℝ} (ha : a ∈ J) (ht : t ∈ J) (s : ℝ) :
    g.jacNorm γ 0 (f t) (c * s) ≤
      g.jacNorm δ a t s * ((1 + c) * g.jacNorm γ 0 (f a) 1) := by
  obtain ⟨w, hw, hn, hi, he⟩ := (h.isGreatest h0 (maps ht) (c * s)).1
  have norm := hw.normal h h0 hn (maps ha)
  have init : size (g.mat (γ (f a)).base) 1 (w (f a)) ≤ g.jacNorm γ 0 (f a) 1 :=
    (h.isGreatest h0 (maps ha) 1).2 ⟨w, hw, hn, hi, rfl⟩
  have norm' : Normal (g.mat (δ a).base) (δ a).vec (pull c (w (f a))) := by
    rw [tail a ha]
    exact normal_pull norm
  calc
    _ = size (g.mat (δ t).base) s (pull c (w (f t))) := by
      rw [tail t ht, Tangent.smul_base, size_pull, he]
    _ ≤ _ := k.size_le ha ht s (jac_pull hw der maps tail) norm'
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (k.jacNorm_pos' ha ht s).le
      rw [tail a ha, Tangent.smul_base]
      exact (size_pull_bound hc norm (h.good (maps ha)).toLorentz
        (h.null _ (maps ha)) (h.ne _ (maps ha))).trans
        (mul_le_mul_of_nonneg_left init (by positivity))

variable {L L' : ℝ}

private lemma sub_mem_eventually (h0 : 0 ∈ Ico 0 L) :
    ∀ᶠ s in tip, L - s ∈ Ico 0 L := by
  filter_upwards [Ioc_mem_nhdsGT h0.2] with s hs
  exact ⟨sub_nonneg.mpr hs.2, sub_lt_self _ hs.1⟩

section

variable [ConnectAPI] [CurvatureAPI]

/-- One-sided comparison for matching final tails. All costs are at fixed initial
points: pull back γ to δ, then use cocycle bounds to change the start on δ. -/
private lemma common_tail
    (h : g.ScreenPath γ (Ico 0 L)) (k : g.ScreenPath δ (Ico 0 L'))
    (h0 : 0 ∈ Ico 0 L) (k0 : 0 ∈ Ico 0 L')
    (hc : 0 < c) (tail : ∀ᶠ s in tip, δ (L' - s) = c • γ (L - c * s)) :
    ∃ C > 0, ∀ᶠ s in tip,
      g.jacNorm γ 0 (L - c * s) (c * s) ≤ g.jacNorm δ 0 (L' - s) s * C := by
  -- Choose common fixed subtail.
  obtain ⟨r, hr, hmaps⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((sub_mem_eventually k0).and (((scale_tip hc).eventually (sub_mem_eventually h0)).and tail))
  have rp : 0 < r := hr
  let a := L' - r
  let S := Ico a L'
  have ha : a ∈ S := ⟨le_rfl, sub_lt_self _ rp⟩
  have sub : S ⊆ Ico 0 L' := fun t ht => ⟨(hmaps ⟨rp, le_rfl⟩).1.1.trans ht.1, ht.2⟩
  let F := fun t => L - c * (L' - t)
  have hts (t : ℝ) (ht : t ∈ S) : L' - t ∈ Ioc 0 r := by
    exact ⟨sub_pos.mpr ht.2, by rarith [show L' - r ≤ t from ht.1]⟩
  have maps : MapsTo F S (Ico 0 L) := fun t ht => (hmaps (hts t ht)).2.1
  have tail' (t) (ht : t ∈ S) : δ t = c • γ (F t) := by
    simpa only [sub_sub_cancel] using (hmaps (hts t ht)).2.2
  have der (t) (_ : t ∈ S) : HasDerivWithinAt F c S t := by
    apply HasDerivAt.hasDerivWithinAt
    simpa only [mul_neg, mul_one, neg_neg] using
      (((hasDerivAt_id' t).const_sub L').const_mul c).const_sub L
  -- Fixed loss; compare to that start, then use submultiplicativity.
  let C₁ := (1 + c) * g.jacNorm γ 0 (F a) 1
  have p₁ : 0 < C₁ := mul_pos (by positivity) (h.jacNorm_pos' h0 (maps ha) 1)
  refine ⟨_ * C₁, mul_pos (k.jacNorm_pos' (sub ha) k0 1) p₁, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT rp] with s hs
  have ht : L' - s ∈ S := ⟨sub_le_sub_left hs.2 _, sub_lt_self _ hs.1⟩
  have ft : F (L' - s) = L - c * s := by simp only [F, sub_sub_cancel]
  rw [← ft]
  apply (pull_bound h (k.mono ordConnected_Ico sub) hc der maps tail' h0 ha ht s).trans
  rw [← mul_assoc (g.jacNorm δ 0 _ _), mul_comm _ (g.jacNorm δ a 0 1)]
  exact mul_le_mul_of_nonneg_right (k.jacNorm_mul' (sub ha) k0 (sub ht) s) p₁.le

private lemma common_tail_exponent
    (h : g.ScreenPath γ (Ico 0 L)) (k : g.ScreenPath δ (Ico 0 L'))
    (h0 : 0 ∈ Ico 0 L) (k0 : 0 ∈ Ico 0 L')
    (hc : 0 < c) (tail : ∀ᶠ s in tip, δ (L' - s) = c • γ (L - c * s))
    {j : ℝ} (hj : HasExponent (fun s => g.jacNorm γ 0 (L - s) s) j) :
    HasExponent (fun s => g.jacNorm δ 0 (L' - s) s) j := by
  obtain ⟨A, ha, lo⟩ := common_tail h k h0 k0 hc tail
  have ci := inv_pos.mpr hc
  have rev : ∀ᶠ s in tip, γ (L - s) = c⁻¹ • δ (L' - c⁻¹ * s) := by
    filter_upwards [(scale_tip ci).eventually tail] with s hs
    rw [hs, mul_inv_cancel_left₀ hc.ne', inv_smul_smul₀ hc.ne']
  obtain ⟨B, hb, hi⟩ := common_tail k h k0 h0 ci rev
  apply (hj.scale hc).compare (inv_pos.mpr ha) hb
  filter_upwards [(scale_tip hc).eventually (sub_mem_eventually h0), lo, (scale_tip hc).eventually hi]
    with s hs h₁ h₂
  rw [inv_mul_cancel_left₀ hc.ne'] at h₂
  exact ⟨h.jacNorm_pos' h0 hs _, (mul_inv_le_iff₀ ha).mpr h₁, h₂⟩

end

/-! ## Comparing arbitrary norms on orthonormal screen coordinates

Squeeze unit balls by compactness on the four-dimensional coefficient space.
-/

private def Sandwich (G : Mat 4 4) (v : V 4) (χ : V 4 × V 4 → ℝ) (a b : ℝ) : Prop :=
  (∀ w, Normal G v w → size G 1 w ≤ 1 → χ (a • w) ≤ 1) ∧
  (∀ w, Normal G v w → χ w ≤ 1 → size G 1 w ≤ b)

section

variable {G : Mat 4 4} {v : V 4} {e : Fin 2 → V 4} {w : V 4 × V 4}

private lemma coords_smul (a : ℝ) : coords G e (a • w) = a • coords G e w := by
  funext b i
  cases b <;> exact bil_smul_right ..

variable (h : Lorentz G) (hv : bil G v v = 0) (hn : v ≠ 0) (he : ONB G v e)

include h hv hn he in
private lemma coords_ball (hw : Normal G v w) (hi : size G 1 w ≤ 1) :
    coords G e w ∈ coeffBall ∧
    size G 1 (combine (cols e) (coords G e w)) = size G 1 w := by
  obtain ⟨x, hx, hs⟩ := he.exists_coeff h hv hn hw hi
  have eq : coords G e w = x := by
    obtain ⟨r, s, rfl⟩ := hs
    rw [combine_cols]
    funext b i
    cases b <;> simp only [coords, Prod.fst_add, Prod.snd_add, cond,
      bil_add_right, he.synth_coeff, bil_smul_right, h.bil_comm (e i) v, he.1, mul_zero, add_zero]
  rw [eq]
  exact ⟨hx, hs.symm.size_eq h.isSymm hv hw 1⟩

include he in
private lemma sphere_lower (ν : Seminorm ℝ (Bool → V 2)) (hcont : Continuous ν)
    (hν : ∀ x, x ≠ 0 → 0 < ν x) :
    ∃ c > 0, ∀ x, size G 1 (combine (cols e) x) = 1 → c ≤ ν x := by
  let q := fun x => size G 1 (combine (cols e) x)
  have cont : Continuous q := by
    simp only [q, combine_cols, size, he.bil_synth, one_pow, one_mul]
    exact ((continuous_apply _).dotProduct (continuous_apply _) |>.add
      ((continuous_apply _).dotProduct (continuous_apply _))).sqrt
  have comp : IsCompact {x | q x = 1} :=
    isCompact_coeffBall'.of_isClosed_subset (isClosed_eq cont continuous_const)
      (fun x hx => (he.mem_ball_iff x).mpr (le_of_eq hx))
  apply comp.exists_forall_le' hcont.continuousOn
  intro x hx
  apply hν
  rintro rfl
  have zero : q 0 = 0 := by simp [q, combine_cols, size, bil_zero_left]
  exact zero_ne_one (zero.symm.trans hx)

include h hv hn he in
private lemma sandwich (ν : Seminorm ℝ (Bool → V 2)) (hν : ∀ x, x ≠ 0 → 0 < ν x) :
    ∃ a > 0, ∃ b > 0, Sandwich G v (ν ∘ coords G e) a b := by
  have cont : Continuous ν :=
    continuousOn_univ.mp (ν.convexOn.continuousOn isOpen_univ)
  obtain ⟨c, hc, lo⟩ := sphere_lower he ν cont hν
  obtain ⟨d, hi⟩ := isCompact_coeffBall'.bddAbove_image cont.continuousOn
  have hd := lt_of_lt_of_le zero_lt_one (le_max_left 1 d)
  refine ⟨_, inv_pos.mpr hd, 1 * c⁻¹, mul_pos one_pos (inv_pos.mpr hc), ?_, ?_⟩
  · intro w hw hs
    rw [Function.comp_apply, coords_smul, map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd, mul_one]
    exact (hi ⟨_, (coords_ball h hv hn he hw hs).1, rfl⟩).trans (le_max_right _ _)
  · intro w hw hs
    rcases le_or_gt (size G 1 w) 0 with h0 | hp
    · exact h0.trans (by positivity)
    let r := size G 1 w
    have ip : 0 < r⁻¹ := inv_pos.mpr hp
    have eq : size G 1 (r⁻¹ • w) = 1 := by
      rw [size_smul, abs_of_pos ip]
      exact inv_mul_cancel₀ hp.ne'
    have low := lo _ ((coords_ball h hv hn he (hw.smul r⁻¹) eq.le).2.trans eq)
    rw [coords_smul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ip] at low
    exact (le_mul_inv_iff₀ hc).mpr (((le_inv_mul_iff₀ hp).mp low).trans hs)

end

/-! ## Comparing exponents for different norms -/

private lemma norm_compare [ConnectAPI] [CurvatureAPI] (h : g.ScreenPath γ I)
    {a b t : ℝ} (h0 : 0 ∈ I) (ht : t ∈ I) (s : ℝ)
    {χ : V 4 × V 4 → ℝ} (ha : 0 < a)
    (cmp : Sandwich (g.mat (γ 0).base) (γ 0).vec χ a b) :
    g.jacNorm γ 0 t s * a ≤ g.jacNormUsing γ 0 t s χ ∧
    g.jacNormUsing γ 0 t s χ ≤ g.jacNorm γ 0 t s * b := by
  unfold Lor.jacNormUsing
  generalize hS : (Set.ofPred _ : Set ℝ) = S
  have low : g.jacNorm γ 0 t s * a ∈ S := by
    obtain ⟨w, hw, hn, hi, eq⟩ := (h.isGreatest h0 ht s).1
    rw [← hS]
    refine ⟨_, (hw.smul a).mono (h.ord.uIcc_subset h0 ht), hn.smul a, cmp.1 _ hn hi, ?_⟩
    rw [size_smul, abs_of_pos ha, eq, mul_comm]
  have upper : g.jacNorm γ 0 t s * b ∈ upperBounds S := by
    rw [← hS]
    rintro _ ⟨w, hw, hn, hi, rfl⟩
    exact ((h.uIcc h0 ht).size_le left_mem_uIcc right_mem_uIcc s hw hn).trans
      (mul_le_mul_of_nonneg_left (cmp.2 _ hn hi) (h.jacNorm_pos' h0 ht s).le)
  exact ⟨le_csSup ⟨_, upper⟩ low, csSup_le ⟨_, low⟩ upper⟩

/-! ## Final null geodesics -/

variable {M : Set N} {p : Tangent N}

private lemma start (hp : g.FinalNull M p L) : 0 ∈ Ico 0 L := ⟨le_rfl, hp.pos⟩

private lemma path [Lor.GeoAPI] (hg : g.Regular 2 M) (hp : g.FinalNull M p L) :
    g.ScreenPath (g.flow M p) (Ico 0 L) where
  ord := ordConnected_Ico
  geo := (hg.geoOn_flow p).mono (fun t ht => hp.lives t ht)
  regular := ⟨M, hg, fun t ht => (hp.lives t ht).pos_mem⟩
  null t ht := ((hp.lives t ht).normSq_flow hg).trans hp.null
  ne t ht := (hp.lives t ht).flow_vec_ne_zero hg hp.ne

public theorem make [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI] : Conventions where
  units hg _ _ _ _ hp hq _ hc tail _ hj :=
    common_tail_exponent (path hg hp) (path hg hq) (start hp) (start hq) hc tail hj
  basis hg _ _ hp := by simpa only [Lor.flow_zero] using (path hg hp).exists_ONB' (start hp)
  initial_norm := by
    intro N g M hg p L hp e he ν hν j hj
    obtain ⟨a, ha, b, hb, cmp⟩ := sandwich
      (hg.good _ (hp.lives _ (start hp)).base_mem).toLorentz hp.null hp.ne he ν hν
    let χ := ν ∘ coords (g.mat p.base) e
    have cmp' : Sandwich (g.mat (g.flow M p 0).base) (g.flow M p 0).vec χ a b := by
      rw [Lor.flow_zero]
      exact cmp
    change HasExponent (fun s => g.jacNorm (g.flow M p) 0 (L - s) s) j at hj
    change HasExponent (fun s => g.jacNormUsing (g.flow M p) 0 (L - s) s χ) j
    apply hj.compare ha hb
    filter_upwards [sub_mem_eventually (start hp)] with s hs
    exact ⟨(path hg hp).jacNorm_pos' (start hp) hs s, norm_compare (path hg hp) (start hp) hs s ha cmp'⟩

end Obs.Conventions
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.Conventions.make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
