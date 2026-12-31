module

public import OAI.MathematicalPhysics.NewtonianGravity.Corner.Solver
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Preparing the two-cut perturbation

A lemma about smooth functions, preparatory to `TwoCutTheorem`.
Write `x : X` for state, `a,b` for two inputs. Assume the step is affine in state
along the axes (when either input vanishes). We will evaluate with the inputs
multiplied respectively by `s²,t²` where `s,t` are weights of norm at most one.
Think of `s,t` as decaying exponentially away from opposite ends of a long range.

By Hadamard division, we can write the perturbation (change in step from both inputs
zero) as `s • H₁ + t • H₂`, smoothly. When `s*t=0`, both `H`s are affine in state: one
or both are identically zero; a nonzero one is obtained simply by dividing the perturbation
by its weight. We shrink the input radius so that these affine maps have small coefficients
(uniformly on compact parameter sets). Then similar smallness on any bounded set in state
holds when `s*t` is sufficiently small.

We finally rig up smooth damping of the inputs depending on `s*t` and an auxiliary parameter
`z : X` (the boundary data), ensuring the decomposition, smoothness, domain membership,
and smallness on `‖x‖ ≤ 3*(‖z‖+1)`. There is no damping on bounded sets for `s*t` sufficiently
small.

See `inputs` (main result), `prepare` (core construction).
-/

@[expose] public section
noncomputable section

open Filter Metric
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
namespace OAI.MathematicalPhysics.NewtonianGravity.Corner.Cut

variable {P A B X : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Weights := ℝ × ℝ
abbrev Label (P A B : Type*) := (P × Weights) × A × B

local notation "E" => Label P A B
local notation "D" => P × A × B × X

def data (l : E) (x : X) : D :=
  (l.1.1, l.1.2.1 ^ (2 : ℕ) • l.2.1, l.1.2.2 ^ (2 : ℕ) • l.2.2, x)

def both (w : Weights) := w.1 * w.2

def combine (w : Weights) (v : X × X) : X := w.1 • v.1 + w.2 • v.2

structure GoodAt (F : D → X) (Ω : Set D) (δ : ℝ)
    (H : E → X → X × X) (l : E) (x : X) : Prop where
  cd : ContDiffAt ℝ ∞ (Function.uncurry H) (l, x)
  small : ‖H l 0‖ < δ
  deriv : ‖fderiv ℝ (H l) x‖ < δ
  mem : data l x ∈ Ω
  eqn : F (data l x) = F (l.1.1, 0, 0, x) + combine l.1.2 (H l x)

variable {F : P × A × B × X → X} {Ω : Set (P × A × B × X)} {δ : ℝ}

theorem lip {R : ℝ} {H : E → X → X × X} {l : E} (h : ∀ x, ‖x‖ ≤ R → GoodAt F Ω δ H l x)
    {x y : X} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖H l x - H l y‖ ≤ δ * ‖x - y‖ := by
  exact lip_of_cd (by decide)
    (fun u hu => ⟨cd_slice (h u hu).cd, (h u hu).deriv.le⟩) hx hy

/-! ### Division on a radial segment -/

private def start (l : E) (x : X) : D := (l.1.1, 0, 0, x)

private def response (F : D → X) (l : E) (x : X) : X × X :=
  let L := secantL F (start l x) (data l x)
  (L (0, l.1.2.1 • l.2.1, 0, 0), L (0, 0, l.1.2.2 • l.2.2, 0))

private def Safe (Ω : Set D) (l : E) (x : X) : Prop :=
  segment ℝ (start l x) (data l x) ⊆ Ω

private theorem cd_pair :
    ContDiff ℝ ∞ (fun t : E × X => (start t.1 t.2, data t.1 t.2)) := by
  have ht : ContDiff ℝ ∞ (fun t : E × X => t.1) := contDiff_fst
  have ha := (ht.fst.snd.fst.pow 2).smul ht.snd.fst
  have hb := (ht.fst.snd.snd.pow 2).smul ht.snd.snd
  exact ContDiff.prodMk
    (ht.fst.fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))
    (ht.fst.fst.prodMk (ha.prodMk (hb.prodMk contDiff_snd)))

private theorem safe_nhds {l : E} {x : X} (hΩ : IsOpen Ω) (h : Safe Ω l x) :
    ∀ᶠ t in 𝓝 (l, x), Safe Ω t.1 t.2 :=
  cd_pair.continuous.continuousAt.eventually
    (p := fun ab : D × D => segment ℝ ab.1 ab.2 ⊆ Ω)
    ((eventually_segment (P := (· ∈ Ω)) (fun _ ha => hΩ.mem_nhds (h ha))).mono
      fun _ ht a ha => ht a ha)

private theorem response_fst (F : D → X) {l : E} (h : l.1.2.1 • l.2.1 = 0) (x : X) :
    (response F l x).1 = 0 := by
  dsimp only [response]
  rw [h]
  exact ContinuousLinearMap.map_zero _

private theorem response_snd (F : D → X) {l : E} (h : l.1.2.2 • l.2.2 = 0) (x : X) :
    (response F l x).2 = 0 := by
  dsimp only [response]
  rw [h]
  exact ContinuousLinearMap.map_zero _

private theorem response_zero (F : D → X) (a : P × Weights) (x : X) :
    response F (a, 0) x = 0 :=
  Prod.ext (response_fst F (smul_zero _) _) (response_snd F (smul_zero _) _)

section
variable [CompleteSpace X]

private theorem response_cd {l : E} {x : X} (h : Safe Ω l x)
    (hf : ∀ t ∈ Ω, ContDiffAt ℝ ∞ F t) :
    ContDiffAt ℝ ∞ (Function.uncurry (response F)) (l, x) := by
  have hd := (contDiffAt_secantL (fun _ ht => hf _ (h ht)) (m := ∞) le_rfl).comp
    (f := fun t => (start t.1 t.2, data t.1 t.2)) (l, x) cd_pair.contDiffAt
  have ht : ContDiffAt ℝ ∞ Prod.fst (l, x) := contDiffAt_fst
  have ha := ht.fst.snd.fst.smul ht.snd.fst
  have hb := ht.fst.snd.snd.smul ht.snd.snd
  exact ContDiffAt.prodMk
    (hd.clm_apply (contDiffAt_const.prodMk
      (ha.prodMk (contDiffAt_const.prodMk contDiffAt_const))))
    (hd.clm_apply (contDiffAt_const.prodMk
      (contDiffAt_const.prodMk (hb.prodMk contDiffAt_const))))

private theorem response_eq {l : E} {x : X} (h : Safe Ω l x)
    (hf : ∀ t ∈ Ω, ContDiffAt ℝ ∞ F t) :
    F (data l x) = F (start l x) + combine l.1.2 (response F l x) := by
  have hs := secantL_apply (fun _ ht => hf _ (h ht)) (by decide)
  dsimp only [combine, response]
  rw [← map_smul, ← map_smul, ← map_add]
  have he : l.1.2.1 • (0, l.1.2.1 • l.2.1, 0, 0) + l.1.2.2 • (0, 0, l.1.2.2 • l.2.2, 0) =
      data l x - start l x := by
    simp only [data, start, Prod.smul_mk, smul_zero, sq, mul_smul, Prod.mk_add_mk,
      add_zero, zero_add, Prod.mk_sub_mk, sub_self, sub_zero]
  rw [he, hs, add_sub_cancel]

end

/-! ### Uniform estimates on edges -/

private theorem pair_identity {w : Weights} (hw : both w = 0) (y : X × X)
    (ha : w.1 = 0 → y.1 = 0) (hb : w.2 = 0 → y.2 = 0) :
    y = (w.1⁻¹ • combine w y, w.2⁻¹ • combine w y) := by
  have h := mul_eq_zero.mp hw
  unfold combine
  apply Prod.ext
  · dsimp
    by_cases he : w.1 = 0
    · rw [ha he, he, inv_zero, zero_smul]
    · rw [h.resolve_left he, zero_smul, add_zero, inv_smul_smul₀ he]
  · dsimp
    by_cases he : w.2 = 0
    · rw [hb he, he, inv_zero, zero_smul]
    · rw [h.resolve_right he, zero_smul, zero_add, inv_smul_smul₀ he]

structure StepHyp (F : D → X) (Ω : Set D) (s : Set P) (r : ℝ) : Prop where
  compact : IsCompact s
  isOpen : IsOpen Ω
  smooth : ∀ t ∈ Ω, ContDiffAt ℝ ∞ F t
  pos : 0 < r
  axes : ∀ p ∈ s, ∀ a b, ‖a‖ < r → ‖b‖ < r → (a = 0 ∨ b = 0) →
    ∀ x, (p, a, b, x) ∈ Ω
  affine : ∀ p ∈ s, ∀ a b, ‖a‖ < r → ‖b‖ < r → (a = 0 ∨ b = 0) →
    ∃ L : X →L[ℝ] X, ∀ x, F (p, a, b, x) = F (p, a, b, 0) + L x

variable {s : Set P} {r : ℝ}

private theorem safe_zero (d : StepHyp F Ω s r) {a : P × Weights} (hp : a.1 ∈ s) (x : X) :
    Safe Ω (a, 0) x := by
  have he : data (a, (0 : A × B)) x = start (a, 0) x := by
    simp [data, start]
  unfold Safe
  rw [he, segment_same, Set.singleton_subset_iff]
  exact d.axes _ hp _ _ (norm_zero.trans_lt d.pos) (norm_zero.trans_lt d.pos) (.inl rfl) _

private theorem safe_axis (d : StepHyp F Ω s r) {p : P} (hp : p ∈ s)
    {a : A} {b : B} (ha : ‖a‖ < r) (hb : ‖b‖ < r) (h : a = 0 ∨ b = 0) (x : X) :
    segment ℝ (p, 0, 0, x) (p, a, b, x) ⊆ Ω := by
  rw [segment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  have ht' : ‖t‖ ≤ 1 := (Real.norm_of_nonneg ht.1).trans_le ht.2
  simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.smul_mk, smul_zero, Prod.mk_add_mk,
    add_zero, zero_add]
  apply d.axes _ hp
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans_lt ha
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans_lt hb
  · exact h.imp (fun e => by rw [e, smul_zero]) (fun e => by rw [e, smul_zero])

private theorem sq_smul_lt {t : ℝ} (ht : ‖t‖ ≤ 1) {x : X} (hx : ‖x‖ < r) :
    ‖t ^ (2 : ℕ) • x‖ < r := by
  rw [norm_smul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans_lt hx

section
variable [CompleteSpace X] (d : StepHyp F Ω s r)
include d

private theorem axis {p : P} (hp : p ∈ s) {w : Weights} (hw : ‖w‖ ≤ 1) (he : both w = 0)
    {c : A × B} (hc : ‖c‖ < r) :
    (∀ x, Safe Ω ((p, w), c) x) ∧
    (∀ x, fderiv ℝ (response F ((p, w), c)) x = fderiv ℝ (response F ((p, w), c)) 0) := by
  let a := w.1 ^ (2 : ℕ) • c.1
  let b := w.2 ^ (2 : ℕ) • c.2
  have ha : ‖a‖ < r := sq_smul_lt (mk_norm_le.mp hw).1 (mk_norm_lt.mp hc).1
  have hb : ‖b‖ < r := sq_smul_lt (mk_norm_le.mp hw).2 (mk_norm_lt.mp hc).2
  have hor : a = 0 ∨ b = 0 :=
    (mul_eq_zero.mp he).imp (fun h => by simp [a, h]) (fun h => by simp [b, h])
  let l := ((p, w), c)
  have hs (x) : Safe Ω l x := safe_axis d hp ha hb hor x
  refine ⟨hs, ?_⟩
  obtain ⟨L, hL⟩ := d.affine _ hp _ _ ha hb hor
  obtain ⟨N, hN⟩ := d.affine _ hp _ _
    (norm_zero.trans_lt d.pos) (norm_zero.trans_lt d.pos) (.inl rfl)
  let R (x : X) := (F (p, a, b, 0) + L x) - (F (p, 0, 0, 0) + N x)
  have hh : response F l = fun x => (w.1⁻¹ • R x, w.2⁻¹ • R x) := by
    funext x
    have hr : R x = combine w (response F l x) := by
      unfold R
      rw [← hL, ← hN]
      change F (data l x) - F (start l x) = _
      rw [response_eq (hs x) d.smooth, add_sub_cancel_left]
    rw [hr]
    exact pair_identity he _
      (fun h => response_fst F (show w.1 • c.1 = 0 by rw [h, zero_smul]) _)
      (fun h => response_snd F (show w.2 • c.2 = 0 by rw [h, zero_smul]) _)
  have hr (x) : HasFDerivAt R (L - N) x :=
    (L.hasFDerivAt.const_add _).sub (N.hasFDerivAt.const_add _)
  have hder (x) := ((hr x).const_smul w.1⁻¹).prodMk ((hr x).const_smul w.2⁻¹)
  change ∀ x, fderiv ℝ (response F l) x = fderiv ℝ (response F l) 0
  rw [hh]
  exact fun x => (hder x).fderiv.trans (hder 0).fderiv.symm

private theorem good_nhds {l : E} {x : X} (hs : Safe Ω l x) (hs0 : Safe Ω l 0)
    (hv : ‖response F l 0‖ < δ) (hd : ‖fderiv ℝ (response F l) x‖ < δ) :
    ∀ᶠ t in 𝓝 (l, x), GoodAt F Ω δ (response F) t.1 t.2 := by
  have cv : ContinuousAt (fun t => response F t.1 0) (l, x) :=
    ((response_cd hs0 d.smooth).continuousAt.comp (x := (l, x)) (f := fun t => (t.1, 0))
      (continuousAt_fst.prodMk continuousAt_const) :)
  have cd := cont_partial (response_cd hs d.smooth) (by decide)
  filter_upwards [safe_nhds d.isOpen hs, cv.norm.eventually (gt_mem_nhds hv),
    cd.norm.eventually (gt_mem_nhds hd)] with t ht hv' hd'
  exact ⟨response_cd ht d.smooth, hv', hd', ht (right_mem_segment ..), response_eq ht d.smooth⟩

private theorem zero_nhds (hδ : 0 < δ) {a : P × Weights} (hp : a.1 ∈ s) (x : X) :
    ∀ᶠ t in 𝓝 ((a, 0), x), GoodAt F Ω δ (response F) t.1 t.2 := by
  apply good_nhds d (safe_zero d hp x) (safe_zero d hp 0)
  · rwa [response_zero, norm_zero]
  · rwa [show response F (a, 0) = fun _ => 0 from funext (response_zero F a),
      fderiv_fun_const, Pi.zero_apply, norm_zero]

private theorem edge_nhds (hδ : 0 < δ) :
    ∃ r', 0 < r' ∧ r' < r ∧
      ∀ l ∈ (s ×ˢ closedBall 0 1) ×ˢ closedBall 0 r', both l.1.2 = 0 →
        ∀ x, ∀ᶠ t in 𝓝 (l, x), GoodAt F Ω δ (response F) t.1 t.2 := by
  have h : ∀ᶠ c in 𝓝 0, ∀ a ∈ s ×ˢ closedBall 0 1, GoodAt F Ω δ (response F) (a, c) 0 :=
    tube (d.compact.prod (isCompact_closedBall ..)) fun a ha =>
      (continuousAt_id.prodMk continuousAt_const).eventually (zero_nhds d hδ ha.1 0)
  obtain ⟨b, hb, h⟩ := nhds_basis_closedBall.eventually_iff.mp h
  obtain ⟨r', hr', hr⟩ := exists_between (lt_min d.pos hb)
  obtain ⟨hr, hb⟩ := lt_min_iff.mp hr
  refine ⟨r', hr', hr, ?_⟩
  rintro ⟨⟨p, w⟩, c⟩ hl he x
  have h0 := h (closedBall_subset_closedBall hb.le hl.2) (p, w) hl.1
  obtain ⟨hs, hd⟩ := axis d hl.1.1 (mem_closedBall_zero_iff.mp hl.1.2) he
    ((mem_closedBall_zero_iff.mp hl.2).trans_lt hr)
  exact good_nhds d (hs x) (hs 0) h0.small ((hd x).symm ▸ h0.deriv)

end

/-! ### Cutoff -/

open scoped Manifold in
private theorem smooth_cutoff [FiniteDimensional ℝ X] {s t : Set X}
    (hs : IsClosed s) (h : s ⊆ interior t) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ s, ∀ᶠ y in 𝓝 x, χ y = 1) ∧ (∀ x ∉ t, χ x = 0) := by
  obtain ⟨χ, h1, h2, h3⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, X) (n := ⊤) hs h
  exact ⟨χ, χ.contMDiff.contDiff, h3, fun _ hx => h1.filter_mono (nhds_le_nhdsSet hx), h2⟩

section
variable [FiniteDimensional ℝ X]

private theorem cutoff {Y : Type*} [TopologicalSpace Y] {s : Set Y} (hs : IsCompact s)
    (Q : Y → X → Prop) {g : Y → ℝ} (hg : Continuous g)
    (h : ∀ y ∈ s, g y = 0 → ∀ x, ∀ᶠ t in 𝓝 (y, x), Q t.1 t.2) :
    ∃ χ : X × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, ‖χ t‖ ≤ 1) ∧
      (∀ R : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z, ‖z‖ ≤ R → χ (z, t) = 1) ∧
      ∀ y ∈ s, ∀ z, χ (z, g y) ≠ 0 → ∀ x, ‖x‖ ≤ 3 * (‖z‖ + 1) ∨ g y = 0 → Q y x := by
  let b (z : X) := 3 * (‖z‖ + 1)
  let T := {t : X × ℝ | ∀ y ∈ s, g y = t.2 → ∀ x, ‖x‖ ≤ b t.1 → Q y x}
  have he (R : ℝ) : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ s ×ˢ closedBall 0 R, g p.1 = a → Q p.1 p.2 := by
    refine tube (hs.prod (isCompact_closedBall ..)) fun p hp => ?_
    by_cases hp0 : g p.1 = 0
    · exact (continuousAt_fst.eventually (h p.1 hp.1 hp0 p.2)).mono fun _ ht _ => ht
    · have hc : ContinuousAt (fun t => g t.1.1) (p, (0 : ℝ)) :=
        (hg.comp continuous_fst.fst).continuousAt
      exact ((hc.prodMk continuousAt_snd).eventually
        (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hp0)).mono fun _ ht heq =>
          (ht heq).elim
  have hd : {t : X × ℝ | t.2 = 0} ⊆ interior T := by
    rintro ⟨z, t⟩ (rfl : t = 0)
    obtain ⟨R, hR⟩ := exists_gt (b z)
    have hc : ContinuousAt (fun t => b t.1) (z, (0 : ℝ)) :=
      continuousAt_const.mul (continuousAt_fst.norm.add continuousAt_const)
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [hc.eventually (ge_mem_nhds hR), continuousAt_snd.eventually (he R)]
      with t ht he'
    exact fun y hy hgy x hx =>
      he' (y, x) ⟨hy, mem_closedBall_zero_iff.mpr (hx.trans ht)⟩ hgy
  obtain ⟨χ, hχ, hb, h1, h2⟩ :=
    smooth_cutoff (isClosed_eq continuous_snd continuous_const) hd
  refine ⟨χ, hχ, fun t => (Real.norm_of_nonneg (hb t).1).trans_le (hb t).2,
    fun R => ?_, fun y hy z hz => ?_⟩
  · have he' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ closedBall 0 R, χ (z, t) = 1 :=
      tube (isCompact_closedBall ..) fun z _ => h1 (z, 0) rfl
    exact he'.mono fun t ht z hz => ht z (mem_closedBall_zero_iff.mpr hz)
  · have ht : (z, g y) ∈ T := by_contra fun hn => hz (h2 _ hn)
    exact fun x hx => hx.elim (ht y hy rfl x) fun he => (h y hy he x).self_of_nhds

/-- Prepare the perturbation, shrinking the input radius and choosing a cutoff. -/
private theorem prepare [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (d : StepHyp F Ω s r) (hδ : 0 < δ) :
    ∃ r', 0 < r' ∧ r' < r ∧ ∃ χ : X × ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ R : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z, ‖z‖ ≤ R → χ (z, t) = 1) ∧
      ∀ p ∈ s, ∀ w : Weights, ‖w‖ ≤ 1 → ∀ c, ‖c‖ ≤ r' →
        ∀ z x : X, ‖x‖ ≤ 3 * (‖z‖ + 1) ∨ both w = 0 →
          GoodAt F Ω δ (response F) ((p, w), χ (z, both w) • c) x := by
  obtain ⟨r', hr', hr, hedge⟩ := edge_nhds d hδ
  have hg : Continuous (fun l : E => both l.1.2) :=
    continuous_fst.snd.fst.mul continuous_fst.snd.snd
  obtain ⟨χ, hχ, hb, h1, h⟩ := cutoff
    ((d.compact.prod (isCompact_closedBall ..)).prod (isCompact_closedBall ..))
    (GoodAt F Ω δ (response F)) hg hedge
  refine ⟨r', hr', hr, χ, hχ, h1, fun p hp w hw c hc z x hx => ?_⟩
  by_cases hz : χ (z, both w) = 0
  · rw [hz, zero_smul]
    exact (zero_nhds d hδ hp x).self_of_nhds
  refine h _ ⟨⟨hp, mem_closedBall_zero_iff.mpr hw⟩, mem_closedBall_zero_iff.mpr ?_⟩ z hz x hx
  change ‖χ (z, both w) • c‖ ≤ r'
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans hc

end

/-! ### Applying to decaying input sequences

Bring in the weights on the corner and assemble the final label sequence.
-/

def weights (q : ℝ) (i j : ℕ∞) : Weights := (decay q j, decay q i)

variable {q : ℝ}

theorem continuous_weights (h0 : 0 < q) (h1 : q < 1) :
    Continuous (Function.uncurry (weights q)) :=
  have h := continuous_decay ((Real.norm_of_nonneg h0.le).trans_lt h1)
  (h.comp continuous_snd).prodMk (h.comp continuous_fst)

theorem norm_decay (h0 : 0 < q) (h1 : q < 1) (i : ℕ∞) : ‖decay q i‖ ≤ 1 := by
  induction i with
  | top => rw [decay_top, norm_zero]; exact zero_le_one
  | coe i => rw [decay_nat, norm_pow, Real.norm_of_nonneg h0.le]; exact pow_le_one₀ h0.le h1.le

theorem norm_weights (h0 : 0 < q) (h1 : q < 1) (i j : ℕ∞) : ‖weights q i j‖ ≤ 1 :=
  mk_norm_le.mpr ⟨norm_decay h0 h1 j, norm_decay h0 h1 i⟩

/-- Input functions ready for use on the corner. -/
structure Inputs (F : D → X) (Ω : Set D)
    (Da : A →L[ℝ] A) (Db : B →L[ℝ] B)
    (s : Set P) (r q δ : ℝ) where
  H : E → X → X × X
  label : D → C(K, E)
  cd : ContDiff ℝ ∞ label
  label_p : ∀ t k, (label t k).1.1 = t.1
  label_w : ∀ t i j, (label t (i, j)).1.2 = weights q i j
  tail : ∀ R : ℝ, ∃ N : ℕ, ∀ i j : ℕ∞, N ≤ i + j →
    ∀ p a b z, ‖z‖ ≤ R → ∀ x : X,
      data (label (p, a, b, z) (i, j)) x = (p, decay Da (j + 1) a, decay Db i b, x)
  good : ∀ p ∈ s, ∀ a b, ‖a‖ ≤ r → ‖b‖ ≤ r →
    ∀ z i j x, (‖x‖ ≤ 3 * (‖z‖ + 1) ∨ i + j = ⊤) →
      GoodAt F Ω δ H (label (p, a, b, z) (i, j)) x

private theorem both_weights (q : ℝ) (i j : ℕ∞) :
    both (weights q i j) = decay q (i + j) := by
  change decay q j * decay q i = _
  induction i with
  | top => simp
  | coe i =>
    induction j with
    | top => simp
    | coe j => rw [← Nat.cast_add, decay_nat, decay_nat, decay_nat, pow_add, mul_comm]

omit [NormedSpace ℝ X] in
private theorem tail {χ : X × ℝ → ℝ} (h0 : 0 < q) (h1 : q < 1) {R : ℝ}
    (hχ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z, ‖z‖ ≤ R → χ (z, t) = 1) :
    ∃ N : ℕ, ∀ i j : ℕ∞, N ≤ i + j → ∀ z, ‖z‖ ≤ R → χ (z, both (weights q i j)) = 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).eventually hχ)
  refine ⟨N, fun i j => ?_⟩
  rw [both_weights]
  generalize i + j = k
  induction k with
  | top => exact fun _ => hχ.self_of_nhds
  | coe k => exact fun hk => hN k (ENat.natCast_le_natCast.mp hk)

private theorem scale {T : X →L[ℝ] X} (hT : ‖T‖ < q ^ (2 : ℕ))
    {i : K → ℕ∞} (hi : Continuous i) :
    ∃ L : X →L[ℝ] C(K, X), (∀ x k, ‖L x k‖ ≤ ‖x‖) ∧
      ∀ x k, decay q (i k) ^ (2 : ℕ) • L x k = decay T (i k) x := by
  have hq := (norm_nonneg _).trans_lt hT
  let V := (q ^ (2 : ℕ))⁻¹ • T
  have hV : ‖V‖ < 1 := by
    unfold V
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hq).le]
    exact (inv_mul_lt_iff₀ hq).mpr (hT.trans_eq (mul_one _).symm)
  let L : X →ₗ[ℝ] C(K, X) := {
    toFun := fun x => ⟨fun k => decay V (i k) x,
      ((continuous_decay hV).comp hi).clm_apply continuous_const⟩
    map_add' := fun x y => ContinuousMap.ext fun k => map_add (decay V (i k)) x y
    map_smul' := fun c x => ContinuousMap.ext fun k => map_smul (decay V (i k)) c x
  }
  have hb : ∀ x k, ‖L x k‖ ≤ ‖x‖ := fun x k => norm_decay_apply_le hV.le _ x
  have hc : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ := fun x =>
    ((L x).norm_le_of_nonempty.mpr (hb x)).trans_eq (one_mul _).symm
  refine ⟨L.mkContinuous _ hc, hb, fun x k => ?_⟩
  change decay q (i k) ^ (2 : ℕ) • decay V (i k) x = _
  induction i k with
  | top => simp
  | coe n =>
    rw [decay_nat, decay_nat, decay_nat, pow_right_comm]
    change ((q ^ (2 : ℕ)) ^ n • (V ^ n)) x = _
    rw [← smul_pow, show q ^ (2 : ℕ) • V = T from smul_inv_smul₀ hq.ne' _]

private theorem damper [CompleteSpace A]
    {χ : X × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (w : C(K, Weights))
    {z : P → X} {f : P → C(K, A)}
    (hz : ContDiff ℝ ∞ z) (hf : ContDiff ℝ ∞ f) :
    ∃ g : P → C(K, A), ContDiff ℝ ∞ g ∧
      ∀ p k, g p k = χ (z p, both (w k)) • f p k := by
  let v : C(K, ℝ) := ⟨fun k => both (w k), w.continuous.fst.mul w.continuous.snd⟩
  have h : ContDiff ℝ ∞ (fun t : (X × ℝ) × A => χ t.1 • t.2) :=
    (hχ.comp contDiff_fst).smul contDiff_snd
  let u := fun p => ((ContinuousMap.const K (z p)).prodMk v).prodMk (f p)
  have hu : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.mpr fun _ =>
    ContDiffAt.cprodMk (ContDiffAt.cprodMk (ContDiffAt.cconst hz.contDiffAt) contDiffAt_const)
      hf.contDiffAt
  refine ⟨fun p => superpose K _ (u p), contDiff_iff_contDiffAt.mpr (fun p =>
    (Superpose.contDiffAt (fun _ => h.contDiffAt)).comp _ hu.contDiffAt),
    fun p => superpose_apply (fun _ => h.continuous.continuousAt)⟩

private theorem decay_apply_succ (T : X →L[ℝ] X) (x : X) (j : ℕ∞) :
    decay T j (T x) = decay T (j + 1) x := by
  induction j with
  | top => simp
  | coe n =>
    rw [← Nat.cast_succ, decay_nat, decay_nat, pow_succ]
    rfl

/-- Constructing input functions. -/
theorem inputs [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ X]
    (d : StepHyp F Ω s r) (hδ : 0 < δ) (h0 : 0 < q) (h1 : q < 1)
    {Da : A →L[ℝ] A} {Db : B →L[ℝ] B} (ha : ‖Da‖ < q ^ (2 : ℕ)) (hb : ‖Db‖ < q ^ (2 : ℕ)) :
    ∃ r', 0 < r' ∧ r' < r ∧ Nonempty (Inputs F Ω Da Db s r' q δ) := by
  obtain ⟨r', hr', hr, χ, hχ, one, valid⟩ := prepare d hδ
  obtain ⟨L, hL, eL⟩ := scale ha continuous_snd
  obtain ⟨N, hN, eN⟩ := scale hb continuous_fst
  let w : C(K, Weights) := ⟨_, continuous_weights h0 h1⟩
  have hf : ContDiff ℝ ∞ (fun t : D => (L (Da t.2.1)).prodMk (N t.2.2.1)) :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      (ContDiffAt.cprodMk ((L.comp Da).contDiff.comp contDiff_snd.fst).contDiffAt
        (N.contDiff.comp contDiff_snd.snd.fst).contDiffAt)
  obtain ⟨g, hg, eg⟩ := damper hχ w contDiff_snd.snd.snd hf
  let seq (t : D) : C(K, E) := ((ContinuousMap.const K t.1).prodMk w).prodMk (g t)
  have eseq (p : P) (a : A) (b : B) (z : X) (k : K) :
      seq (p, a, b, z) k = ((p, w k), χ (z, both (w k)) • (L (Da a) k, N b k)) :=
    Prod.ext rfl (eg _ _)
  refine ⟨r', hr', hr, ⟨{
    H := response F
    label := seq
    cd := contDiff_iff_contDiffAt.mpr fun _ =>
      ContDiffAt.cprodMk (ContDiffAt.cprodMk (ContDiffAt.cconst contDiffAt_fst) contDiffAt_const)
        hg.contDiffAt
    label_p := fun _ _ => rfl
    label_w := fun _ _ _ => rfl
    tail := ?_
    good := ?_
  }⟩⟩
  · intro R
    obtain ⟨n, hn⟩ := tail h0 h1 (one R)
    refine ⟨n, fun i j hij p a b z hz x => ?_⟩
    have he : χ (z, both (w (i, j))) = 1 := hn i j hij z hz
    rw [eseq, he, one_smul]
    exact Prod.ext rfl (Prod.ext ((eL (Da a) (i, j)).trans (decay_apply_succ ..))
      (Prod.ext (eN b (i, j)) rfl))
  · intro p hp a b ha' hb' z i j x h
    have hT : ‖Da‖ ≤ 1 := ha.le.trans (pow_le_one₀ h0.le h1.le)
    have hbnd : ‖(L (Da a) (i, j), N b (i, j))‖ ≤ r' :=
      mk_norm_le.mpr ⟨(hL ..).trans
        ((Da.le_of_opNorm_le_of_le hT ha').trans_eq (one_mul _)), (hN ..).trans hb'⟩
    have hw : ‖w (i, j)‖ ≤ 1 := norm_weights h0 h1 i j
    rw [eseq]
    exact valid p hp _ hw _ hbnd z x (h.imp_right fun he => (both_weights q i j).trans
      ((congrArg (decay q) he).trans (decay_top q)))

end OAI.MathematicalPhysics.NewtonianGravity.Corner.Cut
