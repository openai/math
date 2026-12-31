module

public import OAI.MathematicalPhysics.NewtonianGravity.Bound
public import OAI.MathematicalPhysics.NewtonianGravity.Near
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Transport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Asymptotic $C^k$ estimates at points and on tubes

`CJet k l x r f w` states that derivatives (through order `k`) of `f i` at `x i` are
$O(w)$, using `r i` as unit length in the source. No uniform neighborhood is required
(in contrast to `CEst`). Includes eventual smoothness and strict positivity of the scales
`r`. Output weights `w` need not be positive; as usual in big-O it is their absolute
value that is used in the bounds.

`CEst k l x r f w` strengthens `CJet` from an estimate at the moving point `x i` to an
estimate throughout a tube (`near l x r`: a neighborhood with size comparable to `r`).
Equivalently (for eventually positive radii `r`), it is `CJet` at a variable point,
with `near l x r` as the index filter.

`CMov` (motion estimate) is the corresponding bound just for variation: we subtract the
value at the center `x i` before estimating. For `k ≥ 1`, by a Lipschitz estimate the
variation is automatically $o(w)$ in the tube filter. Consequently these estimates
can be composed freely, with all shrinkages of tubes implicit.

For implicit functions and stability estimates, see `ImplicitEst`.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

open Asymptotics

variable {E F G H ι ι' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {k j : ℕ} {l : Filter ι} {l' : Filter ι'} {x y : ι → E}
  {r s w v : ι → ℝ} {f f' : ι → E → F}

/-! ## Moving-point bounds -/

/-! ### Auxiliary lemmas on ultrafilters -/

/-- Gluing bounds (with a sufficiently large constant and sufficiently small domain)
over ultrafilters. Here `P` allows a side condition, typically positivity of a radius. -/
theorem ultra_bounds {P : ι → Prop} {Q : ℝ → ℝ → ι → Prop}
    (mono : ∀ i, P i → ∀ {C d C' d'}, C ≤ C' → d' ≤ d → Q C d i → Q C' d' i)
    (h : ∀ u : Ultrafilter ι, ↑u ≤ l →
      (∀ᶠ i in (u : Filter ι), P i) ∧ ∃ C > 0, ∃ d > 0, ∀ᶠ i in (u : Filter ι), Q C d i) :
    (∀ᶠ i in l, P i) ∧ ∃ C > 0, ∃ d > 0, ∀ᶠ i in l, Q C d i := by
  let R := {a : ℝ // 0 < a}
  have : Nonempty R := ⟨⟨1, one_pos⟩⟩
  let q (a : R × R) (i : ι) := P i ∧ Q a.1 a.2 i
  have dir : Directed (· ≤ ·) q := fun a b =>
    ⟨(⟨_, a.1.2.trans_le (le_max_left _ b.1.1)⟩, ⟨_, lt_min a.2.2 b.2.2⟩),
      fun i hi => ⟨hi.1, mono i hi.1 (le_max_left ..) (min_le_left ..) hi.2⟩,
      fun i hi => ⟨hi.1, mono i hi.1 (le_max_right ..) (min_le_right ..) hi.2⟩⟩
  obtain ⟨a, ha⟩ : ∃ a, ∀ᶠ i in l, q a i := by
    refine (Growth.exists_eventually_ultra dir).mpr fun u hu => ?_
    obtain ⟨hp, C, hC, d, hd, hq⟩ := h u hu
    exact ⟨(⟨C, hC⟩, ⟨d, hd⟩), hp.and hq⟩
  exact ⟨ha.mono (fun _ => And.left), _, a.1.2, _, a.2.2, ha.mono fun _ => And.right⟩

/-- An ultrafilter approaching a compact set must approach one of its points. -/
theorem ultra_compact {T : Type*} [TopologicalSpace T] {K : Set T} {σ : ι → T}
    (hK : IsCompact K) (hσ : Tendsto σ l (𝓝ˢ K)) {u : Ultrafilter ι} (hu : ↑u ≤ l) :
    ∃ t ∈ K, (u : Filter ι) ≤ l ⊓ comap σ (𝓝 t) := by
  have h := hK.disjoint_nhdsSet_right (l := ↑(u.map σ))
  simp only [Ultrafilter.disjoint_iff_not_le] at h
  have h' := (not_congr h).mp (not_not.mpr (hσ.mono_left hu))
  push Not at h'
  obtain ⟨t, ht, h''⟩ := h'
  exact ⟨t, ht, le_inf hu (map_le_iff_le_comap.mp h'')⟩

namespace CJet

/-! ### Basic API -/

theorem of_bound {m : ι → ℝ} (hr : ∀ᶠ i in l, 0 < r i) (hm : m =O[l] w)
    (h : ∀ᶠ i in l, CScaled k (r i) (f i) (x i) (m i)) :
    CJet k l x r f w := by
  obtain ⟨C, hC, hm⟩ := isBigO_iff'.mp hm
  exact ⟨hr, C, hC, (hm.and h).mono fun _ hi => hi.2.mono ((le_abs_self _).trans hi.1)⟩

private theorem bounds (h : CJet k l x r f w) :
    ∃ m, m =O[l] w ∧ ∀ᶠ i in l, CScaled k (r i) (f i) (x i) (m i) := by
  obtain ⟨C, _, h⟩ := h.bound
  exact ⟨_, (isBigO_refl w l).abs_left.const_mul_left C, h⟩

theorem mono (h : CJet k l x r f w) (hw : w =O[l] v) : CJet k l x r f v := by
  obtain ⟨_, hm, hb⟩ := h.bounds
  exact of_bound h.pos (hm.trans hw) hb

private theorem mono_pts {z : ι → G} {g : ι → G → H} (h : CJet k l x r f w)
    (imp : ∀ i {M}, CScaled k (r i) (f i) (x i) M → CScaled j (r i) (g i) (z i) M) :
    CJet j l z r g w := by
  obtain ⟨_, hm, hb⟩ := h.bounds
  exact of_bound h.pos hm (hb.mono fun i => imp i)

theorem of_le (h : CJet k l x r f w) (hj : j ≤ k) : CJet j l x r f w :=
  h.mono_pts fun _ _ hi => hi.of_le hj

theorem contDiffAt (h : CJet k l x r f w) :
    ∀ᶠ i in l, ContDiffAt ℝ k (f i) (x i) := by
  obtain ⟨_, _, hb⟩ := h.bounds
  exact hb.mono fun _ hi => hi.contDiffAt

theorem isBigO (h : CJet k l x r f w) : (fun i => f i (x i)) =O[l] w := by
  obtain ⟨C, _, hb⟩ := h.bound
  exact IsBigO.of_bound C (hb.mono fun _ hi => hi.norm_le)

theorem congr (h : CJet k l x r f w)
    (he : ∀ᶠ i in l, f' i =ᶠ[𝓝 (x i)] f i) :
    CJet k l x r f' w := by
  obtain ⟨_, hm, hb⟩ := h.bounds
  exact of_bound h.pos hm ((hb.and he).mono fun _ hi => hi.1.congr hi.2)

theorem reindex {a : ι' → ι} (h : CJet k l x r f w) (ha : Tendsto a l' l) :
    CJet k l' (fun i => x (a i)) (fun i => r (a i)) (fun i => f (a i)) (fun i => w (a i)) := by
  obtain ⟨hp, C, hC, hb⟩ := h
  exact ⟨ha.eventually hp, C, hC, ha.eventually hb⟩

theorem filter_mono {l₁ : Filter ι} (h : CJet k l x r f w) (hl : l₁ ≤ l) :
    CJet k l₁ x r f w :=
  h.reindex (tendsto_id'.mpr hl)

theorem ultra (h : ∀ u : Ultrafilter ι, ↑u ≤ l → CJet k ↑u x r f w) :
    CJet k l x r f w := by
  have hr := ultra_bounds (l := l) (P := fun i => 0 < r i)
    (Q := fun C _ i => CScaled k (r i) (f i) (x i) (C * |w i|))
    (fun _ _ _ _ _ _ le _ hi => hi.mono (mul_le_mul_of_nonneg_right le (abs_nonneg _)))
    (fun u hu => by
      obtain ⟨hp, C, hC, hb⟩ := h u hu
      exact ⟨hp, C, hC, 1, one_pos, hb⟩)
  obtain ⟨hp, C, hC, _, _, hb⟩ := hr
  exact ⟨hp, C, hC, hb⟩

theorem compact {T : Type*} [TopologicalSpace T] {K : Set T} {σ : ι → T}
    (hK : IsCompact K) (hσ : Tendsto σ l (𝓝ˢ K))
    (h : ∀ t ∈ K, CJet k (l ⊓ comap σ (𝓝 t)) x r f w) :
    CJet k l x r f w := by
  refine ultra fun u hu => ?_
  obtain ⟨t, ht, hu'⟩ := ultra_compact hK hσ hu
  exact (h t ht).filter_mono hu'

/-! ### Linear operations -/

theorem const {c : ι → F} (hr : ∀ᶠ i in l, 0 < r i) (hc : c =O[l] w) :
    CJet k l x r (fun i _ => c i) w :=
  of_bound hr hc.norm_left (Eventually.of_forall fun _ => CScaled.const _)

theorem zero (hr : ∀ᶠ i in l, 0 < r i) :
    CJet k l x r (fun _ _ => (0 : F)) w :=
  const hr (isBigO_zero ..)

theorem add (h : CJet k l x r f w) (h' : CJet k l x r f' w) :
    CJet k l x r (fun i y => f i y + f' i y) w := by
  obtain ⟨_, hm, hb⟩ := h.bounds
  obtain ⟨_, hn, hb'⟩ := h'.bounds
  exact of_bound h.pos (hm.add hn) ((hb.and hb').mono fun _ hi => hi.1.add hi.2)

theorem neg (h : CJet k l x r f w) : CJet k l x r (fun i y => -f i y) w :=
  h.mono_pts fun _ _ hi => hi.neg

theorem sub (h : CJet k l x r f w) (h' : CJet k l x r f' w) :
    CJet k l x r (fun i y => f i y - f' i y) w := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem translate {a : ι → E} (h : CJet k l (fun i => a i + x i) r f w) :
    CJet k l x r (fun i y => f i (a i + y)) w :=
  h.mono_pts fun _ _ hi => hi.translate

theorem sub_center (hr : ∀ᶠ i in l, 0 < r i) :
    CJet k l x r (fun i y => y - x i) r :=
  of_bound hr (isBigO_refl _ _).abs_left (Eventually.of_forall fun _ => CScaled.sub_id)

protected theorem id (hr : ∀ᶠ i in l, 0 < r i) (hx : x =O[l] r) :
    CJet k l x r (fun _ y => y) r := by
  simpa only [sub_add_cancel] using (sub_center (x := x) (k := k) hr).add (const hr hx)

theorem clm (A : F →L[ℝ] G) (h : CJet k l x r f w) :
    CJet k l x r (fun i y => A (f i y)) w := by
  obtain ⟨_, hm, hb⟩ := h.bounds
  exact of_bound h.pos (hm.const_mul_left _) (hb.mono fun _ hi => hi.clm A)

theorem fst {f : ι → E → F × G} (h : CJet k l x r f w) :
    CJet k l x r (fun i y => (f i y).1) w :=
  h.mono_pts fun _ _ hi => hi.fst

theorem snd {f : ι → E → F × G} (h : CJet k l x r f w) :
    CJet k l x r (fun i y => (f i y).2) w :=
  h.mono_pts fun _ _ hi => hi.snd

private theorem bound_top (h : CJet k l x r f w) :
    ∀ᶠ C in atTop, ∀ᶠ i in l, CScaled k (r i) (f i) (x i) (C * |w i|) := by
  obtain ⟨C, _, hb⟩ := h.bound
  exact (eventually_ge_atTop C).mono fun _ hc => hb.mono fun _ hi =>
    hi.mono (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

theorem prodMk {g : ι → E → G} (h : CJet k l x r f w) (h' : CJet k l x r g w) :
    CJet k l x r (fun i y => (f i y, g i y)) w := by
  obtain ⟨C, hC, hb, hb'⟩ :=
    ((eventually_gt_atTop 0).and (h.bound_top.and h'.bound_top)).exists
  exact ⟨h.pos, C, hC, (hb.and hb').mono fun _ hi =>
    (hi.1.prodMk hi.2).mono (max_le le_rfl le_rfl)⟩

section
variable {J : Type*} [Fintype J] {V : J → Type*}
  [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {f : ι → E → (j : J) → V j}

theorem pi (hr : ∀ᶠ i in l, 0 < r i)
    (h : ∀ j, CJet k l x r (fun i y => f i y j) w) :
    CJet k l x r f w := by
  obtain ⟨C, hC, hb⟩ :=
    ((eventually_gt_atTop 0).and (eventually_all.mpr fun j => (h j).bound_top)).exists
  exact ⟨hr, C, hC, (eventually_all.mpr hb).mono fun _ =>
    CScaled.pi (mul_nonneg hC.le (abs_nonneg _))⟩

theorem apply (h : CJet k l x r f w) (j : J) :
    CJet k l x r (fun i y => f i y j) w :=
  h.mono_pts fun _ _ hi => hi.apply j

end

theorem sum {J : Type*} {S : Finset J} {f : J → ι → E → F}
    (hr : ∀ᶠ i in l, 0 < r i)
    (h : ∀ j ∈ S, CJet k l x r (f j) w) :
    CJet k l x r (fun i y => ∑ j ∈ S, f j i y) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hr
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun i hi => h i (by simp [hi]))

theorem sum_sigma {J : ι → Type*} [∀ i, Fintype (J i)]
    {f : (i : ι) → J i → E → F} {w : (i : ι) → J i → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i)
    (h : CJet k (comap (Sigma.fst (β := J)) l)
      (fun z => x z.1) (fun z => r z.1)
      (fun z => f z.1 z.2) (fun z => w z.1 z.2)) :
    CJet k l x r (fun i y => ∑ j, f i j y) (fun i => ∑ j, |w i j|) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  refine ⟨hr, C, hC, (eventually_comap.mp hb).mono fun i hi => ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), Finset.mul_sum]
  exact CScaled.sum fun j _ => hi ⟨i, j⟩ rfl

theorem sum_wide {J : Type*} {S : ι → Finset J} {f : ι → J → E → F} {w : ι → J → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i)
    (h : CJet k (wide l (fun i => (S i : Set J)))
      (fun z => x z.1) (fun z => r z.1)
      (fun z => f z.1 z.2) (fun z => w z.1 z.2)) :
    CJet k l x r (fun i y => ∑ j ∈ S i, f i j y) (fun i => ∑ j ∈ S i, |w i j|) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  refine ⟨hr, C, hC, (eventually_wide.mp hb).mono fun i hi => ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), Finset.mul_sum]
  exact CScaled.sum hi

/-! ### Products -/

theorem bilin {g : ι → E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (h : CJet k l x r f w) (h' : CJet k l x r g v) :
    CJet k l x r (fun i y => B (f i y) (g i y)) (fun i => w i * v i) := by
  obtain ⟨_, hm, hb⟩ := h.bounds
  obtain ⟨_, hn, hb'⟩ := h'.bounds
  exact of_bound h.pos ((hm.const_mul_left _).mul hn)
    ((hb.and hb').mono fun _ hi => hi.1.bilin B hi.2)

theorem clm_apply {A : ι → E → F →L[ℝ] G}
    (h : CJet k l x r A w) (h' : CJet k l x r f v) :
    CJet k l x r (fun i y => A i y (f i y)) (fun i => w i * v i) := by
  obtain ⟨_, hm, hb⟩ := h.bounds
  obtain ⟨_, hn, hb'⟩ := h'.bounds
  exact of_bound h.pos ((hm.const_mul_left _).mul hn)
    ((hb.and hb').mono fun _ hi => hi.1.clm_apply hi.2)

theorem smul {g : ι → E → ℝ} (h : CJet k l x r g w) (h' : CJet k l x r f v) :
    CJet k l x r (fun i y => g i y • f i y) (fun i => w i * v i) :=
  h.bilin (ContinuousLinearMap.lsmul ℝ ℝ) h'

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : ι → E → R}

theorem mul (h : CJet k l x r f w) (h' : CJet k l x r g v) :
    CJet k l x r (fun i y => f i y * g i y) (fun i => w i * v i) :=
  h.bilin (ContinuousLinearMap.mul ℝ R) h'

theorem pow (h : CJet k l x r f w) (n : ℕ) :
    CJet k l x r (fun i y => f i y ^ n) (fun i => w i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact const h.pos (isBigO_const_one ..)
  | succ n ih => simp only [pow_succ]; exact ih.mul h

end

/-! ### Composition and rescaling -/

theorem comp' {g : ι → F → G}
    (hg : CJet k l (fun i => f i (x i)) w g v)
    (hf : CJet k l x r (fun i y => f i y - f i (x i)) w) :
    CJet k l x r (fun i y => g i (f i y)) v := by
  obtain ⟨M, _, hf'⟩ := hf.bound
  obtain ⟨_, hn, hg'⟩ := hg.bounds
  refine of_bound hf.pos (hn.const_mul_left ((max 1 M)^k * k.factorial)) ?_
  filter_upwards [hg.pos, hf', hg'] with i hi hfi hgi
  rw [abs_of_pos hi] at hfi
  rw [mul_assoc, mul_comm]
  exact hgi.comp_factor hfi hi

theorem comp {g : ι → F → G}
    (hg : CJet k l (fun i => f i (x i)) w g v) (hf : CJet k l x r f w) :
    CJet k l x r (fun i y => g i (f i y)) v :=
  hg.comp' (hf.sub (const hf.pos hf.isBigO))

theorem post {g : ι → F → G}
    (hf : CJet k l x r f w) (hg : CJet k l (fun i => f i (x i)) w g v) :
    CJet k l x r (fun i y => g i (f i y)) v :=
  hg.comp hf

theorem shrink (h : CJet k l x r f w) (hs : ∀ᶠ i in l, 0 < s i) (hsr : s =O[l] r) :
    CJet k l x s f w :=
  h.comp' (f := fun _ y => y) ((sub_center hs).mono hsr)

theorem comp_clm {A : ι → G →L[ℝ] E} {z : ι → G}
    (h : CJet k l (fun i => A i (z i)) r f w)
    (hs : ∀ᶠ i in l, 0 < s i) (hA : (fun i => ‖A i‖ * s i) =O[l] r) :
    CJet k l z s (fun i y => f i (A i y)) w := by
  refine h.comp' (f := fun i y => A i y) (of_bound hs hA (hs.mono fun i hi => ?_))
  simp only [← map_sub]
  exact (CScaled.sub_id.clm (A i)).mono (by rw [abs_of_pos hi])

theorem rescale (h : CJet k l x r f w) :
    CJet k l (fun _ => 0) (fun _ => 1) (fun i y => f i (x i + r i • y)) w := by
  obtain ⟨C, hC, hb⟩ := h.bound
  exact ⟨Eventually.of_forall (fun _ => one_pos), C, hC,
    hb.mono fun _ hi => cScaled_one.mpr hi.rescale⟩

theorem of_rescale (hr : ∀ᶠ i in l, 0 < r i)
    (h : CJet k l (fun _ => 0) (fun _ => 1) (fun i y => f i (x i + r i • y)) w) :
    CJet k l x r f w := by
  obtain ⟨C, hC, hb⟩ := h.bound
  exact ⟨hr, C, hC, (hr.and hb).mono fun _ hi =>
    CScaled.of_rescale hi.1.ne' (cScaled_one.mp hi.2)⟩

/-! ### Derivatives -/

protected theorem fderiv (h : CJet k l x r f w) (hj : j + 1 ≤ k) :
    CJet j l x r (fun i => fderiv ℝ (f i)) (fun i => w i / r i) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  refine ⟨h.pos, C, hC, (h.pos.and hb).mono fun _ hi => ?_⟩
  rw [abs_div, ← mul_div_assoc]
  exact (hi.2.of_le hj).fderiv hi.1.ne'

protected theorem iteratedFDeriv (h : CJet k l x r f w) (n : ℕ) (hj : j + n ≤ k) :
    CJet j l x r (fun i => iteratedFDeriv ℝ n (f i)) (fun i => w i / r i ^ n) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  refine ⟨h.pos, C, hC, (h.pos.and hb).mono fun _ hi => ?_⟩
  rw [abs_div, abs_pow, ← mul_div_assoc]
  exact hi.2.iteratedFDeriv n hj hi.1.ne'

theorem of_fderiv
    (hd : CJet k l x r (fun i => fderiv ℝ (f i)) (fun i => w i / r i))
    (hf : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i), DifferentiableAt ℝ (f i) y)
    (h0 : (fun i => f i (x i)) =O[l] w) :
    CJet (k+1) l x r f w := by
  obtain ⟨C, hC, hb, hx⟩ := ((eventually_gt_atTop 0).and
    (hd.bound_top.and (isBigO_iff_eventually.mp h0))).exists
  refine ⟨hd.pos, C, hC, ?_⟩
  filter_upwards [hd.pos, hb, hf, hx] with i hi hb hf hx
  exact hb.of_fderiv hf hx (by rw [abs_div, mul_assoc,
    div_mul_cancel₀ _ (abs_pos.mpr hi.ne').ne'])

end CJet

/-! ## Tube estimates -/

namespace CEst

/-! ### Basic API -/

theorem of_jet (hr : ∀ᶠ i in l, 0 < r i)
    (h : CJet k (near l x r) Prod.snd (fun z => r z.1) (fun z => f z.1) (fun z => w z.1)) :
    CEst k l x r f w :=
  ⟨hr, h.bound⟩

theorem jet_near (h : CEst k l x r f w) :
    CJet k (near l x r) Prod.snd (fun z => r z.1) (fun z => f z.1) (fun z => w z.1) :=
  ⟨near_pos, h.bound⟩

theorem jet (h : CEst k l x r f w) : CJet k l x r f w :=
  h.jet_near.reindex (tendsto_center_near h.pos)

theorem contDiffAt (h : CEst k l x r f w) :
    ∀ᶠ z in near l x r, ContDiffAt ℝ k (f z.1) z.2 :=
  h.jet_near.contDiffAt

theorem bound_ball (h : CEst k l x r f w) :
    ∃ d > 0, ∃ C > 0, ∀ᶠ i in l, ∀ y ∈ ball (x i) (d * r i),
      CScaled k (r i) (f i) y (C * |w i|) := by
  obtain ⟨C, hC, d, hd, hb⟩ := h.bound
  exact ⟨d, hd, C, hC, hb⟩

theorem isBigO (h : CEst k l x r f w) : (fun i => f i (x i)) =O[l] w :=
  h.jet.isBigO

protected theorem near (h : CEst k l x r f w) :
    CEst k (near l x r) Prod.snd (fun z => r z.1) (fun z => f z.1) (fun z => w z.1) :=
  of_jet near_pos (h.jet_near.reindex tendsto_near_near)

theorem of_le (h : CEst k l x r f w) (hj : j ≤ k) : CEst j l x r f w :=
  of_jet h.pos (h.jet_near.of_le hj)

theorem mono (h : CEst k l x r f w) (hw : w =O[l] v) : CEst k l x r f v :=
  of_jet h.pos (h.jet_near.mono (hw.comp_tendsto tendsto_fst_near))

theorem shrink (h : CEst k l x r f w) (hs : ∀ᶠ i in l, 0 < s i) (hsr : s =O[l] r) :
    CEst k l x s f w :=
  of_jet hs <| (h.jet_near.filter_mono (near_shrink h.pos hsr)).shrink near_pos
    (hsr.comp_tendsto tendsto_fst_near)

theorem move (h : CEst k l x r f w) (hy : (fun i => y i - x i) =o[l] r) :
    CEst k l y r f w :=
  of_jet h.pos (by rw [near_move hy]; exact h.jet_near)

theorem congr (h : CEst k l x r f w) (he : ∀ᶠ z in near l x r, f' z.1 z.2 = f z.1 z.2) :
    CEst k l x r f' w :=
  of_jet h.pos (h.jet_near.congr (eventually_near_nhds he))

theorem reindex {a : ι' → ι} (h : CEst k l x r f w) (ha : Tendsto a l' l) :
    CEst k l' (fun i => x (a i)) (fun i => r (a i)) (fun i => f (a i)) (fun i => w (a i)) :=
  of_jet (ha.eventually h.pos) (h.jet_near.reindex (tendsto_reindex_near ha))

theorem filter_mono {l₁ : Filter ι} (h : CEst k l x r f w) (hl : l₁ ≤ l) :
    CEst k l₁ x r f w :=
  h.reindex (tendsto_id'.mpr hl)

theorem ultra (h : ∀ u : Ultrafilter ι, ↑u ≤ l → CEst k ↑u x r f w) :
    CEst k l x r f w := by
  have hr := ultra_bounds (l := l) (P := fun i => 0 < r i)
    (Q := fun C d i => ∀ y ∈ ball (x i) (d * r i), CScaled k (r i) (f i) y (C * |w i|))
    (fun _ hp _ _ _ _ hC hd hi y hy =>
      (hi y (ball_subset_ball (mul_le_mul_of_nonneg_right hd hp.le) hy)).mono
        (mul_le_mul_of_nonneg_right hC (abs_nonneg _)))
    (fun u hu => ⟨(h u hu).pos, (h u hu).bound⟩)
  exact ⟨hr.1, hr.2⟩

theorem compact {T : Type*} [TopologicalSpace T] {K : Set T} {σ : ι → T}
    (hK : IsCompact K) (hσ : Tendsto σ l (𝓝ˢ K))
    (h : ∀ t ∈ K, CEst k (l ⊓ comap σ (𝓝 t)) x r f w) :
    CEst k l x r f w := by
  refine ultra fun u hu => ?_
  obtain ⟨t, ht, hu'⟩ := ultra_compact hK hσ hu
  exact (h t ht).filter_mono hu'

theorem fixed {f : E → F} {a : E} (hf : ContDiffAt ℝ k f a) (hx : Tendsto x l (𝓝 a)) :
    CEst k l x (fun _ => 1) (fun _ => f) (fun _ => 1) := by
  have ht : (fun i => x i - a) =o[l] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hx)
  obtain ⟨C, hC⟩ := exists_gt (jNorm k f a)
  refine move (x := fun _ => a)
    ⟨Eventually.of_forall (fun _ => one_pos), C, jNorm_nonneg.trans_lt hC, ?_⟩ ht
  rw [near_const]
  simp only [abs_one, mul_one, cScaled_one]
  exact tendsto_snd.eventually ((cBound_jNorm hf).eventually hC)

theorem fixed_compact {f : E → F} {K : Set E} (hK : IsCompact K)
    (hf : ∀ a ∈ K, ContDiffAt ℝ k f a) (hx : Tendsto x l (𝓝ˢ K)) :
    CEst k l x (fun _ => 1) (fun _ => f) (fun _ => 1) :=
  compact hK hx fun a ha => fixed (hf a ha) (map_le_iff_le_comap.mpr inf_le_right)

/-! ### Algebra -/

theorem zero (hr : ∀ᶠ i in l, 0 < r i) :
    CEst k l x r (fun _ _ => (0 : F)) w :=
  of_jet hr (CJet.zero near_pos)

theorem const {c : ι → F} (hr : ∀ᶠ i in l, 0 < r i) (hc : c =O[l] w) :
    CEst k l x r (fun i _ => c i) w :=
  of_jet hr (CJet.const near_pos (hc.comp_tendsto tendsto_fst_near))

theorem add (h : CEst k l x r f w) (h' : CEst k l x r f' w) :
    CEst k l x r (fun i y => f i y + f' i y) w :=
  of_jet h.pos (h.jet_near.add h'.jet_near)

theorem neg (h : CEst k l x r f w) : CEst k l x r (fun i y => -f i y) w :=
  of_jet h.pos h.jet_near.neg

theorem sub (h : CEst k l x r f w) (h' : CEst k l x r f' w) :
    CEst k l x r (fun i y => f i y - f' i y) w :=
  of_jet h.pos (h.jet_near.sub h'.jet_near)

theorem clm (A : F →L[ℝ] G) (h : CEst k l x r f w) :
    CEst k l x r (fun i y => A (f i y)) w :=
  of_jet h.pos (h.jet_near.clm A)

theorem prodMk {g : ι → E → G} (h : CEst k l x r f w) (h' : CEst k l x r g w) :
    CEst k l x r (fun i y => (f i y, g i y)) w :=
  of_jet h.pos (h.jet_near.prodMk h'.jet_near)

theorem fst {f : ι → E → F × G} (h : CEst k l x r f w) :
    CEst k l x r (fun i y => (f i y).1) w :=
  of_jet h.pos h.jet_near.fst

theorem snd {f : ι → E → F × G} (h : CEst k l x r f w) :
    CEst k l x r (fun i y => (f i y).2) w :=
  of_jet h.pos h.jet_near.snd

section
variable {J : Type*} [Fintype J] {V : J → Type*}
  [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {f : ι → E → (j : J) → V j}

theorem pi (hr : ∀ᶠ i in l, 0 < r i)
    (h : ∀ j, CEst k l x r (fun i y => f i y j) w) :
    CEst k l x r f w :=
  of_jet hr (CJet.pi near_pos fun j => (h j).jet_near)

theorem apply (h : CEst k l x r f w) (j : J) :
    CEst k l x r (fun i y => f i y j) w :=
  of_jet h.pos (h.jet_near.apply j)

end

theorem bilin {g : ι → E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (h : CEst k l x r f w) (h' : CEst k l x r g v) :
    CEst k l x r (fun i y => B (f i y) (g i y)) (fun i => w i * v i) :=
  of_jet h.pos (h.jet_near.bilin B h'.jet_near)

theorem clm_apply {A : ι → E → F →L[ℝ] G}
    (h : CEst k l x r A w) (h' : CEst k l x r f v) :
    CEst k l x r (fun i y => A i y (f i y)) (fun i => w i * v i) :=
  of_jet h.pos (h.jet_near.clm_apply h'.jet_near)

theorem smul {g : ι → E → ℝ} (h : CEst k l x r g w) (h' : CEst k l x r f v) :
    CEst k l x r (fun i y => g i y • f i y) (fun i => w i * v i) :=
  of_jet h.pos (h.jet_near.smul h'.jet_near)

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : ι → E → R}

theorem mul (h : CEst k l x r f w) (h' : CEst k l x r g v) :
    CEst k l x r (fun i y => f i y * g i y) (fun i => w i * v i) :=
  of_jet h.pos (h.jet_near.mul h'.jet_near)

theorem pow (h : CEst k l x r f w) (n : ℕ) :
    CEst k l x r (fun i y => f i y ^ n) (fun i => w i ^ n) :=
  of_jet h.pos (h.jet_near.pow n)

end

theorem sum {J : Type*} {S : Finset J} {f : J → ι → E → F}
    (hr : ∀ᶠ i in l, 0 < r i)
    (h : ∀ j ∈ S, CEst k l x r (f j) w) :
    CEst k l x r (fun i y => ∑ j ∈ S, f j i y) w :=
  of_jet hr (CJet.sum near_pos fun j hj => (h j hj).jet_near)

theorem sum_sigma {J : ι → Type*} [∀ i, Fintype (J i)]
    {f : (i : ι) → J i → E → F} {w : (i : ι) → J i → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i)
    (h : CEst k (comap (Sigma.fst (β := J)) l)
      (fun z => x z.1) (fun z => r z.1)
      (fun z => f z.1 z.2) (fun z => w z.1 z.2)) :
    CEst k l x r (fun i y => ∑ j, f i j y) (fun i => ∑ j, |w i j|) := by
  obtain ⟨C, hC, d, hd, hb⟩ := h.bound
  refine ⟨hr, C, hC, d, hd, (eventually_comap.mp hb).mono fun i hi y hy => ?_⟩
  simp only [mem_ofPred]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), Finset.mul_sum]
  exact CScaled.sum fun j _ => hi ⟨i, j⟩ rfl y hy

theorem sum_wide {J : Type*} {S : ι → Finset J} {f : ι → J → E → F} {w : ι → J → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i)
    (h : CEst k (wide l (fun i => (S i : Set J)))
      (fun z => x z.1) (fun z => r z.1)
      (fun z => f z.1 z.2) (fun z => w z.1 z.2)) :
    CEst k l x r (fun i y => ∑ j ∈ S i, f i j y) (fun i => ∑ j ∈ S i, |w i j|) := by
  obtain ⟨C, hC, d, hd, hb⟩ := h.bound
  refine ⟨hr, C, hC, d, hd, (eventually_wide.mp hb).mono fun i hi y hy => ?_⟩
  simp only [mem_ofPred]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), Finset.mul_sum]
  exact CScaled.sum fun j hj => hi j hj y hy

theorem sub_center (hr : ∀ᶠ i in l, 0 < r i) :
    CEst k l x r (fun i y => y - x i) r := by
  refine of_jet hr ?_
  have c := CJet.const (x := Prod.snd) (k := k) near_pos (littleO_near (l := l)
    (x := x) (r := r)).isBigO
  simpa only [sub_add_sub_cancel] using (CJet.sub_center near_pos).add c

protected theorem id (hr : ∀ᶠ i in l, 0 < r i) (hx : x =O[l] r) :
    CEst k l x r (fun _ y => y) r := by
  simpa only [sub_add_cancel] using (sub_center (x := x) (k := k) hr).add (const hr hx)

theorem mov (h : CEst k l x r f w) : CMov k l x r f w :=
  h.sub (const h.pos h.isBigO)

end CEst

namespace CMov

/-! ### Variation bounds: basic API -/

theorem est (h : CMov k l x r f w) :
    CEst k l x r (fun i y => f i y - f i (x i)) w := h

theorem pos (h : CMov k l x r f w) : ∀ᶠ i in l, 0 < r i :=
  h.est.pos

theorem toEst (h : CMov k l x r f w) (h0 : (fun i => f i (x i)) =O[l] w) :
    CEst k l x r f w := by
  simpa only [sub_add_cancel] using h.est.add (CEst.const h.pos h0)

theorem of_le (h : CMov k l x r f w) (hj : j ≤ k) : CMov j l x r f w :=
  h.est.of_le hj

theorem mono (h : CMov k l x r f w) (hw : w =O[l] v) : CMov k l x r f v :=
  h.est.mono hw

theorem shrink (h : CMov k l x r f w) (hs : ∀ᶠ i in l, 0 < s i) (hsr : s =O[l] r) :
    CMov k l x s f w :=
  h.est.shrink hs hsr

theorem reindex {a : ι' → ι} (h : CMov k l x r f w) (ha : Tendsto a l' l) :
    CMov k l' (fun i => x (a i)) (fun i => r (a i)) (fun i => f (a i)) (fun i => w (a i)) :=
  h.est.reindex ha

theorem filter_mono {l₁ : Filter ι} (h : CMov k l x r f w) (hl : l₁ ≤ l) :
    CMov k l₁ x r f w :=
  h.est.filter_mono hl

theorem ultra (h : ∀ u : Ultrafilter ι, ↑u ≤ l → CMov k ↑u x r f w) :
    CMov k l x r f w :=
  CEst.ultra h

theorem compact {T : Type*} [TopologicalSpace T] {K : Set T} {σ : ι → T}
    (hK : IsCompact K) (hσ : Tendsto σ l (𝓝ˢ K))
    (h : ∀ t ∈ K, CMov k (l ⊓ comap σ (𝓝 t)) x r f w) :
    CMov k l x r f w :=
  CEst.compact hK hσ h

theorem move (h : CMov k l x r f w) (hy : (fun i => y i - x i) =o[l] r) :
    CMov k l y r f w := by
  simpa only [CMov, sub_sub_sub_cancel_right] using (h.est.move hy).mov.est

protected theorem near (h : CMov k l x r f w) :
    CMov k (near l x r) Prod.snd (fun z => r z.1) (fun z => f z.1) (fun z => w z.1) := by
  simpa only [CMov, sub_sub_sub_cancel_right] using h.est.near.mov.est

theorem congr (h : CMov k l x r f w) (he : ∀ᶠ z in near l x r, f' z.1 z.2 = f z.1 z.2) :
    CMov k l x r f' w := by
  have hx := (tendsto_center_near h.pos).eventually he
  exact h.est.congr ((he.and (tendsto_fst_near.eventually hx)).mono fun _ hi =>
    congrArg₂ (· - ·) hi.1 hi.2)

theorem const (hr : ∀ᶠ i in l, 0 < r i) (c : ι → F) :
    CMov k l x r (fun i _ => c i) w := by
  simp only [CMov, sub_self]
  exact CEst.zero hr

theorem zero (hr : ∀ᶠ i in l, 0 < r i) :
    CMov k l x r (fun _ _ => (0 : F)) w :=
  const hr _

protected theorem id (hr : ∀ᶠ i in l, 0 < r i) :
    CMov k l x r (fun _ y => y) r :=
  CEst.sub_center hr

theorem add (h : CMov k l x r f w) (h' : CMov k l x r f' w) :
    CMov k l x r (fun i y => f i y + f' i y) w := by
  simp only [CMov, add_sub_add_comm]
  exact h.est.add h'.est

theorem neg (h : CMov k l x r f w) : CMov k l x r (fun i y => -f i y) w := by
  simpa only [CMov, neg_sub_neg, neg_sub] using h.est.neg

theorem sub (h : CMov k l x r f w) (h' : CMov k l x r f' w) :
    CMov k l x r (fun i y => f i y - f' i y) w := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem prodMk {g : ι → E → G} (h : CMov k l x r f w) (h' : CMov k l x r g w) :
    CMov k l x r (fun i y => (f i y, g i y)) w :=
  h.est.prodMk h'.est

theorem fst {f : ι → E → F × G} (h : CMov k l x r f w) :
    CMov k l x r (fun i y => (f i y).1) w :=
  h.est.fst

theorem snd {f : ι → E → F × G} (h : CMov k l x r f w) :
    CMov k l x r (fun i y => (f i y).2) w :=
  h.est.snd

theorem clm (A : F →L[ℝ] G) (h : CMov k l x r f w) :
    CMov k l x r (fun i y => A (f i y)) w := by
  simpa only [CMov, map_sub] using h.est.clm A

end CMov

/-! ### Derivatives and Lipschitz estimates -/

namespace CEst

protected theorem fderiv (h : CEst k l x r f w) (hj : j + 1 ≤ k) :
    CEst j l x r (fun i => fderiv ℝ (f i)) (fun i => w i / r i) :=
  of_jet h.pos (h.jet_near.fderiv hj)

protected theorem iteratedFDeriv (h : CEst k l x r f w) (n : ℕ) (hj : j + n ≤ k) :
    CEst j l x r (fun i => iteratedFDeriv ℝ n (f i)) (fun i => w i / r i ^ n) :=
  of_jet h.pos (h.jet_near.iteratedFDeriv n hj)

private theorem lip_aux
    (hd : CEst k l x r (fun i => fderiv ℝ (f i)) (fun i => w i / r i))
    (hf : ∀ᶠ z in near l x r, DifferentiableAt ℝ (f z.1) z.2) :
    ∃ d > 0, ∃ C > 0, ∀ᶠ i in l,
      ∀ y ∈ ball (x i) (d * r i), ∀ z ∈ ball (x i) (d * r i),
        dist (f i y) (f i z) ≤ C * |w i| / r i * dist y z := by
  obtain ⟨C, hC, hb⟩ := isBigO_iff'.mp hd.jet_near.isBigO
  obtain ⟨d, hd', hb⟩ := eventually_near.mp (hf.and hb)
  refine ⟨d, hd', C, hC, (hd.pos.and hb).mono ?_⟩
  rintro i ⟨hp, hi⟩ y hy z hz
  rw [dist_eq_norm, dist_eq_norm, mul_div_assoc, ← abs_of_pos hp, ← abs_div]
  exact (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (hi v hv).1) (fun v hv => (hi v hv).2) hz hy

private theorem little_aux
    (hd : CEst k l x r (fun i => fderiv ℝ (f i)) (fun i => w i / r i))
    (hf : ∀ᶠ z in near l x r, DifferentiableAt ℝ (f z.1) z.2) :
    (fun z => f z.1 z.2 - f z.1 (x z.1)) =o[near l x r] (fun z => w z.1) := by
  obtain ⟨d, hd', C, _, hb⟩ := lip_aux hd hf
  have h := (isBigO_refl (fun z => |w z.1| / r z.1) (near l x r)).const_mul_left C
  refine isLittleO_abs_right.mp <| IsBigO.trans_isLittleO (IsBigO.of_norm_eventuallyLE ?_)
    ((h.mul_isLittleO littleO_near.norm_left).trans_eventuallyEq
      (near_pos.mono fun _ hp => div_mul_cancel₀ _ hp.ne'))
  filter_upwards [tendsto_fst_near.eventually hb, near_ball hd', near_pos] with z hb hz hp
  simpa only [dist_eq_norm, mul_div_assoc] using hb _ hz _ (mem_ball_self (mul_pos hd' hp))

theorem of_fderiv
    (hd : CEst k l x r (fun i => fderiv ℝ (f i)) (fun i => w i / r i))
    (hf : ∀ᶠ z in near l x r, DifferentiableAt ℝ (f z.1) z.2)
    (h0 : (fun i => f i (x i)) =O[l] w) :
    CEst (k+1) l x r f w := by
  refine of_jet hd.pos (CJet.of_fderiv hd.jet_near (eventually_near_nhds hf) ?_)
  exact ((little_aux hd hf).isBigO.add (h0.comp_tendsto tendsto_fst_near)).congr_left
    fun _ => sub_add_cancel ..

end CEst

namespace CMov

private theorem diff (h : CMov k l x r f w) (hk : 1 ≤ k) :
    ∀ᶠ z in near l x r, DifferentiableAt ℝ (f z.1) z.2 := by
  refine h.est.contDiffAt.mono fun z hz => ?_
  have hd := hz.differentiableAt (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk))
  simpa only [sub_add_cancel] using hd.add_const (f z.1 (x z.1))

protected theorem fderiv (h : CMov k l x r f w) (hj : j + 1 ≤ k) :
    CEst j l x r (fun i => fderiv ℝ (f i)) (fun i => w i / r i) :=
  (h.est.fderiv hj).congr (Eventually.of_forall fun _ => (fderiv_sub_const _).symm)

theorem lip (h : CMov k l x r f w) (hk : 1 ≤ k) :
    ∃ d > 0, ∃ C > 0, ∀ᶠ i in l,
      ∀ y ∈ ball (x i) (d * r i), ∀ z ∈ ball (x i) (d * r i),
        dist (f i y) (f i z) ≤ C * |w i| / r i * dist y z :=
  CEst.lip_aux (h.fderiv (j := 0) hk) (h.diff hk)

theorem littleO (h : CMov k l x r f w) (hk : 1 ≤ k) :
    (fun z => f z.1 z.2 - f z.1 (x z.1)) =o[near l x r] (fun z => w z.1) :=
  CEst.little_aux (h.fderiv (j := 0) hk) (h.diff hk)

theorem tendsto (h : CMov k l x r f w) (hk : 1 ≤ k) (hw : ∀ᶠ i in l, 0 < w i) :
    Tendsto (fun z => (z.1, f z.1 z.2)) (near l x r) (near l (fun i => f i (x i)) w) :=
  tendsto_near_iff.mpr ⟨tendsto_fst_near, tendsto_fst_near.eventually hw, h.littleO hk⟩

/-- Recover a variation bound from an estimate on the derivative. -/
theorem mk_fderiv
    (hd : CEst k l x r (fun i => fderiv ℝ (f i)) (fun i => w i / r i))
    (hf : ∀ᶠ z in near l x r, DifferentiableAt ℝ (f z.1) z.2) :
    CMov (k+1) l x r f w :=
  CEst.of_fderiv (hd.congr (Eventually.of_forall fun _ => fderiv_sub_const _))
    (hf.mono fun _ hi => hi.sub_const _) (isBigO_refl_left ..)

theorem variation (h : CMov k l x r f w) (hk : 1 ≤ k)
    (hs : ∀ᶠ i in l, 0 < s i) (hsr : s =O[l] r) :
    CMov k l x s f (fun i => w i * s i / r i) := by
  obtain _ | k := k
  · cases hk
  · refine mk_fderiv (((h.fderiv le_rfl).shrink hs hsr).mono ?_) ((h.shrink hs hsr).diff hk)
    exact (isBigO_refl ..).trans_eventuallyEq (hs.mono fun i hi => by
      dsimp only
      rw [mul_div_right_comm, mul_div_cancel_right₀ _ hi.ne'])

end CMov

/-! ### Composition -/

namespace CEst

theorem littleO (h : CEst k l x r f w) (hk : 1 ≤ k) :
    (fun z => f z.1 z.2 - f z.1 (x z.1)) =o[near l x r] (fun z => w z.1) :=
  h.mov.littleO hk

theorem tendsto (h : CEst k l x r f w) (hk : 1 ≤ k) (hw : ∀ᶠ i in l, 0 < w i) :
    Tendsto (fun z => (z.1, f z.1 z.2)) (near l x r) (near l (fun i => f i (x i)) w) :=
  h.mov.tendsto hk hw

/-- Composition with a motion estimate. Suitable also at order zero and when the
intermediate value at the center is slightly off-center. -/
theorem comp_mov_tendsto {g : ι → F → G} {y : ι → F} (hg : CEst k l y w g v)
    (hf : CMov k l x r f w)
    (ht : Tendsto (fun z => (z.1, f z.1 z.2)) (near l x r) (near l y w)) :
    CEst k l x r (fun i y => g i (f i y)) v :=
  of_jet hf.pos ((hg.jet_near.reindex ht).comp'
    (x := Prod.snd) (f := fun z => f z.1) hf.near.est.jet)

/-- Composition also allowing outer order zero (inner estimate of order at least one). -/
theorem comp_mov_of_le {g : ι → F → G}
    (hg : CEst j l (fun i => f i (x i)) w g v) (hf : CMov k l x r f w)
    (hj : j ≤ k) (hk : 1 ≤ k) :
    CEst j l x r (fun i y => g i (f i y)) v :=
  hg.comp_mov_tendsto (hf.of_le hj) (hf.tendsto hk hg.pos)

theorem comp_mov {g : ι → F → G}
    (hg : CEst k l (fun i => f i (x i)) w g v) (hf : CMov k l x r f w) (hk : 1 ≤ k) :
    CEst k l x r (fun i y => g i (f i y)) v :=
  hg.comp_mov_of_le hf le_rfl hk

theorem comp {g : ι → F → G}
    (hg : CEst k l (fun i => f i (x i)) w g v) (hf : CEst k l x r f w) (hk : 1 ≤ k) :
    CEst k l x r (fun i y => g i (f i y)) v :=
  hg.comp_mov hf.mov hk

theorem post {g : ι → F → G}
    (hf : CEst k l x r f w) (hg : CEst k l (fun i => f i (x i)) w g v) (hk : 1 ≤ k) :
    CEst k l x r (fun i y => g i (f i y)) v :=
  hg.comp hf hk

theorem translate {a : ι → E} (h : CEst k l (fun i => a i + x i) r f w) :
    CEst k l x r (fun i y => f i (a i + y)) w :=
  h.comp_mov_of_le (f := fun i y => a i + y)
    ((CMov.const h.pos a).add (CMov.id h.pos)) (le_max_left k 1) (le_max_right ..)

theorem comp_clm {A : ι → G →L[ℝ] E} {z : ι → G}
    (h : CEst k l (fun i => A i (z i)) r f w)
    (hs : ∀ᶠ i in l, 0 < s i) (hA : (fun i => ‖A i‖ * s i) =O[l] r) :
    CEst k l z s (fun i y => f i (A i y)) w := by
  refine h.comp_mov_of_le (f := fun i y => A i y) ?_ (le_max_left k 1) (le_max_right ..)
  have ha := const (x := z) (k := max k 1) hs (isBigO_refl A l).norm_right
  exact ((ha.clm_apply (sub_center hs)).mono hA).congr
    (Eventually.of_forall fun _ => (map_sub _ _ _).symm)

theorem rescale (h : CEst k l x r f w) :
    CEst k l (fun _ => 0) (fun _ => 1) (fun i y => f i (x i + r i • y)) w := by
  have hp : ∀ᶠ _ in l, (0 : ℝ) < 1 := Eventually.of_forall fun _ => one_pos
  have hx := CEst.id (k := max k 1) (x := fun _ => (0 : E)) hp (isBigO_zero ..)
  have hy := (const hp (isBigO_refl r l)).smul hx
  simp only [mul_one] at hy
  exact comp_mov_of_le (by simpa only [smul_zero, add_zero] using h)
    ((CMov.const hp x).add hy.mov) (le_max_left ..) (le_max_right ..)

private theorem inv_wt {r : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) :
    (fun i => (r i)⁻¹ * r i) =O[l] (fun _ => (1 : ℝ)) :=
  (isBigO_refl ..).trans_eventuallyEq (hr.mono fun _ => inv_mul_cancel₀)

theorem of_rescale (hr : ∀ᶠ i in l, 0 < r i)
    (h : CEst k l (fun _ => 0) (fun _ => 1) (fun i y => f i (x i + r i • y)) w) :
    CEst k l x r f w := by
  have hx := sub_center (x := x) (k := max k 1) hr
  have hy := ((const hr (isBigO_refl (fun i => (r i)⁻¹) l)).smul hx).mono
    (inv_wt (hr.mono fun _ => ne_of_gt))
  let g i y := f i (x i + r i • y)
  refine (comp_mov_of_le (g := g) (by simpa only [sub_self, smul_zero] using h)
    hy.mov (le_max_left k 1) (le_max_right ..)).congr ?_
  filter_upwards [near_pos] with z hz
  dsimp only [g]
  rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul, add_sub_cancel]

theorem inv {g : ι → E → ℝ} (hg : CEst k l x r g v) (hk : 1 ≤ k)
    (h : v =O[l] (fun i => g i (x i)))
    (hne : ∀ᶠ i in l, g i (x i) ≠ 0) :
    CEst k l x r (fun i y => (g i y)⁻¹) (fun i => (v i)⁻¹) := by
  -- Normalize denominator to value 1 at the center, and compose with a fixed smooth map.
  let a i := g i (x i)
  let p i y := (a i)⁻¹ * g i y
  have c := const (x := x) (k := k) hg.pos (isBigO_refl (fun i => (a i)⁻¹) l)
  have hp : CEst k l x r p (fun _ => 1) :=
    (c.mul (hg.mono h)).mono (inv_wt hne)
  have hx : Tendsto (fun i => p i (x i)) l (𝓝 1) :=
    tendsto_const_nhds.congr' (hne.mono fun _ hi => (inv_mul_cancel₀ hi).symm)
  have hb := c.mul (hp.post (fixed (contDiffAt_inv ℝ one_ne_zero) hx) hk)
  simp only [mul_one] at hb
  refine (hb.mono (h.inv_rev hg.isBigO.eq_zero_imp)).congr ?_
  filter_upwards [tendsto_fst_near.eventually hne] with z hz
  dsimp only [p]
  rw [mul_inv, inv_inv, inv_mul_cancel_left₀ hz]

theorem div {f g : ι → E → ℝ} (hf : CEst k l x r f w) (hg : CEst k l x r g v) (hk : 1 ≤ k)
    (h : v =O[l] (fun i => g i (x i)))
    (hne : ∀ᶠ i in l, g i (x i) ≠ 0) :
    CEst k l x r (fun i y => f i y / g i y) (fun i => w i / v i) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hk h hne)

end CEst

namespace CMov

theorem translate {a : ι → E} (h : CMov k l (fun i => a i + x i) r f w) :
    CMov k l x r (fun i y => f i (a i + y)) w :=
  h.est.translate

theorem comp {g : ι → F → G}
    (hg : CMov k l (fun i => f i (x i)) w g v) (hf : CMov k l x r f w) (hk : 1 ≤ k) :
    CMov k l x r (fun i y => g i (f i y)) v :=
  hg.est.comp_mov hf hk

end CMov
end OAI.MathematicalPhysics.NewtonianGravity
