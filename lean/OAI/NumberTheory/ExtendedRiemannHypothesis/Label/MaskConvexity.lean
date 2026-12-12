module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.MaskCost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Convexity
import Mathlib.Analysis.Convex.Continuous

/-!
# The cost of finite reads: convexity, zeros, nonnegativity

Foundational parts of `t:read`. The rest (closed-form baseline,
profile dependence, etc.) is in the finite read lemmas.

The convexity is stated for the single scale of a read in a fixed
context, as needed; underlying it is joint convexity of raw cost
for placement (`Price.convexOn_center`) together with linearity
of each baseline cost individually.

We also prove the nonnegativity result for reads without assuming
a full label at the origin, with arbitrary coefficients.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {ι E G K : Type} [Finite ι] [AddCommGroup G] [Field K]
  {v : AbsoluteValue K ℝ}

/-! ## Adding copies to the base before reading -/

lemma View.sup_read (V W : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    (V ⊔ W).read x s = V.read x s ⊔ W.comap Shares.base :=
  sup_right_comm (V.comap _) (W.comap _) _

namespace Price

variable [Finite E] [Finite G] (p : PlanePrice v)

lemma maskCost_eq_zero [Nonempty E] [Nonempty ι]
    {V : View Plane E} {x : E → G} {s : ι → Finset Plane} (h : V.Shared x s) :
    p.maskCost V x s = 0 := by
  obtain ⟨u, hu, h⟩ := h
  let U := View.join fun i => View.copies (s i) (u i)
  have h₁ : p.center (V ⊔ U) = p.center V := p.center_sup_join_copies _ _ h
  have h₂ : p.center ((V ⊔ U).read x s) = p.center (V.read x s) := by
    rw [View.sup_read]
    exact p.center_sup_join_copies s (fun i => u i ∘ Shares.base) fun i =>
      (h i).pull_center ((V.comap_le_read x s).trans (V.read x s).le_center)
  have hh : p.maskCost (V ⊔ U) x s = 0 := by
    apply p.maskCost_eq_zero_of_has _ _ _ u hu
    exact fun i t ht _ _ e => e.1.2 i ht
  simpa only [maskCost, h₁, h₂] using hh

end Price

open scoped Classical

/-! ## Scaling -/

/-- Scale each set of holding sites. -/
def scaleSites (s : ι → Finset Plane) (r : ℝ) : ι → Finset Plane :=
  fun i => (s i).image (r • ·)

omit [Finite ι] in
@[simp] lemma scaleSites_one (s : ι → Finset Plane) : scaleSites s 1 = s := by
  funext i
  simp [scaleSites]

omit [Finite ι] in
lemma eq_zero_of_mem_scale {s : ι → Finset Plane} {i : ι} {t : Plane}
    (h : t ∈ scaleSites s 0 i) : t = 0 := by
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
  exact zero_smul _ _

lemma View.read_scaleSites_bot (x : E → G) (s : ι → Finset Plane) (r : ℝ) :
    (⊥ : View Plane E).read x (scaleSites s r) =
      ((⊥ : View Plane E).read x s).map (r • ·) := by
  simp [View.read, View.map_sup, View.map_copy, View.map_join, View.map_copies, scaleSites]

lemma View.read_scaleSites (V : View Plane E) (x : E → G) (s : ι → Finset Plane) (r : ℝ) :
    V.read x (scaleSites s r) =
      V.comap Shares.base ⊔ ((⊥ : View Plane E).read x s).map (r • ·) := by
  rw [← View.read_scaleSites_bot]
  simp [View.read]

variable [Finite E] [Finite G]

lemma Price.convexOn_cost_read (p : PlanePrice v)
    (V : View Plane E) (T : E → K) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ Set.univ (fun r =>
      (p.cost (V.read x (scaleSites s r)) (T ∘ Shares.base)).unbotD 0) := by
  simp only [V.read_scaleSites]
  exact p.convexOn_cost_sup_scale ..

lemma Price.convexOn_center_read (p : PlanePrice v)
    (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ Set.univ (fun r => p.center (V.read x (scaleSites s r))) := by
  simp only [Price.center, V.center_read]
  exact p.convexOn_cost_read V.center 1 x s

namespace ColdPrice

variable (p : ColdPrice K)

lemma baseline_image_smul (G : Type) [AddCommGroup G] [Finite G]
    (s : ι → Finset Plane) {r : ℝ} (hr : 0 ≤ r) :
    p.baseline G (scaleSites s r) = r * p.baseline G s := by
  rw [Price.baseline, Price.baseline, View.read_scaleSites_bot, p.center_hom _ hr]

lemma convexOn_maskCost (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r => p.maskCost V x (scaleSites s r)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro r hr t ht a b ha hb hab
  have h := (p.convexOn_center_read V x s).2 (Set.mem_univ r) (Set.mem_univ t) ha hb hab
  have hmix : 0 ≤ a • r + b • t := (convex_Ici 0) hr ht ha hb hab
  simp only [Price.maskCost, p.baseline_image_smul G s hr, p.baseline_image_smul G s ht,
    p.baseline_image_smul G s hmix]
  simp only [smul_eq_mul] at h ⊢
  linarith only [h, congrArg (· * p.center V) hab]

variable [Nonempty ι]

/-! ## Secant bound -/

/-- Reading at scale 0 incurs no cost at all, if `x` known at the center. -/
private lemma at_zero (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) :
    p.cost (V.read x (scaleSites s 0)) (T ∘ Shares.base) = p.cost V T := by
  rw [p.cost_read_of_has_single V T x _ Classical.ofNonempty hx
      (fun t ht => (eq_zero_of_mem_scale ht).symm ▸ hx),
    baseline_image_smul _ _ _ le_rfl, zero_mul, WithBot.coe_zero, add_zero]

private lemma read_ne_bot (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥) :
    p.cost (V.read x s) (T ∘ Shares.base) ≠ ⊥ := by
  rw [← p.at_zero V T x s hx, V.read_scaleSites] at h
  rw [← scaleSites_one s, V.read_scaleSites]
  exact (p.cost_sup_map_eq_bot ..).not.mpr h

/-- Nonnegativity by interpolation if copies available at a small scale. -/
private lemma secant (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥)
    (i : ι) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hsmall : ∀ z ∈ scaleSites s t i, V.Has z x) :
    (p.cost V T).unbotD 0 + p.baseline G s ≤
      (p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0 := by
  have hc := (p.convexOn_cost_read V T x s).2 (Set.mem_univ 0) (Set.mem_univ 1)
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, scaleSites_one] at hc
  rw [p.at_zero V T x s hx, p.cost_read_of_has_single V T x _ i hx hsmall,
      p.baseline_image_smul G s ht.1.le, ← lift_unbotD h,
      ← WithBot.coe_add, WithBot.unbotD_coe, WithBot.unbotD_coe] at hc
  exact le_of_mul_le_mul_left (by linarith only [hc]) ht.1

/-! ## Shrink the extra copies -/

open Filter Topology

private lemma shrink (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥) :
    (p.cost V T).unbotD 0 + p.baseline G s ≤
      (p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0 := by
  let i : ι := Classical.ofNonempty
  let Vt (t : ℝ) := V ⊔ View.copies (scaleSites s t i) x
  have h₀ : Vt 0 = V := sup_eq_left.mpr <| View.copies_le_iff.mpr fun _ hz =>
    (eq_zero_of_mem_scale hz).symm ▸ hx
  let F (t : ℝ) := (p.cost ((Vt t).read x s) (T ∘ Shares.base)).unbotD 0
  have hF : Continuous F := by
    have hC : ConvexOn ℝ Set.univ F := by
      simp only [F, Vt, View.sup_read, View.comap_map, scaleSites, ← View.map_copies]
      exact p.convexOn_cost_sup_scale ..
    exact continuousOn_univ.mp (hC.continuousOn isOpen_univ)
  have hl : Tendsto F (𝓝[>] 0) (𝓝 ((p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0)) := by
    simpa only [F, h₀] using (hF.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hm : p.cost V T ≤ p.cost (Vt t) T := p.cost_mono le_sup_left T
  refine le_trans ?_ (p.secant (Vt t) T x s (hx.mono le_sup_left)
    (ne_bot_of_le_ne_bot h hm) i t ht
    (fun z hz => (View.has_copies hz x).mono le_sup_right))
  exact add_le_add_left (WithBot.unbotD_mono h hm) _

/-- Nonnegativity, for arbitrary contexts. -/
lemma le_cost_read_aux (V : View Plane E) (T : E → K) (x : E → G) (s : ι → Finset Plane) :
    p.cost V T + ↑(p.baseline G s) ≤ p.cost (V.read x s) (T ∘ Shares.base) := by
  -- Reduce to the case the signal is already available at the center.
  let W := V ⊔ View.copy 0 x
  have hw : W.Has 0 x := (View.has_copy _ _).mono le_sup_right
  have e : W.read x s = V.read x s := by
    rw [View.sup_read, View.comap_copy]
    apply sup_eq_left.mpr
    apply View.copy_le_iff.mpr
    intro a b h
    exact a.sum_part.symm.trans ((congrArg (fun p => ∑ᶠ i, p i) (h.2.1 rfl)).trans b.sum_part)
  rw [← e]
  refine le_trans (add_le_add_left (p.cost_mono (show V ≤ W from le_sup_left) T) _) ?_
  rcases eq_or_ne (p.cost W T) ⊥ with hc | hc
  · simp [hc]
  rw [← lift_unbotD hc, ← WithBot.coe_add, ← lift_unbotD (p.read_ne_bot W T x s hw hc),
    WithBot.coe_le_coe]
  exact p.shrink W T x s hw hc

lemma maskCost_nonneg [Nonempty E] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) :
    0 ≤ p.maskCost V x s := by
  rw [Price.maskCost, sub_nonneg, le_sub_iff_add_le', ← WithBot.coe_le_coe,
    WithBot.coe_add, Price.coe_center, Price.coe_center, View.center_read]
  exact p.le_cost_read_aux V.center 1 x s

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
