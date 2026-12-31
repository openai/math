module

public import OAI.NumberTheory.Langlands.EN.Zoom.Zoom
public import OAI.NumberTheory.Langlands.EN.UltraAPI
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Basic zoom facts

A zoom exists as soon as we can take entropy ultralimits
(`Zoom.nonempty`). Additional inequality `dist_cool_le`: distances
between cooled points are bounded by distances after **any** positive
radial contraction (both distances in the appropriate units).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Zoom

open _root_.Filter Lab
open scoped Topology

lemma t_le_one (i) : t i ≤ 1 := by
  apply inv_le_one_of_one_le₀
  simp

lemma tendsto_t : Tendsto t U.f (𝓝 0) := by
  apply Tendsto.inv_tendsto_atTop
  refine Tendsto.mono_left ?_ UFrame.omega_le_atTop
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

variable {G : Geo finiteKit} {A : Lab finiteKit}

private lemma norm_scaled (x : State G A) (i) :
    dist (interp 0 x (t i)) 0 / scale.D i = dist x 0 := by
  rw [dist_interp_left _ _ (t_pos i).le (t_le_one i), dist_comm,
    scale_D, mul_div_cancel_left₀ _ (t_pos i).ne']

private lemma dist_scaled (x y : State G A) (i) :
    dist (interp 0 x (t i)) (interp 0 y (t i)) / scale.D i ≤ dist x y := by
  rw [scale_D, div_le_iff₀ (t_pos i), mul_comm]
  simpa using dist_interp_interp_le 0 x 0 y (t_pos i).le (t_le_one i)

theorem nonempty [UltraResults] (G : Geo finiteKit) : Nonempty (Zoom G) := by
  have hb : RateBound U.fixedLens scale (fun _ => G) :=
    fun A => ⟨G.rate A, Eventually.of_forall (fun _ => (div_one _).le)⟩
  obtain ⟨H, ⟨L⟩⟩ := UltraResults.geo _ _ _ hb
  have hex (A) (x : State G A) : ∃ y : State H A, L.Rep (fun i => interp 0 x (t i)) y :=
    L.exists_lim A ⟨_, Eventually.of_forall (fun i => (norm_scaled x i).le)⟩
  choose f hf using hex
  refine ⟨⟨H, L, ⟨fun x => f _ x, ?_, ?_, ?_, ?_, ?_⟩, fun x => hf _ x⟩⟩
  · intro A x
    refine tendsto_nhds_unique ((hf A x).dist (L.zero A)) ?_
    exact tendsto_const_nhds.congr (fun i => (norm_scaled x i).symm)
  · intro A x y
    exact le_of_tendsto ((hf A x).dist (hf A y))
      (Eventually.of_forall (dist_scaled x y))
  · intro A B e x
    refine (hf B _).unique (((hf A x).push_const e).congr ?_)
    exact Eventually.of_forall fun i => by rw [push_interp, push_zero]
  · intro A B x y
    refine (hf _ _).unique (((hf A x).tens (hf B y)).congr ?_)
    exact Eventually.of_forall fun i => by rw [← interp_tens, zero_tens_zero]
  · intro A x s
    have ht : Tendsto (fun i => t i * s / scale.T i) U.f (𝓝 s) :=
      tendsto_const_nhds.congr fun i => (mul_div_cancel_left₀ s (t_pos i).ne').symm
    refine (hf A _).unique (((hf A x).warm ht).congr ?_)
    refine Eventually.of_forall fun i => ?_
    simpa using (interp_warm 0 x 0 s (t_pos i).le (t_le_one i)).symm

/-- Even relative to contraction by factor s (0 < s ≤ 1), cooling is a contraction. -/
lemma dist_cool_le (Z : Zoom G) (x y : State G A) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    s * dist (Z.cool x) (Z.cool y) ≤ dist (interp 0 x s) (interp 0 y s) := by
  rw [mul_comm, ← le_div_iff₀ hs]
  apply le_of_tendsto ((Z.cool_rep x).dist (Z.cool_rep y))
  filter_upwards [tendsto_t.eventually (gt_mem_nhds hs)] with i hi
  have hp : 0 ≤ t i / s := div_nonneg (t_pos i).le hs.le
  have hu : t i / s ≤ 1 := (div_le_one hs).mpr (le_of_lt hi)
  rw [scale_D, div_le_iff₀ (t_pos i), div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  simpa [interp_interp_left _ _ hs.le hs' hp hu, div_mul_cancel₀ _ hs.ne'] using
    dist_interp_interp_le 0 (interp 0 x s) 0 (interp 0 y s) hp hu

lemma split [UltraResults] [Split G] (Z : Zoom G) : Split Z.geo :=
  Z.ul.split

lemma control [UltraResults] [Control G] (Z : Zoom G) : Control Z.geo :=
  Z.ul.control

end OAI.NumberTheory.Langlands.EN.Zoom

namespace OAI.NumberTheory.Langlands.EN

/-- A relative contraction condition. Useful for transferring gate equations
known only after radial contraction in the source geometry. -/
def Solar.Frost {K} {G H : Geo K} (R : Solar G H) : Prop :=
  ∀ ⦃A : Lab K⦄ (x y : State G A) ⦃t : ℝ⦄, 0 < t → t ≤ 1 →
    t * dist (R x) (R y) ≤ dist (interp 0 x t) (interp 0 y t)

lemma Solar.Frost.eq_of_interp_eq {K} {G H : Geo K} {R : Solar G H} (h : R.Frost)
    {A : Lab K} {x y : State G A} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (he : interp 0 x t = interp 0 y t) : R x = R y := by
  by_contra hn
  have hp : 0 < dist (interp 0 x t) (interp 0 y t) :=
    (mul_pos ht (dist_pos.mpr hn)).trans_le (h x y ht ht')
  simp [he] at hp

lemma Zoom.frost {G : Geo finiteKit} (Z : Zoom G) : Z.cool.Frost :=
  fun _ x y _ => Z.dist_cool_le x y

lemma SolarUL.frost {I} {F : LabelFamily I} {K} {E : LabLens F K} {s : ULScale I}
    {Gs Hs : (i : I) → Geo (F.K i)} {G H : Geo K}
    {L : GeoUL E s Gs G} {M : GeoUL E s Hs H} [GeoULResults L]
    {Rs : (i : I) → Solar (Gs i) (Hs i)} {R : Solar G H}
    (h : SolarUL L M Rs R) (hf : ∀ i, (Rs i).Frost) : R.Frost := by
  intro A x y t ht ht'
  obtain ⟨xs, hx⟩ := L.exists_rep x
  obtain ⟨ys, hy⟩ := L.exists_rep y
  apply le_of_tendsto_of_tendsto' (((h hx).dist (h hy)).const_mul t)
    (((L.zero A).interp hx t).dist ((L.zero A).interp hy t))
  intro i
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hf i _ _ ht ht') (s.D_pos i).le

end OAI.NumberTheory.Langlands.EN
