import OAI.Geometry.ExoticSphere.Diagram.CrossingStencil
import OAI.Geometry.Manifold.PlanarMulticurve.Components

/-!
An inessential component of a smoothed page diagram must meet a crossing corner under the
disjointness hypothesis. This gives a criterion for reducing the crossing count.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Pages.StackResolution
open Set Function
open Skein.FramedFamily Manifold.PlanarIsotopy PlanarCurves Skein.FramedCurve Diagram
  Manifold.PlanarMulticurve

variable {ι : Type}

structure Smoothing (n : ℕ) (ov un : Set ℂ)
    (pos : ι → Bool) (chart : ι → Base → ℂ) (r : ℝ)
    (d : ℝ → ℝ) (j : ι → Fin 3) (θ : Set ℂ) : Prop where
  planar : Multicurve n θ
  resolved (i) : j i ≠ 1
  pos_radius : 0 < r
  round : SmoothedAbs r d
  positive (i) : ∀ x ∈ square (2*r), Manifold.Orientation.PreservesOrientationAt planeOrientation Manifold.Orientation.complexOrientation (chart i) x
  outside : ∀ x ∉ ⋃ i, chart i '' window r,
    x ∈ θ ↔ x ∈ ov ∪ un
  inside (i) : ∀ x ∈ square (2*r),
    chart i x ∈ θ ↔ planarStencil d (pos i) (j i) x

variable {n : ℕ} {ov un : Set ℂ}
    {pos : ι → Bool} {chart : ι → Base → ℂ} {r : ℝ}
    {d : ℝ → ℝ} {j : ι → Fin 3} {θ c : Set ℂ}

namespace Smoothing

lemma component_of_disjoint (f : Smoothing n ov un pos chart r d j θ)
    (top : Multicurve n ov) (bot : Multicurve n un)
    (e : CrossingCharts Manifold.Orientation.complexOrientation ov un pos chart)
      (hc : c ∈ components θ)
    (avoid : Disjoint c (⋃ i, chart i '' window r)) :
    c ∈ components ov ∨ c ∈ components un := by
  have sub : c ⊆ ov ∪ un :=
    fun _ m => (f.outside _ (disjoint_left.mp avoid m)).mp (component_sub hc m)
  have sep : Disjoint (c ∩ ov) (c ∩ un) := by
    rw [disjoint_left]
    rintro x ⟨m, p⟩ ⟨-, q⟩
    obtain ⟨i, rfl⟩ := e.cover ⟨p, q⟩
    have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr f.pos_radius, f.pos_radius⟩
    exact disjoint_left.mp avoid m (mem_iUnion.mpr ⟨i, 0, ⟨h0, h0⟩, rfl⟩)
  have hoop := f.planar.smoothJordanCurve hc
  by_cases m : (c ∩ ov).Nonempty
  · left; apply top.component_of hoop
    intro x hx
    refine (sub hx).resolve_right ?_
    intro q
    obtain ⟨_, a, b, c⟩ := isPreconnected_closed_iff.mp (component_connected hc).isPreconnected
      _ _ top.closed bot.closed sub m ⟨_, hx, q⟩
    exact disjoint_left.mp sep ⟨a, b⟩ ⟨a, c⟩
  right; exact bot.component_of hoop fun _ a => (sub a).resolve_left fun b => m ⟨_, a, b⟩

-- Connecting paths within one square.
private lemma meets_corner {p q : ℝ} (hr : 0 < r) (rnd : SmoothedAbs r d)
    (hp : |p| ≤ 2*r) (hq : |q| = d p) (plus : Bool) :
    ∃ s : Set Base, IsPreconnected s ∧ (p, q) ∈ s ∧
      (∀ x ∈ s, x ∈ square (2*r) ∧ |x.2| = d x.1) ∧
      ∃ t, |t| = 2*r ∧ (t,if plus then t else -t) ∈ s := by
  obtain ⟨u,hu,uq⟩ : ∃ u : ℝ, |u| = 1 ∧ u * d p = q := by
    rcases (abs_choice q) with e|e
    · exact ⟨1, abs_one, by rw [one_mul, ←hq, e]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, ←hq, e, neg_neg]⟩
  let g : ℝ → Base := fun x => (x, u*d x)
  have ct : Continuous d :=
    continuous_iff_continuousAt.mpr fun x => (rnd.smooth x).continuous
  refine ⟨g '' Icc (-(2*r)) (2*r), isPreconnected_Icc.image _
    (continuous_id.prodMk (continuous_const.mul ct)).continuousOn,
    ⟨p, abs_le.mp hp, Prod.ext rfl uq⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have a : |u*d x| = d x := by rw [abs_mul,hu,abs_of_pos (rnd.pos x),one_mul]
    refine ⟨⟨hx, abs_le.mp ?_⟩, a⟩
    rw [a]
    rcases lt_or_ge |x| r with h|h
    · linarith [rnd.small x h]
    · rw [rnd.collar x (by linarith)]; exact abs_le.mpr hx
  · let t := if plus then u*(2*r) else -(u*(2*r))
    have a : |u*(2*r)| = 2*r := by rw [abs_mul,hu,abs_of_pos (by linarith : 0 < 2*r),one_mul]
    have ht : |t| = 2*r := by unfold t; split; exact a; rwa [abs_neg]
    refine ⟨t, ht, t, abs_le.mp ht.le, Prod.ext rfl (show u*d t = _ from ?_)⟩
    rw [rnd.collar _ (by linarith), ht]
    simp only [t]; split; rfl; rw [neg_neg]

/-- Both diagonals have a corner in the ring. -/
lemma component_meets_corner (f : Smoothing n ov un pos chart r d j θ)
    (hc : c ∈ components θ) (i : ι) (x : Base) (hx : x ∈ square (2*r))
    (m : chart i x ∈ c) (plus : Bool) :
    ∃ t : ℝ, |t| = 2*r ∧ chart i (t, if plus then t else -t) ∈ c := by
  have inside (s : Set Base) (p : IsPreconnected s) (a : x ∈ s)
      (k : ∀ y ∈ s, y ∈ square (2*r) ∧ planarStencil d (pos i) (j i) y) :
      MapsTo (chart i) s c := by
    refine image_subset_iff.mp (component_fill hc (p.image _ ?_) ?_ m (mem_image_of_mem _ a))
    · intro z mz
      exact (f.positive i z (k z mz).1).regular.contMDiffAt.continuousAt.continuousWithinAt
    · exact image_subset_iff.mpr fun _ mz =>
        (f.inside i _ (k _ mz).1).mpr (k _ mz).2
  have u := (f.inside i _ hx).mp (component_sub hc m)
  by_cases b : j i = smoothingIndex (pos i)
  · simp only [planarStencil, ite_eq_right (f.resolved i), ite_eq_left b] at u inside
    obtain ⟨_, p, a, k, t, ht, w⟩ :=
      meets_corner f.pos_radius f.round (abs_le.mpr hx.1) u plus
    exact ⟨_, ht, inside _ p a k w⟩
  simp only [planarStencil, ite_eq_right (f.resolved i), ite_eq_right b] at u inside
  obtain ⟨_, p, a, k, t, ht, w⟩ := meets_corner f.pos_radius f.round (abs_le.mpr hx.2) u plus
  have v := inside _ (p.image Prod.swap continuous_swap.continuousOn) ⟨_, a, rfl⟩
    (by
      rintro _ ⟨y, my, rfl⟩
      exact ⟨⟨(k _ my).1.2, (k _ my).1.1⟩, (k _ my).2⟩)
    (mem_image_of_mem Prod.swap w)
  cases plus
  · exact ⟨-t, by rwa [abs_neg], by simpa using v⟩
  · exact ⟨t, ht, v⟩

/-- A disk component hits a corner of some square, on the prescribed diagonal. -/
lemma inessential_component_meets_corner (f : Smoothing n ov un pos chart r d j θ)
    (top : EssentialMulticurve n ov) (bot : EssentialMulticurve n un)
    (e : CrossingCharts Manifold.Orientation.complexOrientation ov un pos chart)
      (hc : c ∈ components θ)
    (bad : ¬ EssentialCurve n c) (plus : ι → Bool) :
    ∃ i, ∃ t : ℝ, |t| = 2*r ∧ chart i (t, if plus i then t else -t) ∈ c := by
  have k : ¬ Disjoint c (⋃ i, chart i '' window r) := by
    intro w
    exact bad ((f.component_of_disjoint top.toMulticurve bot.toMulticurve e hc w).elim
        (top.essentialCurve ·) (bot.essentialCurve ·))
  obtain ⟨p, a, b⟩ := not_disjoint_iff.mp k
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp b
  have z : Ioo (-r) r ⊆ Icc (-(2*r)) (2*r) :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc
      (by linarith [f.pos_radius]) (by linarith [f.pos_radius]))
  exact ⟨i, f.component_meets_corner hc i x ⟨z hx.1, z hx.2⟩ a (plus i)⟩

end Smoothing

open Filter _root_.Topology

def LowersCrossings (n : ℕ) (ov un : Set ℂ) (pos : ι → Bool) (chart : ι → Base → ℂ) :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {d j θ}, Smoothing n ov un pos chart r d j θ →
    ¬ EssentialMulticurve n θ → intersectionNumber n (label n un) (label n θ) <
      intersectionNumber n (label n un) (label n ov)

def HasReducingResolution (n : ℕ) (i j : ClassMultiplicity) :=
  ∃ un ov : Set ℂ, EssentialMulticurve n un ∧ EssentialMulticurve n ov ∧ label n un = i ∧
    label n ov = j ∧
  ∃ (ι : Type) (_ : Finite ι) (pos : ι → Bool) (chart : ι → Base → ℂ),
    CrossingCharts Manifold.Orientation.complexOrientation ov un pos chart ∧
      LowersCrossings n ov un pos chart

theorem hasReducingResolution_of_disjoint (bot : EssentialMulticurve n un)
    (top : EssentialMulticurve n ov) (sep : Disjoint un ov) :
    HasReducingResolution n (label n un) (label n ov) := by
  refine ⟨_, _, bot, top, rfl, rfl, Empty, inferInstance, Empty.elim, Empty.elim, ?_, ?_⟩
  · exact ⟨fun i => i.elim, fun _ hx => (disjoint_left.mp sep hx.2 hx.1).elim,
      fun i => i.elim, fun i => i.elim, fun i => i.elim⟩
  filter_upwards [] with r
  intro d j θ f bad
  have e : θ = ov ∪ un := Set.ext fun _ => f.outside _ (by simp)
  exact (bad (e.symm ▸ top.union bot sep.symm)).elim

end Pages.StackResolution

end

end OAI.Geometry.ExoticSphere
