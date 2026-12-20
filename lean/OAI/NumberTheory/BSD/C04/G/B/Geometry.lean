module

public import OAI.NumberTheory.BSD.C04.G.I.Game
public import OAI.NumberTheory.BSD.C04.G.B.Base
public import OAI.NumberTheory.BSD.C04.G.B.Split

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04

section
variable {ι : Type} [Fintype ι] {s : ι → ℝ} {h : ℝ}

lemma shapeScore_antitone (hh : 0 ≤ h) (hs : ∀ i, 0 ≤ s i) :
    Antitone (shapeScore h s) :=
  fun _ _ hxy =>
    max_le_max (sub_le_sub (sub_le_sub le_rfl (div_le_div_of_nonneg_right hxy.1 hh))
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy.2 i) (hs i))) le_rfl

lemma continuous_shapeScore : Continuous (shapeScore h s) := by
  unfold shapeScore
  fun_prop

lemma shapeScore_mem (hs : ∀ i, 0 ≤ s i) {a : ι → ℝ} {x}
    (hx : x ∈ ageBox h a) : shapeScore h s x ∈ Set.Icc 0 1 := by
  constructor
  · exact le_max_right ..
  obtain ⟨⟨hu, hu'⟩, hy⟩ := mem_ageBox.mp hx
  apply max_le _ zero_le_one
  exact (sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (hs i) (hy i).1.le)).trans
    (sub_le_self _ (div_nonneg hu.le (hu.trans hu').le))

end

namespace G

open HeckeWeil.AR ShaFiniteness RankCircuits RankCircuits.EC

variable {E : Geo} {b : GRW} {C : ℝ}

/-- One complementary pair on a y axis. It splits all compatible axis prefixes. -/
structure YSplit (g : Game E b C)
    (B : Box) (c : Selector) (P Q : Fin b.g → Pt) (i : Fin b.g) (p q : g.A.L) : Prop where
  disjoint : Disjoint p q
  sup {R} (hR : g.PointsOK R) : p ⊔ q = (g.probes.rep B c R).cut ⊤
  uPrefix {R} (hR : g.PointsOK R) (t : ℝ) :
    SplitAlong p q ((g.probes.rep B c R).cut (Age.uPrefix t))
  yPrefix {R} (hR : g.PointsOK R) (j : Fin b.g) (h : i = j → R i = P i ∨ R i = Q i)
      (t : ℝ) :
    SplitAlong p q ((g.probes.rep B c R).cut (Age.yPrefix j t))

structure Game.Geometry (g : Game E b C) : Prop where
  ySplit {B : Box} {c : Selector} (hm : B.m ≤ b.W) (hc : c.Ok g.K)
      {P Q} (hP : g.PointsOK P) (hQ : g.PointsOK Q)
      {i : Fin b.g} (hne : P i ≠ Q i)
      {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : t + u = b.R) :
    YSplit g B c P Q i
      ((g.probes.rep B c P).cut (Age.yPrefix i t))
      ((g.probes.rep B c Q).cut (Age.yPrefix i u))
  shape_cap (B c P) {s : Fin b.g → ℝ} (hs : ∀ i, 0 ≤ s i) :
    InCap 0 1 (g.probes.shape B c P s)
  cut_shape (B c P) {s : Fin b.g → ℝ} (hs : ∀ i, 0 ≤ s i) {t : ℝ} (ht : 0 < t) :
    cut (g.probes.shape B c P s) t =
      (g.probes.rep B c P).cut (Age.atLeast (shapeScore B.h s) t)
  split_shape {B : Box} {c : Selector} {P} {s : Fin b.g → ℝ}
      (hm : B.m ≤ b.W) (hc : c.Ok g.K) (hP : g.PointsOK P) (hs : ∀ i, 0 ≤ s i) :
    Split (g.probes.shape B c P s)
  small_cap (j lo P) : InCap 0 1 (g.small j lo P)
  small_len (j lo) {P} (hP : g.PointsOK P) : len (g.small j lo P) = g.r.m j
  small_size (j lo) {P} (hP : g.PointsOK P) : size (g.small j lo P) = g.r.sigma j
  small_pair (j x y) {P} (hP : g.PointsOK P) :
    pair (g.small j x P) (g.small j y P) =
      (g.r.sigma j)^2 * max (1 - |x - y| / g.r.ell j) 0
  small_flat (j x) {P} (hP : g.PointsOK P) :
    ∃ S, MaxFlat S ∧ ∀ y ∈ Set.Icc x (x + g.r.ell j), g.small j y P ∈ S

class GeometryGap : Prop where
  geom {E : Geo} {b : GRW} {C : ℝ} (g : Game E b C) : g.Geometry

namespace Game
export GeometryGap (geom)
end Game

end G
end OAI.NumberTheory.BSD.C04
