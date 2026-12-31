module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Book
public import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore
import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Cost
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Echo estimates

An echo sample takes two observations at once: an index in an
ultrafilter, duplicated with both signs. We can make estimates on
values (size) and also differences across the fine duplication
(fee). This is convenient for uniform Lipschitz proofs with
compactness arguments: variables agreeing across the duplication,
and bounded in proper metric spaces, converge. Often the two values are known to have the same
limit even though not equal. Then we can work with germs at that limit.

This file gives a small calculus and a transfer lemma for extracting
uniform conclusions. In particular, see `Study.two` for the
two-observation transfer used in uniform Lipschitz proofs.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Filter Set Asymptotics
open scoped Topology

structure Echo where
  Base : Type
  point : Ultrafilter Base

namespace Echo

/-- Index: point index plus sign. -/
structure Index (E : Echo) where
  base : E.Base
  side : Bool

instance : CoeSort Echo Type := ⟨Index⟩

variable (E : Echo)

instance : CoeOut E E.Base := ⟨Index.base⟩

def Index.alt {E : Echo} (a : E) : E := ⟨a, !a.side⟩

@[simp] theorem Index.alt_alt {E : Echo} (a : E) : a.alt.alt = a := by
  cases a with | mk i s => cases s <;> rfl

/-- We always use both signs. -/
def l : Filter E := comap Index.base E.point

theorem proj : Tendsto Index.base E.l E.point := tendsto_comap

theorem alt : Tendsto Index.alt E.l E.l := tendsto_comap_iff.mpr E.proj

theorem half (s : Bool) : Tendsto (fun i => (⟨i, s⟩ : E)) (E.point : Filter E.Base) E.l :=
  tendsto_comap_iff.mpr tendsto_id

instance : E.l.NeBot := (E.half false).neBot

/-- Convergence on an echo. -/
abbrev Lim {X : Type} [TopologicalSpace X] (f : E → X) (x : X) :=
  Tendsto f E.l (𝓝 x)

theorem compact {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    (f : E.Base → X) (h : ∀ᶠ (a : E) in E.l, f a ∈ s) : ∃ x ∈ s, E.Lim (fun a => f a) x := by
  obtain ⟨x, hx, hx'⟩ := hs.ultrafilter_le_nhds (E.point.map f)
    (le_principal_iff.mpr ((E.half false).eventually h))
  exact ⟨x, hx, Tendsto.comp (show Tendsto f E.point _ from hx') E.proj⟩

theorem finite {X : Type} [Finite X] (f : E.Base → X) :
    ∃ x, ∀ᶠ (a : E) in E.l, f a = x := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  obtain ⟨x, -, hx⟩ := E.compact (finite_univ.isCompact) f (.of_forall fun _ => trivial)
  exact ⟨x, hx.eventually (show {x} ∈ 𝓝 x from (isOpen_discrete _).mem_nhds rfl)⟩

/-- Sample counterexamples to the target result, to choose
parameters depending just on the base index. -/
theorem counterexample {ι : Type} {l : Filter ι} {p : ι → Prop}
    (h : ¬ ∀ᶠ i in l, p i) :
    ∃ (E : Echo) (i : E.Base → ι), Tendsto (fun a : E => i a) E.l l ∧ ∀ a, ¬ p (i a) := by
  let m := fun x : {i // ¬ p i} => x.val
  have : (comap m l).NeBot := comap_neBot fun t ht => by
    by_contra! hn
    exact h (mem_of_superset ht fun i hi => by
      by_contra np
      exact hn ⟨i, np⟩ hi)
  let E : Echo := ⟨_, Ultrafilter.of (comap m l)⟩
  exact ⟨E, m, (tendsto_comap.mono_left (Ultrafilter.of_le _)).comp E.proj,
    fun a => a.property⟩

theorem exists_half (s : Bool) {p : E → Prop} (h : ∀ᶠ a in E.l, p a) :
    ∃ i, p ⟨i, s⟩ :=
  ((E.half s).eventually h).exists

/-! ## Size, convergence and fee calculus -/

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- Size with respect to a real scale. -/
abbrev Small (f : E → X) (w : E → ℝ) :=
  f =O[E.l] w

abbrev Bdd (f : E → X) := E.Small f (fun _ => 1)

/-- Fee: cost of a change across the echo. -/
def Fee (f : E → X) (w : E → ℝ) :=
  E.Small (fun a => dist (f a) (f a.alt)) w

/-- Converges, with fee. -/
structure Track (f : E → X) (x : X) (w : E → ℝ) : Prop where
  lim : E.Lim f x
  fee : E.Fee f w

/-- Small size and correspondingly small fee. -/
def Carry (f : E → X) (v d : E → ℝ) :=
  E.Small f v ∧ E.Fee f (fun a => v a * d a)

/-- Difference estimate. -/
def Near (f g : E → X) (w : E → ℝ) :=
  E.Small (fun a => f a - g a) w

variable {E}
variable {f g : E → X} {h : E → Y} {k : E → X × Y} {x x' : X} {y : Y} {w v : E → ℝ}
variable {d : E → ℝ} {p q : E → Both X} {z : Both X}

section
open Growth
open scoped OAI.MathematicalPhysics.NewtonianGravity.Gauge

@[growth_iff] theorem Small.ultra :
    E.Small f w ↔ ∀ u : Ultrafilter E, (u : Filter E) ≤ E.l →
      mag u f ≼⟦⊥⟧ mag u w := bigO_ultra

@[growth_iff] theorem Bdd.ultra :
    E.Bdd f ↔ ∀ u : Ultrafilter E, (u : Filter E) ≤ E.l →
      mag u f ≼⟦⊥⟧ mag u (fun _ => (1 : ℝ)) := bigO_ultra

@[growth_iff] theorem Lim.ultra :
    E.Lim f x ↔ ∀ u : Ultrafilter E, (u : Filter E) ≤ E.l →
      mag u (fun a => f a - x) ≺⟦⊥⟧ 1 := tendsto_ultra

@[growth_iff] theorem Fee.ultra :
    E.Fee f w ↔ ∀ u : Ultrafilter E, (u : Filter E) ≤ E.l →
      mag u (fun a => dist (f a) (f a.alt)) ≼⟦⊥⟧ mag u w := bigO_ultra

end

theorem Lim.base (hf : E.Lim f x) : E.Bdd f := by
  growth [hf]

theorem Lim.alt (hf : E.Lim f x) : E.Lim (fun a => f a.alt) x :=
  Tendsto.comp hf E.alt

theorem Lim.other (hf : E.Lim f x) (h : E.Lim (fun a => g a - f a) 0) :
    E.Lim g x := by
  simpa only [zero_add, sub_add_cancel] using h.add hf

theorem Small.pair (hf : E.Small f w) (hh : E.Small h w) :
    E.Small (fun a => (f a, h a)) w := by
  growth [hf, hh]

theorem Small.alt (hf : E.Small f w) :
    E.Small (fun a => f a.alt) (fun a => w a.alt) :=
  hf.comp_tendsto E.alt

namespace Near

variable {k' : E → X} {u z' : E → Y}

section
open Growth
open scoped OAI.MathematicalPhysics.NewtonianGravity.Gauge

@[growth_iff] theorem ultra :
    E.Near f g w ↔ ∀ u : Ultrafilter E, (u : Filter E) ≤ E.l →
      mag u (fun a => f a - g a) ≼⟦⊥⟧ mag u w := bigO_ultra
end

theorem weaken (h : E.Near f g w) (hw : E.Small w v) : E.Near f g v :=
  Asymptotics.IsBigO.trans h hw

theorem trans (h : E.Near f g w) (h' : E.Near g k' w) : E.Near f k' w := by
  growth [h, h', fun a => sub_add_sub_cancel (f a) (g a) (k' a)]

theorem pair (hf : E.Near f g w) (hu : E.Near u z' w) :
    E.Near (fun a => (f a, u a)) (fun a => (g a, z' a)) w :=
  Small.pair hf hu

variable {x₁ y₁ : E → X × Y}

theorem fst (h : E.Near x₁ y₁ w) : E.Near (fun a => (x₁ a).1) (fun a => (y₁ a).1) w := by
  change E.Small (fun a => (x₁ a - y₁ a).1) w
  growth [h]

theorem snd (h : E.Near x₁ y₁ w) : E.Near (fun a => (x₁ a).2) (fun a => (y₁ a).2) w := by
  change E.Small (fun a => (x₁ a - y₁ a).2) w
  growth [h]

end Near

theorem Near.slot (h : E.Near p q v) (s : Slot) :
    E.Near (fun a => s.get (p a)) (fun a => s.get (q a)) v := by
  cases s
  · exact h.fst
  · exact h.snd

namespace Fee

theorem weaken (hf : E.Fee f w) (hw : E.Small w v) : E.Fee f v :=
  hf.trans hw

theorem pair (hf : E.Fee f w) (hh : E.Fee h w) :
    E.Fee (fun a => (f a, h a)) w := by
  growth [hf, hh]

theorem fst (hk : E.Fee k w) : E.Fee (fun a => (k a).1) w := by
  change E.Fee (fun a => ((k a).1, (k a).2)) w at hk
  growth [hk]

theorem snd (hk : E.Fee k w) : E.Fee (fun a => (k a).2) w := by
  change E.Fee (fun a => ((k a).1, (k a).2)) w at hk
  growth [hk]

theorem fixed (f : E.Base → X) : E.Fee (fun a => f a) w := by
  unfold Fee
  change E.Small (fun a => dist (f a) (f a)) w
  simp only [dist_self]
  growth

theorem const (x : X) : E.Fee (fun _ => x) w := fixed (fun _ => x)

theorem sep (hf : E.Fee f w) : E.Small (fun a => dist (f a) (f a.alt)) w := hf

theorem cong (hf : E.Fee f w) (e : ∀ᶠ a in E.l, f a = g a) : E.Fee g w := by
  apply hf.sep.congr' _ EventuallyEq.rfl
  exact (e.and (E.alt.eventually e)).mono fun _ he => congrArg₂ _ he.1 he.2

theorem of_dist (hf : E.Fee f w) {C : ℝ}
    (hh : ∀ᶠ a in E.l, dist (h a) (h a.alt) ≤ C * dist (f a) (f a.alt)) :
    E.Fee h w := by
  growth [hf, hh]

theorem add (hf : E.Fee f w) (hg : E.Fee g w) :
    E.Fee (fun a => f a + g a) w := by
  growth [hf, hg, fun a : E => add_sub_add_comm (f a) (g a) (f a.alt) (g a.alt)]

theorem neg (hf : E.Fee f w) : E.Fee (fun a => -f a) w :=
  hf.of_dist (C := 1) (.of_forall fun _ => by simp)

theorem sub (hf : E.Fee f w) (hg : E.Fee g w) :
    E.Fee (fun a => f a - g a) w := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem lip {s : Set X} {p : X → Y} {K}
    (hf : E.Fee f w) (hs : ∀ᶠ a in E.l, f a ∈ s) (hp : LipschitzOnWith K p s) :
    E.Fee (fun a => p (f a)) w :=
  hf.of_dist ((hs.and (E.alt.eventually hs)).mono fun _ he => hp.dist_le_mul _ he.1 _ he.2)

/-- Scale by a coefficient invariant across observations. -/
theorem scale [NormedSpace ℝ X] (hf : E.Fee f w) (r : E.Base → ℝ) :
    E.Fee (fun a => r a • f a) (fun a => r a * w a) := by
  unfold Fee
  change E.Small (fun a => dist (r a • f a) (r a • f a.alt)) _
  simp only [dist_eq_norm, ← smul_sub]
  growth [hf]

/-- Keep a small size and proportionally small fee in a product. -/
theorem bilin [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    (B : Y →L[ℝ] X →L[ℝ] Z)
    (hf : E.Fee f (fun a => v a * w a)) (hfs : E.Small f v)
    (hh : E.Fee h w) (hhs : E.Bdd h) :
    E.Fee (fun a => B (h a) (f a)) (fun a => v a * w a) := by
  have he (a : E) :
      B (h a) (f a) - B (h a.alt) (f a.alt) =
        B (h a - h a.alt) (f a) + B (h a.alt) (f a - f a.alt) := by
    simp only [map_sub, sub_apply]
    exact (sub_add_sub_cancel ..).symm
  growth [hf, hfs, hh, hhs.alt, he]

theorem same (he : ∀ᶠ a in E.l, f a = f a.alt) : E.Fee f w := by
  growth [he]

theorem refl (f : E → X) : E.Fee f (fun a => dist (f a) (f a.alt)) := by growth

/-- If fee is controlled after subtracting an invariant value, no
need for size bound on the latter. -/
theorem offset {g : E → X} (hg : E.Fee g w) (k : E.Base → X)
    (he : ∀ᶠ a in E.l, f a - k a = g a) :
    E.Fee f w :=
  (hg.add (.fixed k)).cong (he.mono fun _ h => by rw [← h, sub_add_cancel])

end Fee

namespace Track

theorem bdd (h : E.Track f x w) : E.Bdd f := h.lim.base

theorem weaken (h : E.Track f x w) (hw : E.Small w v) : E.Track f x v :=
  ⟨h.lim, h.fee.weaken hw⟩

theorem pair (hf : E.Track f x w) (hh : E.Track h y w) :
    E.Track (fun a => (f a, h a)) (x, y) w :=
  ⟨hf.lim.prodMk_nhds hh.lim, hf.fee.pair hh.fee⟩

theorem fst {z : X × Y} (hk : E.Track k z w) :
    E.Track (fun a => (k a).1) z.1 w :=
  ⟨hk.lim.fst_nhds, hk.fee.fst⟩

theorem snd {z : X × Y} (hk : E.Track k z w) :
    E.Track (fun a => (k a).2) z.2 w :=
  ⟨hk.lim.snd_nhds, hk.fee.snd⟩

theorem add (hf : E.Track f x w) (hg : E.Track g x' w) :
    E.Track (fun a => f a + g a) (x + x') w :=
  ⟨hf.lim.add hg.lim, hf.fee.add hg.fee⟩

theorem sub (hf : E.Track f x w) (hg : E.Track g x' w) :
    E.Track (fun a => f a - g a) (x - x') w :=
  ⟨hf.lim.sub hg.lim, hf.fee.sub hg.fee⟩

theorem const (x : X) : E.Track (fun _ => x) x w :=
  ⟨tendsto_const_nhds, .const x⟩

theorem post [NormedSpace ℝ X] [NormedSpace ℝ Y] [CompleteSpace Y] {p : X → Y}
    (hf : E.Track f x w) (hp : AnalyticAt ℝ p x) : E.Track (fun a => p (f a)) (p x) w := by
  obtain ⟨C, s, hs, hl⟩ := hp.contDiffAt.exists_lipschitzOnWith
  exact ⟨hp.continuousAt.tendsto.comp hf.lim, hf.fee.lip (hf.lim.eventually hs) hl⟩

theorem cong (hf : E.Track f x w) (he : f =ᶠ[E.l] g) : E.Track g x w :=
  ⟨hf.lim.congr' he, hf.fee.cong he⟩

theorem div {s t : E → ℝ} {a b : ℝ}
    (hs : E.Track s a d) (ht : E.Track t b d) (hb : b ≠ 0) :
    E.Track (fun i => s i / t i) (a / b) d :=
  (hs.pair ht).post (analyticAt_fst.div analyticAt_snd hb)

theorem mul {s t : E → ℝ} {a b : ℝ}
    (hs : E.Track s a d) (ht : E.Track t b d) :
    E.Track (fun i => s i * t i) (a * b) d :=
  (hs.pair ht).post (analyticAt_fst.mul analyticAt_snd)

theorem slot (h : E.Track p z d) (s : Slot) :
    E.Track (fun a => s.get (p a)) (s.get z) d := by
  cases s
  · exact h.fst
  · exact h.snd

theorem smul [NormedSpace ℝ X] [CompleteSpace X]
    {r : E → ℝ} {s : ℝ} (hr : E.Track r s d) (hf : E.Track f x d) :
    E.Track (fun a => r a • f a) (s • x) d :=
  (hr.pair hf).post (analyticAt_fst.smul analyticAt_snd)

end Track

namespace Carry
theorem weaken (hf : E.Carry f v d) (hv : E.Small v w) : E.Carry f w d :=
  ⟨hf.1.trans hv, hf.2.weaken (by growth [hv])⟩

theorem pair (hf : E.Carry f v d) (hh : E.Carry h v d) :
    E.Carry (fun a => (f a, h a)) v d :=
  ⟨hf.1.pair hh.1, hf.2.pair hh.2⟩

theorem sub (hf : E.Carry f v d) (hg : E.Carry g v d) :
    E.Carry (fun a => f a - g a) v d :=
  ⟨by growth [hf.1, hg.1], hf.2.sub hg.2⟩

theorem scale [NormedSpace ℝ X] (hf : E.Carry f v d) (s : E.Base → ℝ) :
    E.Carry (fun a => s a • f a) (fun a => s a * v a) d :=
  ⟨by growth [hf.1], by simpa only [mul_assoc] using hf.2.scale s⟩

theorem bilin [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    (B : Y →L[ℝ] X →L[ℝ] Z)
    (hf : E.Carry f v d) (hh : E.Track h y d) :
    E.Carry (fun a => B (h a) (f a)) v d :=
  ⟨by growth [hf.1, hh.bdd], hf.2.bilin B hf.1 hh.fee hh.bdd⟩

theorem lim (hf : E.Carry f v d) (hv : E.Lim v 0) : E.Lim f 0 := by
  growth [hf.1, hv]

theorem track (hf : E.Carry f v d) (hv : E.Lim v 0) :
    E.Track f 0 (fun a => v a * d a) :=
  ⟨hf.lim hv, hf.2⟩

theorem fst (h : E.Carry k v d) : E.Carry (fun a => (k a).1) v d :=
  ⟨by growth [h.1], h.2.fst⟩

theorem snd (h : E.Carry k v d) : E.Carry (fun a => (k a).2) v d :=
  ⟨by growth [h.1], h.2.snd⟩

theorem slot (h : E.Carry p v d) (s : Slot) :
    E.Carry (fun a => s.get (p a)) v d := by
  cases s
  · exact h.fst
  · exact h.snd

end Carry

theorem Track.scale [NormedSpace ℝ X] (hf : E.Track f x d) (s : E.Base → ℝ) :
    E.Carry (fun a => s a • f a) (fun a => s a) d :=
  ⟨by growth [hf.bdd], hf.fee.scale s⟩

theorem Fee.cost (hf : E.Fee f d) {S : Set X} (p : E.Base → X → Y)
    (hc : ∀ᶠ (a : E) in E.l, Cost (v a) S (p a))
    (hs : ∀ᶠ a in E.l, f a ∈ S) :
    E.Carry (fun a => p a (f a)) v d := by
  constructor
  · growth [(hc.and hs).mono fun _ h => h.1.bound _ h.2]
  · unfold Fee
    change E.Small (fun a => dist (p a (f a)) (p a (f a.alt))) _
    growth [((hc.and hs).and (E.alt.eventually hs)).mono fun _ h =>
      h.1.1.lip _ h.1.2 _ h.2, hf]

theorem Track.carry (h : E.Track f x d) (hv : E.Small (fun _ => (1:ℝ)) v) :
    E.Carry f v d :=
  ⟨h.bdd.trans hv, h.fee.weaken (by growth [hv])⟩

section
variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [CompleteSpace Z]

/-- If the transverse input has small size and correspondingly small
fee, so does the variation from the anchor slice. -/
theorem Track.rect {p : X × Y → Z} {q : E → Z}
    (hf : E.Track f x (fun a => v a * w a))
    (hs : E.Small (fun a => f a - x) v)
    (hh : E.Track h y w)
    (hp : AnalyticAt ℝ p (x, y))
    (he : ∀ᶠ a in E.l, q a = p (f a, h a) - p (x, h a)) :
    E.Small q v ∧ E.Fee q (fun a => v a * w a) := by
  obtain ⟨r, hr, ha⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp.eventually_analyticAt
  let U := Metric.closedBall x r
  let S := Metric.closedBall y r
  have hx : x ∈ U := Metric.mem_closedBall_self hr.le
  have ha' : AnalyticOnNhd ℝ p (U ×ˢ S) :=
    fun z hz => ha (Prod.dist_eq.le.trans (max_le hz.1 hz.2))
  obtain ⟨C, hC⟩ :=
    (Cost.rect (isCompact_closedBall ..) (isCompact_closedBall ..)
      (convex_closedBall ..) ha').exists
  have hmem : ∀ᶠ a in E.l, f a ∈ U ∧ h a ∈ S :=
    (hf.lim.eventually (Metric.closedBall_mem_nhds _ hr)).and
      (hh.lim.eventually (Metric.closedBall_mem_nhds _ hr))
  constructor
  · have hs' : ∀ᶠ a in E.l, ‖q a‖ ≤ C * ‖f a - x‖ := by
      filter_upwards [hmem, he] with a ha he
      rw [he]
      exact (hC.diff _ ha.1 _ hx).bound _ ha.2
    growth [hs', hs]
  · have he' : ∀ᶠ a in E.l, dist (q a) (q a.alt) ≤
        C * ‖f a - x‖ * dist (h a) (h a.alt) + C * dist (f a) (f a.alt) := by
      filter_upwards [hmem, he, E.alt.eventually hmem, E.alt.eventually he] with a ha he hb he'
      rw [he, he']
      refine (dist_triangle _ (p (f a, h a.alt) - p (x, h a.alt)) _).trans (add_le_add ?_ ?_)
      · simp only [dist_eq_norm_sub]
        exact (hC.diff _ ha.1 _ hx).lip _ ha.2 _ hb.2
      · rw [dist_sub_right, dist_eq_norm_sub, dist_eq_norm_sub]
        exact (hC.diff _ ha.1 _ hb.1).bound _ hb.2
    growth [he', hs, hf.fee, hh.fee]

end

end Echo

theorem Echo.Near.post {E : Echo} {X Y : Type}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ X]
    [NormedSpace ℝ Y] [CompleteSpace Y]
    {f g : E → X} {x : X} {p : X → Y} {d : E → ℝ}
    (h : E.Near f g d) (hf : E.Lim f x) (hg : E.Lim g x) (hp : AnalyticAt ℝ p x) :
    E.Near (fun a => p (f a)) (fun a => p (g a)) d := by
  obtain ⟨C, s, hs, hl⟩ := hp.contDiffAt.exists_lipschitzOnWith
  growth [h, ((hf.eventually hs).and (hg.eventually hs)).mono fun _ h =>
    hl.dist_le_mul _ h.1 _ h.2]

theorem Echo.Fee.upgrade {E : Echo} {X : Type} [NormedAddCommGroup X]
    {x : E → X} {v w : E → ℝ} (hx : E.Fee x v)
    (h : ∀ z : E → ℝ, E.Small z v → ∀ᶠ a in E.l, z a ≤ w a) :
    ∀ᶠ a in E.l, dist (x a) (x a.alt) ≤ w a := h _ hx

/-! ## Evaluation safeguarded on compact sets -/

open NC

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [Coord X] [Coord Y]

/-- Safe for evaluation, with margin σ. -/
def Safe (σ : ℝ) (p : X → Y) (x : X) : Prop :=
  σ * ‖x‖ ≤ 1 ∧ ∀ y, ¬ NCAt p y → σ ≤ dist x y

variable {p : X → Y}

theorem Safe.runs [FiniteDimensional ℝ X] {σ : ℝ}
    {ι : Type} {C : Ctx ι} {f : ι → X} (hσ : 0 < σ)
    (hf : RunsR .nc C f) (hs : ∀ᶠ i in C.l, Safe σ p (f i)) :
    RunsR .nc C (fun i => p (f i)) := by
  have hcl : IsClosed {x | Safe σ p x} := by
    unfold Safe
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_le (continuous_const.mul continuous_norm) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hco : IsCompact {x | Safe σ p x} :=
    (isCompact_closedBall 0 (1 / σ)).of_isClosed_subset hcl fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hσ]
      exact hx.1
  apply NCAt.ncOn hco _ hf hs
  intro x hx
  by_contra h
  exact not_le.mpr hσ (by simpa using hx.2 x h)

theorem Echo.Lim.safe {E : Echo} {f : E → X} {x : X} {σ : E → ℝ}
    (hf : E.Lim f x) (hσ : E.Lim σ 0) (hp : NCAt p x) :
    ∀ᶠ a in E.l, Safe (σ a) p (f a) := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hp.eventually
  filter_upwards [(hσ.mul hf.norm).eventually_le_const (show 0 * ‖x‖ < 1 by simp),
    hσ.eventually_le_const (half_pos hr), hf.eventually (Metric.ball_mem_nhds x (half_pos hr))]
    with a ha hb hc
  refine ⟨ha, fun y hy => le_of_not_gt fun hn => hy (hr' ?_)⟩
  rw [Metric.mem_ball]
  exact (dist_triangle y (f a) x).trans_lt <| by
    rw [dist_comm y]
    exact (add_lt_add (hn.trans_le hb) hc).trans_le (add_halves r).le

end OAI.MathematicalPhysics.NewtonianGravity.One.Match

end
end

/-!
# The late filter and basic estimates

Run a page on a suitable schedule. Late = high-precision pages,
then large schedules. This order of limits lets us absorb any
page-dependent losses against powers of the central scale.

`Sample` samples this with the stage invariant across echo, so that
we can pass to limits of bounded, invariant data and still extract
uniform estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Three (Dim)
open Predict Filter
open scoped Topology

variable {D : Dim} {r : ℕ}

/-- Fix a valid book, with layout estimates and their fixed allowances
(radius in mass and normalizing constant). -/
structure Study (D : Dim) (r : ℕ) extends Book D r where
  rad : ℝ
  C : ℝ
  valid : toBook.Valid
  radPos : 0 < rad
  cPos : 0 < C
  layoutNC : toBook.scene.Playable t m rad
  layout : ∀ᶠ c in atTop, ∀ w : Song r, w.toTheme = t → w.c = c →
    (toBook.scene w).Valid col I.y I.v m k.A C rad w

theorem Book.Valid.study {b : Book D r} (h : b.Valid) : ∃ B : Study D r, B.toBook = b := by
  obtain ⟨r, hr, hn, c, hc, hl⟩ := h.scene
  exact ⟨⟨b, r, c, h, hr, hc, hn, hl⟩, rfl⟩

structure Stage (B : Study D r) where
  k : ℕ
  w : Song r

def Study.late (B : Study D r) : Filter (Stage B) :=
  atTop.bind fun k => (songs B.t (B.page k).J).map (Stage.mk k)

variable {B : Study D r}

theorem late_iff {p : Stage B → Prop} :
    (∀ᶠ g in B.late, p g) ↔ ∀ᶠ k in atTop, ∀ᶠ w in songs B.t (B.page k).J, p ⟨k, w⟩ :=
  Iff.rfl

attribute [irreducible] Study.late

namespace Stage
variable (g : Stage B)

abbrev page := B.page g.k
abbrev σ := g.page.σ
abbrev M := g.page.M
abbrev δ := g.page.δ

abbrev scene := B.scene g.w
abbrev test := g.page.test g.w

theorem pageValid : g.page.Valid B.toRig B.I B.ρ := B.valid.page g.k

theorem sig : 0 < g.σ := g.pageValid.pos
theorem small : g.σ ≤ 1 := g.pageValid.small
theorem high : 1 ≤ g.M := g.pageValid.one
theorem delta : 0 < g.δ := div_pos (pow_pos g.sig _) (one_pos.trans_le g.high)

/-- Central and edge rates for the half solver. -/
def zeroRate := B.ρ ^ g.w.c
def eps (i : ℕ) := B.ρ ^ (g.w.c + i)

structure Good : Prop where
  theme : g.w.toTheme = B.t
  pre : g.w.Prefix g.page.J
  fits : g.page.Fits B.toRig B.I B.ρ g.w
  works (e : Edge) :
    (g.test e).toTest.Works B.k B.t.l (g.test e).proc (g.w.n e.near)
  scene : g.scene.Valid B.col B.I.y B.I.v B.m B.k.A B.C B.rad g.w
  radius : g.δ ≤ B.rad

end Stage

namespace Study
variable (B)

theorem rate : 0 < B.ρ := B.valid.decay.rate.1
theorem rate_lt : B.ρ < 1 := B.valid.decay.rate.2
theorem period : 0 < B.t.K := Nat.mul_pos (by decide) B.valid.period

theorem pages_late : Tendsto Stage.k B.late atTop := by
  intro s hs
  exact late_iff.mpr ((eventually_mem_set.mpr hs).mono fun k hk => .of_forall fun _ => hk)

theorem sigma_late : Tendsto Stage.σ B.late (𝓝 0) :=
  B.valid.fine.comp B.pages_late

theorem delta_late : Tendsto Stage.δ B.late (𝓝 0) := by
  change Tendsto (fun g : Stage B => g.σ ^ 4 / g.M) B.late _
  growth [B.sigma_late, fun g : Stage B => g.high]

theorem central : Tendsto (fun g => g.w.c) B.late atTop := by
  intro s hs
  exact late_iff.mpr (.of_forall fun _ =>
    (eventually_songs ..).mpr ((eventually_mem_set.mpr hs).mono fun _ hc w hw =>
      show w.c ∈ s from hw.2.2.symm ▸ hc))

theorem theme : ∀ᶠ g in B.late, g.w.toTheme = B.t ∧ g.w.Prefix g.page.J :=
  late_iff.mpr (.of_forall fun _ => (eventually_songs ..).mpr
    (.of_forall fun _ _ h => ⟨h.1, h.2.1⟩))

/-- A finite set for the table keys at fixed requested prefix. -/
def keys (J : ℕ) : Set (Key r) :=
  Set.univ ×ˢ (Set.Iio B.t.K ×ˢ (Set.univ ×ˢ Set.Iic (J * B.t.K)))

theorem keys_finite (J : ℕ) : (B.keys J).Finite :=
  Set.finite_univ.prod ((Set.finite_Iio _).prod (Set.finite_univ.prod (Set.finite_Iic _)))

theorem key_mem (J : ℕ) {w : Song r} (h : w.toTheme = B.t) (e : Edge) :
    w.key J e ∈ B.keys J := by
  rw [Song.key, h]
  exact ⟨trivial, Nat.mod_lt _ B.period, trivial, min_le_right e.i _⟩

/-- All the main input conditions hold late. -/
theorem good : ∀ᶠ g in B.late, g.Good := by
  have hf : ∀ᶠ g in B.late, g.page.Fits B.toRig B.I B.ρ g.w :=
    late_iff.mpr (.of_forall fun k => (B.valid.page k).fits)
  have hw : ∀ᶠ g in B.late, ∀ e,
      (g.test e).toTest.Solution B.k B.t.l (g.test e).proc →
      (g.test e).toTest.Works B.k B.t.l (g.test e).proc (g.w.n e.near) := by
    refine late_iff.mpr (.of_forall fun k => (eventually_songs ..).mpr ?_)
    let p := B.page k
    have h : ∀ᶠ n in atTop, ∀ i ∈ B.keys p.J,
        (p.table i).toTest.Solution B.k B.t.l (p.table i).proc →
        (p.table i).toTest.Works B.k B.t.l (p.table i).proc n := by
      apply (B.keys_finite _).eventually_all.mpr
      intro i _
      by_cases h : (p.table i).toTest.Solution B.k B.t.l (p.table i).proc
      · exact h.works.mono fun _ h _ => h
      · exact .of_forall fun _ hh => (h hh).elim
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop N] with c hc
    rintro w ⟨ht, -, rfl⟩ e
    apply hN _ _ _ (B.key_mem _ ht e)
    change N ≤ w.n e.near
    rw [Song.n, Song.h, ht]
    exact le_trans (le_add_right hc) (Nat.le_mul_of_pos_left _ B.valid.step)
  filter_upwards [B.theme, hf, hw, B.central.eventually B.layout,
    B.delta_late.eventually_le_const B.radPos] with g ht hf hw hl hr
  exact ⟨ht.1, ht.2, hf, fun e => hw e (hf.test e).solution, hl _ ht.1 rfl, hr⟩

/-- Absorb any page-dependence with a central rate. -/
theorem absorbs (f : ℕ → ℝ) :
    Tendsto (fun g => f g.k * g.zeroRate) B.late (𝓝 0) := by
  intro s hs
  refine late_iff.mpr (.of_forall fun k => (eventually_songs ..).mpr ?_)
  have ht : Tendsto (fun c : ℕ => f k * B.ρ ^ c) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one B.rate.le B.rate_lt).const_mul (f k)
  filter_upwards [ht.eventually (eventually_mem_set.mpr hs)] with c hc
  rintro w ⟨-, -, rfl⟩
  exact hc

end Study

/-! ## Rates on a stage -/

namespace Stage
variable (g : Stage B)

theorem eps_mul (i) : g.eps i = g.zeroRate * B.ρ ^ i := pow_add ..

@[simp] theorem eps_zero : g.eps 0 = g.zeroRate := rfl

theorem eps_step (i) : g.eps (i+1) = g.eps i * B.ρ := pow_succ ..

theorem eps_pos (i) : 0 < g.eps i := pow_pos B.rate _

theorem eps_le (i) : g.eps i ≤ g.zeroRate :=
  pow_le_pow_of_le_one B.rate.le B.rate_lt.le (Nat.le_add_right ..)

theorem rate (i) : B.col.rate ^ (g.w.c + i) ≤ g.eps i ^ 4 := by
  rw [eps, pow_right_comm]
  exact pow_le_pow_left₀ B.valid.col.rate.1.le B.valid.rate _

def tax (i : ℤ) := g.w.L i ^ (B.k.A / 1000)

theorem L_one (i) : 1 ≤ g.w.L i := one_le_pow₀ (by norm_num)
theorem L_pos (i) : 0 < g.w.L i := one_pos.trans_le (g.L_one i)

theorem tax_one (i) : 1 ≤ g.tax i := Real.one_le_rpow (g.L_one _) (by positivity)
theorem tax_pos (i) : 0 < g.tax i := one_pos.trans_le (g.tax_one i)

theorem tax_min (i) : g.tax 0 ≤ g.tax i := by
  apply Real.rpow_le_rpow (g.L_pos _).le _ (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  simp only [Song.n, Song.h, Int.natAbs_zero, add_zero]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

theorem readCost (i) : Model.readCost g.w B.k i = g.tax i ^ 5 := by
  rw [tax, ← Real.rpow_mul_natCast (g.L_pos i).le]
  unfold Model.readCost
  congr 1
  ring

theorem tax_small (i) : g.tax i ^ 10 ≤ g.w.L i := by
  rw [tax, ← Real.rpow_mul_natCast (g.L_pos i).le]
  apply Real.rpow_le_self_of_one_le (g.L_one i)
  have h : B.k.A ≤ 1 := B.k.lo_le_one _
  linarith

theorem fee (i) : Test.fee B.k (g.w.n i) ≤ g.tax i := by
  exact Real.rpow_le_rpow_of_exponent_le (g.L_one i) (by
    have h : 0 < B.k.A := by positivity
    linarith)

namespace Good
variable {g} (h : g.Good)
include h

theorem n_far (e : Edge) : g.w.n e.far = g.w.n e.near + B.t.l := by
  simp [Song.n, Song.h, h.theme, ← add_assoc, mul_add]

theorem n_slot (e : Edge) (s : Slot) :
    g.w.n (s.enc e) = Test.index B.t.l (g.w.n e.near) s := by
  cases s
  · rw [Slot.near_enc]
    rfl
  · rw [Slot.far_enc, h.n_far]
    rfl

theorem L_far (e : Edge) : g.w.L e.far = g.w.L e.near * B.t.R := by
  rw [Song.L, h.n_far, pow_add]
  rfl

theorem tax_far (e : Edge) :
    g.tax e.far = g.tax e.near * B.t.R ^ (B.k.A / 1000) := by
  rw [tax, h.L_far, Real.mul_rpow (g.L_pos _).le
    (show 0 ≤ B.t.R by unfold Theme.R; positivity)]
  rfl

theorem lag (e : Edge) : Test.lag B.k (g.w.n e.near) ≤ g.eps e.i ^ 4 := by
  rw [Song.n, Song.h, e.natAbs_near, h.theme, eps, pow_right_comm]
  unfold Test.lag Three.scaleL
  rw [pow_mul, ← Real.rpow_pow_comm (by positivity)]
  exact pow_le_pow_left₀ (by unfold Test.lag; positivity) B.valid.lag _

theorem width : (g.tax 0)⁻¹ ≤ g.scene.h ∧ g.scene.h ≤ g.zeroRate ^ 4 :=
  ⟨by rw [tax, ← Real.rpow_neg (g.L_pos _).le]; exact h.scene.width.1,
   h.scene.width.2.trans (g.rate 0)⟩

end Good
end Stage

/-- Echo sampling late stages. -/
structure Sample (B : Study D r) (E : Echo) where
  toFun : E.Base → Stage B
  late : Tendsto (fun a : E => toFun a) E.l B.late

namespace Sample
variable {E : Echo} (g : Sample B E)

instance : CoeFun (Sample B E) (fun _ => E.Base → Stage B) := ⟨toFun⟩

theorem good : ∀ᶠ (a : E) in E.l, (g a).Good := g.late.eventually B.good

theorem sig : Tendsto (fun a : E => (g a).σ) E.l (𝓝 0) :=
  B.sigma_late.comp g.late

theorem delta : Tendsto (fun a : E => (g a).δ) E.l (𝓝 0) :=
  B.delta_late.comp g.late

/-- Rate rules for use with `growth`. -/
theorem rates :
    Tendsto (fun a : E => (g a).σ) E.l (𝓝 0) ∧
    Tendsto (fun a : E => ((g a).M / (g a).σ)^10 * (g a).zeroRate) E.l (𝓝 0) ∧
    (∀ᶠ (a : E) in E.l, 0 < (g a).σ ∧ 1 ≤ (g a).M ∧ 0 < (g a).zeroRate) :=
  ⟨g.sig, (B.absorbs (fun k => ((B.page k).M / (B.page k).σ)^10)).comp g.late,
   .of_forall (fun _ => ⟨(g _).sig, (g _).high, (g _).eps_pos 0⟩)⟩

theorem margin : ∀ᶠ (a : E) in E.l, (g a).δ = (g a).σ ^ 4 / (g a).M :=
  .of_forall fun _ => rfl

theorem eps (i : E.Base → ℕ) : ∀ᶠ (a : E) in E.l,
    0 < (g a).eps (i a) ∧ (g a).eps (i a) ≤ (g a).zeroRate :=
  .of_forall fun _ => ⟨(g _).eps_pos _, (g _).eps_le _⟩

theorem eps_mul (i : E.Base → ℕ) : ∀ᶠ (a : E) in E.l,
    (g a).eps (i a) = (g a).zeroRate * B.ρ ^ i a :=
  .of_forall fun _ => (g _).eps_mul _

theorem tax (i : E.Base → ℤ) : ∀ᶠ (a : E) in E.l,
    1 ≤ (g a).tax (i a) ∧ ((g a).tax (i a))⁻¹ ≤ (g a).zeroRate ^ 4 :=
  g.good.mono fun a h =>
    ⟨(g a).tax_one _, (inv_anti₀ ((g a).tax_pos _) ((g a).tax_min _)).trans
      (h.width.1.trans h.width.2)⟩

theorem zeroRate : Tendsto (fun a : E => (g a).zeroRate) E.l (𝓝 0) := by
  growth [g.rates]

end Sample

/-- Counterexample transfer. -/
theorem Study.counterexample {p : Stage B → Prop} (h : ¬ ∀ᶠ g in B.late, p g) :
    ∃ (E : Echo) (g : Sample B E), ∀ a, ¬ p (g a) := by
  obtain ⟨_, _, ht, hp⟩ := Echo.counterexample h
  exact ⟨_, ⟨_, ht⟩, hp⟩

/-- Two-observation transfer with an arbitrary symmetric condition. -/
theorem Study.two {I X : Type} {A P : Stage B → I → X → X → Prop}
    (hs : ∀ g i x y, A g i x y → A g i y x)
    (h : ∀ {E : Echo} (g : Sample B E) (i : E.Base → I) (x : E → X),
      (∀ᶠ (a : E) in E.l, A (g a) (i a) (x a) (x a.alt)) →
      ∀ᶠ (a : E) in E.l, P (g a) (i a) (x a) (x a.alt)) :
    ∀ᶠ g in B.late, ∀ i x y, A g i x y → P g i x y := by
  by_contra hn
  obtain ⟨E, g, hn⟩ := Study.counterexample hn
  push Not at hn
  choose i x y hf hn using hn
  let z (a : E) := bif a.side then x a else y a
  have hp := h g i z (.of_forall (fun
    | ⟨a, true⟩ => hf a
    | ⟨a, false⟩ => hs _ _ _ _ (hf a)))
  obtain ⟨a, ha⟩ := E.exists_half true hp
  exact hn a ha

end OAI.MathematicalPhysics.NewtonianGravity.One.Match
