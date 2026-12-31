module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.WP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Compact Sweep: propagation contract

Finite propagation and its stability, for the PEC system of Basic.
See `Propagation`. With WP this supplies the compact-sweep PDE theorems
for ADf.

* Propagation takes place in drained compacts, which include short pieces
  of causal curves toward the bottom.
* `Propagation.grow`: robust enlargement of such a compact.
* `Propagation.full`: subsidiary system — CEFE holds near the compact
  if constrained on the bottom.
* `Propagation.unique`: uniqueness, similarly local.
* Variants `*_hy` for varying metric.
* `Propagation.smooth`: smoothness propagates, under compatibility.
* `Propagation.approx`: approximate discharge of constraints, for
  interior problems (no wall).

One can use compacts without negative times, or of both signs. Even in
the former case we work with solutions through a margin at the bottom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Geometry of sweeps -/

/-- The short past stays in K, at a given point. -/
def Down (d : Drum) (g : Lor (flat 4)) (K : Set (V 4)) (p : V 4) : Prop :=
  ∃ U ∈ 𝓝[d.tube] p, ∀ y, g.Causal U y p → y ∈ K

/-- A compact that drains to the bottom, by a local past condition
(toward the future if time is negative). -/
structure Drained (d : Drum) (g : Lor (flat 4)) (K : Set (V 4)) : Prop where
  compact : IsCompact K
  sub : K ⊆ d.tube
  pos : ∀ p ∈ K, 0 < p 0 → Down d g K p
  neg : ∀ p ∈ K, p 0 < 0 → Down d g.reverse K p

/-- Variant freely stopping on E. -/
structure DrainedTo (d : Drum) (g : Lor (flat 4)) (K E : Set (V 4)) : Prop where
  compact : IsCompact K
  sub : K ⊆ d.tube
  stopCompact : IsCompact E
  stopSub : E ⊆ K
  pos : ∀ p ∈ K \ E, 0 < p 0 → Down d g K p
  neg : ∀ p ∈ K \ E, p 0 < 0 → Down d g.reverse K p

/-- Sliced with future vertical. -/
structure Upright (m : Mat 4 4) : Prop where
  sliced : Sliced m
  time : (Cone.ofSlice m).time (tx 1 0)

/-- Continuous, upright metric near K. -/
def Plumb (d : Drum) (g : Lor (flat 4)) (K : Set (V 4)) : Prop :=
  ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p,
    Upright (g.mat q) ∧
    g.cone q = Cone.ofSlice (g.mat q) ∧
    ContinuousWithinAt (fun z : V 4 => g.mat z) d.tube q

/-- Nonstandard comparison with reference Lorentz metric. C¹ bounds and
limiting cone included in reference cone; e.g., if converging in C¹ to
the reference (even up to conformal factor). -/
structure Tracks (d : Drum) (g : Lor (flat 4)) (K : Set (V 4))
    (h : Hy (V 4 → Mat 4 4)) : Prop where
  bound (p : Hy (V 4)) : d.Halo K p → JetAt .base 1 1 h p
  symm (p : Hy (V 4)) : d.Halo K p → Ev (h p).IsSymm
  limit : ∀ p ∈ K, ∃ m : Mat 4 4,
    Near (𝓝 m) (h p) ∧ Upright m ∧
    ∀ v, (Cone.ofSlice m).causal v → g.causal p v

section
variable {d : Drum} {g : Lor (flat 4)} {K E : Set (V 4)}

lemma Drained.toEmpty (h : Drained d g K) : DrainedTo d g K ∅ :=
  ⟨h.compact, h.sub, isCompact_empty, empty_subset _,
    fun p hp => h.pos p hp.1, fun p hp => h.neg p hp.1⟩

lemma drainedTo_empty : DrainedTo d g K ∅ ↔ Drained d g K :=
  ⟨fun h => ⟨h.compact, h.sub,
    fun p hp => h.pos p ⟨hp, id⟩, fun p hp => h.neg p ⟨hp, id⟩⟩, Drained.toEmpty⟩

lemma drained_of_zero (hc : IsCompact K) (hs : K ⊆ d.tube)
    (he : ∀ p ∈ K, p 0 = 0) : Drained d g K :=
  ⟨hc, hs, fun p hp h => False.elim (h.ne (he p hp).symm),
    fun p hp h => False.elim (h.ne (he p hp))⟩

end

/-! ## Equations -/

namespace Problem

/-- Causal structure of solution. -/
def lor (P : Problem) (w : V 4 → State) : Lor (flat 4) :=
  Lor.ofSlice (P.metric w)

/-- Defect in `Full`. -/
def defect (P : Problem) (w : V 4 → State) (κ : ℝ) (p : V 4) : ℝ :=
  ‖unsplitAt (P.raw w) p 0‖ + |(w p).I.dot (w p).I - κ| + ‖(w p).ψ‖

/-- Initial errors on a time slice, including spatial derivatives of ψ. -/
def seed (P : Problem) (w : V 4 → State) (κ : ℝ) (p : V 4) : ℝ :=
  ‖(unsplitAt (P.raw w) p 0).spatial‖ + |(w p).I.dot (w p).I - κ| +
    ‖(w p).ψ‖ + ‖tail (parts (fun q => (w q).ψ) p)‖

end Problem

class Propagation : Prop where

  /-- Robust growth. Given respective relative neighborhoods of K and E,
  one can find larger compacts L and F within them, draining even for
  the new metric. -/
  grow {d : Drum} {g : Lor (flat 4)} {K E U O : Set (V 4)}
      {h : Hy (V 4 → Mat 4 4)}
      (hd : DrainedTo d g K E) (hg : Plumb d g K) (ht : Tracks d g K h)
      (hU : ∀ p ∈ K, U ∈ 𝓝[d.tube] p) (hO : ∀ p ∈ E, O ∈ 𝓝[d.tube] p) :
      ∃ L ⊆ U, ∃ F ⊆ O,
        Ev (DrainedTo d (Lor.ofSlice h) L F) ∧
        (∀ p ∈ K, L ∈ 𝓝[d.tube] p) ∧
        (∀ p ∈ E, F ∈ 𝓝[d.tube] p)

  /-- If a PEC solution has no source near K and has constrained data at
  time zero there (matched to b), then the constraints propagate: full
  CEFE. May freely stop in E where full CEFE etc. are already known. -/
  full {d : Drum} {P : Problem} {w : V 4 → State} {K E : Set (V 4)}
      {κ : ℝ} {b : V 3 → State}
      (hα : P.α = 1) (hc : P.c ≠ 0)
      (hd : DrainedTo d (P.lor w) K E)
      (hw : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q ∧ P.source w q = 0)
      (hb : ∀ x : V 3, tx 0 x ∈ K → ∀ᶠ y in 𝓝[d.base] x,
        ContDiffAt ℝ 1 b y ∧ w (tx 0 y) = b y ∧ P.Initial b κ y)
      (he : ∀ p ∈ E, ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q) :
      ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q

  /-- Starting with full equations at all the feet, instead of initial
  constraints. -/
  full_from_feet {d : Drum} {P : Problem} {w : V 4 → State} {K E : Set (V 4)}
      {κ : ℝ}
      (hα : P.α = 1) (hc : P.c ≠ 0)
      (hd : DrainedTo d (P.lor w) K E)
      (hw : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q ∧ P.source w q = 0)
      (hb : ∀ x : V 3, tx 0 x ∈ K → ∀ᶠ y in 𝓝[d.base] x, P.Full w κ (tx 0 y))
      (he : ∀ p ∈ E, ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q) :
      ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q

  /-- Uniqueness for PEC. Use the cones of w for comparison with u. -/
  unique {d : Drum} {P : Problem} {w u : V 4 → State} {K E : Set (V 4)}
      (hα : P.α = 1)
      (hd : DrainedTo d (P.lor w) K E)
      (hw : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q ∧ P.Sol d u q)
      (hb : ∀ x : V 3, tx 0 x ∈ K → ∀ᶠ y in 𝓝[d.base] x, w (tx 0 y) = u (tx 0 y))
      (he : ∀ p ∈ E, ∀ᶠ q in 𝓝[d.tube] p, w q = u q) :
      ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, w q = u q

  /-- Variant of `full` using a fixed compact and the halo notation.
  Drainage can be for reference metric. Even here no quantitative requirement
  on c (e.g., it can be an infinitesimal curvature scaling). -/
  full_hy {d : Drum} {g : Lor (flat 4)} {K E : Set (V 4)}
      {P : Hy Problem} {w : Hy (V 4 → State)} {κ : Hy ℝ} {b : Hy (V 3 → State)}
      (hα : Ev (P.α = 1)) (hc : Ev (P.c ≠ 0))
      (hd : DrainedTo d g K E) (hg : Plumb d g K) (ht : Tracks d g K (P.metric w))
      (hw : ∀ p : Hy (V 4), d.Halo K p → Ev (P.Sol d w p ∧ P.source w p = 0))
      (hb : ∀ x : Hy (V 3), d.Halo K (tx 0 x) →
        Ev (ContDiffAt ℝ 1 b x ∧ w (tx 0 x) = b x ∧ P.Initial b κ x))
      (he : ∀ p : Hy (V 4), d.Halo E p → Ev (P.Full w κ p)) :
      ∀ p : Hy (V 4), d.Halo K p → Ev (P.Full w κ p)

  full_from_feet_hy {d : Drum} {g : Lor (flat 4)} {K E : Set (V 4)}
      {P : Hy Problem} {w : Hy (V 4 → State)} {κ : Hy ℝ}
      (hα : Ev (P.α = 1)) (hc : Ev (P.c ≠ 0))
      (hd : DrainedTo d g K E) (hg : Plumb d g K) (ht : Tracks d g K (P.metric w))
      (hw : ∀ p : Hy (V 4), d.Halo K p → Ev (P.Sol d w p ∧ P.source w p = 0))
      (hb : ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (P.Full w κ (tx 0 x)))
      (he : ∀ p : Hy (V 4), d.Halo E p → Ev (P.Full w κ p)) :
      ∀ p : Hy (V 4), d.Halo K p → Ev (P.Full w κ p)

  /-- Similar uniqueness variant. -/
  unique_hy {d : Drum} {g : Lor (flat 4)} {K E : Set (V 4)}
      {P : Hy Problem} {w u : Hy (V 4 → State)}
      (hα : Ev (P.α = 1))
      (hd : DrainedTo d g K E) (hg : Plumb d g K) (ht : Tracks d g K (P.metric w))
      (hw : ∀ p : Hy (V 4), d.Halo K p → Ev (P.Sol d w p ∧ P.Sol d u p))
      (hb : ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (w (tx 0 x) = u (tx 0 x)))
      (he : ∀ p : Hy (V 4), d.Halo E p → Ev (w p = u p)) :
      ∀ p : Hy (V 4), d.Halo K p → Ev (w p = u p)

  /-- Smooth recovery through a drained compact, from high finite
  regularity, smooth coefficients and compatible smooth data near the
  feet. The extension convention gives the through-wall conclusion. -/
  smooth {d : Drum} {P : Problem} {w : V 4 → State} {K : Set (V 4)}
      {b : V 3 → State}
      (hα : P.α = 1) (hd : Drained d (P.lor w) K)
      (hclean : Clean d.tube w)
      (hw : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q ∧ ContDiffAt ℝ (price 0) w q)
      (hn : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Nice d q ∧ SmoothNear P.a q)
      (hb : ∀ x : V 3, tx 0 x ∈ K →
        SmoothNear b x ∧ (∀ᶠ y in 𝓝[d.base] x, w (tx 0 y) = b y))
      (hc : ∀ x : V 3, tx 0 x ∈ K → ∀ᶠ y in 𝓝[d.rim] x, P.Corner d b y) :
      ∀ p ∈ K, SmoothNear w p

  /-- Interior approximate discharge. Polynomial loss OK e.g. for
  propagating super-polynomial smallness. -/
  approx {g : Lor (flat 4)} {K : Set (V 4)}
      {P : Hy Problem} {w : Hy (V 4 → State)} {κ σ : Hy ℝ}
      (hα : Ev (P.α = 1)) (hc : Ev (P.c = 1)) (hκ : κ ≲ 1)
      (hσ : σ ≺ 1) (hpos : Ev (0 < σ))
      (hd : Drained .space g K) (hg : Plumb .space g K)
      (ht : Tracks .space g K (P.metric w))
      (hw : ∀ p : Hy (V 4), Drum.space.Halo K p →
        Ev (P.Sol .space w p) ∧
        JetAt .base 2 1 P.a p ∧ JetAt .base 2 1 w p ∧ Robust (P.cof w p))
      (hs : ∀ p : Hy (V 4), Drum.space.Halo K p →
        JetAt .base 1 (σ^16) (P.source w) p)
      (hb : ∀ x : Hy (V 3), Drum.space.Halo K (tx 0 x) →
        P.seed w κ (tx 0 x) ≲ σ^16) :
      ∀ p : Hy (V 4), Drum.space.Halo K p → P.defect w κ p ≲ σ

/-! ## Convenience lemmas -/

variable {d : Drum} {g g' : Lor (flat 4)} {p : V 4} {K E L : Set (V 4)}

lemma Down.of_mem (h : K ∈ 𝓝[d.tube] p) : Down d g K p :=
  ⟨K, h, fun _ h => h.left_mem⟩

lemma Down.mono (h : Down d g K p) (hs : ∀ᶠ q in 𝓝[d.tube] p, q ∈ K → q ∈ L) :
    Down d g L p := by
  obtain ⟨U, hu, h⟩ := h
  refine ⟨U ∩ {q | q ∈ K → q ∈ L}, inter_mem hu hs, fun _ hc => ?_⟩
  exact hc.left_mem.2 (h _ (hc.mono inter_subset_left))

lemma Down.inter (h : Down d g K p) (k : Down d g L p) : Down d g (K ∩ L) p := by
  obtain ⟨U, hu, h⟩ := h
  obtain ⟨S, hs, k⟩ := k
  exact ⟨U ∩ S, inter_mem hu hs, fun _ hc =>
    ⟨h _ (hc.mono inter_subset_left), k _ (hc.mono inter_subset_right)⟩⟩

lemma Down.change (h : Down d g K p)
    (k : ∀ᶠ q in 𝓝[d.tube] p, ∀ v, g'.causal q v → g.causal q v) :
    Down d g' K p := by
  obtain ⟨U, hu, h⟩ := h
  obtain ⟨S, hs, k⟩ := k.exists_mem
  exact ⟨U ∩ S, inter_mem hu hs, fun _ hc =>
    h _ ((hc.change fun _ hq => k _ hq.2).mono inter_subset_left)⟩

lemma DrainedTo.change (h : DrainedTo d g K E)
    (k : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, ∀ v, g'.causal q v → g.causal q v) :
    DrainedTo d g' K E := by
  refine ⟨h.compact, h.sub, h.stopCompact, h.stopSub,
    fun p hp t => (h.pos p hp t).change (k p hp.1), fun p hp t => (h.neg p hp t).change ?_⟩
  exact (k p hp.1).mono fun _ hc _ hv =>
    (Cone.reverse_causal ..).mpr (hc _ ((Cone.reverse_causal ..).mp hv))

lemma Drained.change (h : Drained d g K)
    (k : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, ∀ v, g'.causal q v → g.causal q v) :
    Drained d g' K :=
  drainedTo_empty.mp (h.toEmpty.change k)

/-- No-stop growth. -/
lemma Drained.grow [Propagation] {U : Set (V 4)} {h : Hy (V 4 → Mat 4 4)}
    (hd : Drained d g K) (hg : Plumb d g K) (ht : Tracks d g K h)
    (hu : ∀ p ∈ K, U ∈ 𝓝[d.tube] p) :
    ∃ L ⊆ U, Ev (Drained d (Lor.ofSlice h) L) ∧ ∀ p ∈ K, L ∈ 𝓝[d.tube] p := by
  obtain ⟨L, hL, F, hF, he, hk, -⟩ :=
    Propagation.grow hd.toEmpty hg ht hu (O := ∅) (fun _ h => h.elim)
  have : F = ∅ := subset_empty_iff.mp hF
  subst F
  exact ⟨L, hL, he.mono drainedTo_empty.mp, hk⟩

lemma down_barrier {f : V 4 → ℝ}
    (hf : ∀ᶠ q in 𝓝[d.tube] p, g.WTimeAt f q)
    (hk : ∀ᶠ q in 𝓝[d.tube] p, f q ≤ f p → q ∈ K) :
    Down d g K p := by
  refine ⟨_, hf.and hk, fun y hy => hy.left_mem.2 ?_⟩
  exact hy.test_le fun _ h => h.1

lemma wTimeAt_of_fderiv {f : V 4 → ℝ} (hf : ContDiffAt ℝ 1 f p)
    (hp : ∀ v, g.causal p v → 0 ≤ fderiv ℝ f p v) : g.WTimeAt f p := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hf, fun v h => ?_⟩
  rw [jac_mulVec]
  exact hp v h

lemma Drained.inter (h : Drained d g K) (h' : Drained d g L) :
    Drained d g (K ∩ L) :=
  ⟨h.compact.inter h'.compact, inter_subset_left.trans h.sub,
    fun p hp t => (h.pos p hp.1 t).inter (h'.pos p hp.2 t),
    fun p hp t => (h.neg p hp.1 t).inter (h'.neg p hp.2 t)⟩

lemma Drained.future (h : Drained d g K) : Drained d g (K ∩ {p | 0 ≤ p 0}) :=
  ⟨h.compact.inter_right (isClosed_le continuous_const (continuous_apply _)),
    inter_subset_left.trans h.sub,
    fun p hp t => (h.pos p hp.1 t).inter (.of_mem
      (nhdsWithin_le_nhds ((continuous_apply _).continuousAt (Ici_mem_nhds t)))),
    fun _ hp t => (t.not_ge hp.2).elim⟩

lemma Drained.past (h : Drained d g K) : Drained d g (K ∩ {p | p 0 ≤ 0}) :=
  ⟨h.compact.inter_right (isClosed_le (continuous_apply _) continuous_const),
    inter_subset_left.trans h.sub, fun _ hp t => (t.not_ge hp.2).elim,
    fun p hp t => (h.neg p hp.1 t).inter (.of_mem
      (nhdsWithin_le_nhds ((continuous_apply _).continuousAt (Iic_mem_nhds t))))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
