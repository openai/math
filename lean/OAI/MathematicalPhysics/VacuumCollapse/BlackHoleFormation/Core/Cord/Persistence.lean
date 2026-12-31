module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic

/-!
# Strict horizon persistence and kick: interfaces and basics
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Graph SmoothBranching.Bichar SmoothBranching.World
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-!
## Short-window kick

This directory supplies horizons for both the actual chamber problem
and the splice to the anchor. We work globally in expanding time.
The normalized metrics here are extended globally; the edge uses the
usual chamber shell (only). Construction uses persistence for
strictly bunched sheets.

The common key estimate is a kick in the backward direction: a causal
path starting (in that direction) a small distance below the horizon
must approximately double that separation, or leave the shell, a
bounded amount of time down the path. This is used

* to exclude infinite past in spite of arbitrarily small initial distance;
* to bound variation of the horizon with the metric, by testing against
  generators of the varied horizon.

So we ask the kick to be robust under small value errors in the metric,
up to a small constant times the initial distance.
-/

@[expose] public section

structure Safe (g : Met) : Prop where
  cd : ContDiff ℝ 2 g
  sliced : ∀ p, Sliced (g p)

structure Nice (k : ℕ) (g : Met) : Prop extends Safe g where
  high : ContDiff ℝ k g

/-- Uniform closeness of metrics on chamber time slabs. -/
def Close (I : Set ℝ) (g g' : Met) (w : ℝ) : Prop :=
  ∀ p ∈ chamber I, dist (g p) (g' p) ≤ w

/-- Causal travel within the shell. -/
abbrev Travel (g : Met) : V 4 → V 4 → Prop :=
  (Lor.ofSlice g).Causal (shell rim stop)

def Doubles (g : Met) (h : Sheet) (t D ε w : ℝ) : Prop :=
  ∀ g' : Met, Safe g' → Close (Icc (t-D) t) g g' w →
    ∀ x y, Travel g' x y → x 0 = t-D → y 0 = t →
      h.gap y ≤ -ε → h.gap x ≤ -(2 * ε)

def Kick (g : Met) (h : Sheet) (d : ℝ) : Prop :=
  ∀ t, ∃ D ∈ Icc 1 d⁻¹, ∀ ε ∈ Ioc 0 d, Doubles g h t D ε (d * ε)

/-- Intrinsic edge, with usual default. -/
def hull (g : Met) := edge g rim stop

def lip (g : Met) := (hull g).extGraph

/-- Horizon profile. -/
def bow (g : Met) : Horizon where
  toRadGraph := lip g
  star := angle 0
  flow := SphereField.φ ((hull g).B g)
  label := SphereField.label ((hull g).B g)

structure Sturdy (k : ℕ) (g : Met) : Prop where
  nice : Nice k g
  edge : (hull g).Edge g rim stop
  high : (hull g).Reg k

structure Filled (k : ℕ) (g : Met) : Prop extends Sturdy k g where
  brief : (lip g).BriefPast g univ

lemma Safe.regular {g : Met} (hg : Safe g) (p : V 4) : Regular g p :=
  ⟨hg.cd.contDiffAt, .of_forall hg.sliced⟩

lemma Nice.of_le {g : Met} {j k : ℕ} (hg : Nice k g) (le : j ≤ k) : Nice j g :=
  ⟨hg.toSafe, hg.high.of_le (by exact_mod_cast le)⟩

variable {g g' : Met} {I J : Set ℝ} {w u d d' : ℝ} {h : Sheet} {k : ℕ}

lemma Close.mono (c : Close I g g' w) (h : J ⊆ I) (hu : w ≤ u) : Close J g g' u :=
  fun p hp => (c p ⟨h hp.1, hp.2⟩).trans hu

lemma Close.refl (hw : 0 ≤ w) : Close I g g w :=
  fun _ _ => (dist_self _).trans_le hw

lemma Close.symm (c : Close I g g' w) : Close I g' g w :=
  fun p hp => (dist_comm ..).trans_le (c p hp)

lemma Kick.mono (c : Kick g h d) (pos : 0 < d') (le : d' ≤ d) : Kick g h d' := by
  intro t
  obtain ⟨D, ⟨one, bound⟩, ok⟩ := c t
  refine ⟨D, ⟨one, bound.trans (by simpa only [one_div] using one_div_le_one_div_of_le pos le)⟩, ?_⟩
  intro ε hε g' safe close
  exact ok ε ⟨hε.1, hε.2.trans le⟩ g' safe
    (close.mono Subset.rfl (mul_le_mul_of_nonneg_right le hε.1.le))

lemma lip_gap (g : Met) : (lip g).gap = (hull g).gap :=
  (hull g).ext_gap

lemma Sturdy.front (f : Sturdy k g) : (hull g).Front g :=
  ⟨f.edge.toValid, f.edge.face⟩

lemma Sturdy.cd (f : Sturdy k g) : ContDiff ℝ k (lip g).r :=
  f.high.cd_ext (WithTop.coe_le_coe.mpr le_top)

lemma Sturdy.reg (f : Sturdy k g) : (lip g).Reg k univ :=
  ⟨f.edge.toValid.ext_reg.pos, fun _ _ => f.cd.contDiffAt⟩

lemma Sturdy.bounds (f : Sturdy k g) {t : ℝ} {x : V 3} (hx : rad x = 1) :
    (lip g).r (t, x) ∈ Ioo rim stop := by
  rw [lip, Sheet.ext_radius hx]
  exact f.edge.bounds ..

end

/-!
## Strict-edge persistence, all windows

Here indices and moving windows use the fixed ultrapower. Metrics are
tracked through high order in *every* window. This means that in each
window we see convergence to an ordinary periodic metric, possibly
different in each window. It has an intrinsic, strictly bunched edge.
We are given a locator for the edges, just on individual slices.

We obtain the regular edge for the actual metrics. In particular it is
intrinsic (finite past strictly pre) and tracks the model edges through
high order. We also obtain the kick.

The locator condition is convenient in both applications (station and
walk). As input it suffices to check windows centered at integer
multiples of a positive number.
-/

public section

open SmoothBranching.Ultra

structure Station (k : ℕ) (g₀ : Met) (h₀ : Sheet) : Prop where
  nice : Nice (k+3) g₀
  edge : h₀.Edge g₀ rim stop
  period : ∃ P, h₀.Periodic g₀ P
  strict : h₀.Strict g₀ 1 (k+3)

structure Frame (k : ℕ) (g : Hy Met) (τ : Hy ℝ) (g₀ : Met) (h₀ : Sheet) : Prop where
  station : Station k g₀ h₀
  tends : TendsCOn (k+3 : ℕ) uf (fun _ => shift τ g) g₀ univ

structure Persists (k : ℕ) (g : Hy Met) (guide : Hy Sheet) : Prop where
  filled : Ev (Filled k g)
  kick : ∃ d : ℝ, 0 < d ∧ Ev (Kick g (hull g) d)
  tracks {τ : Hy ℝ} {h₀ : Sheet} :
    h₀.Canonical → Sheet.Locates guide τ h₀ → Sheet.Tracks k (hull g) τ h₀

class Persistence : Prop where
  persists {k : ℕ} {g : Hy Met} {P : ℝ} (guide : Hy Sheet) :
    2 ≤ k → Ev (Nice (k+3) g) → 0 < P →
    (∀ n : Hy ℤ, ∃ g₀ h₀, Frame k g (n * P) g₀ h₀ ∧ Sheet.Locates guide (n * P) h₀) →
    Persists k g guide

lemma Station.front {k g₀ h₀} (s : Station k g₀ h₀) : h₀.Front g₀ :=
  ⟨s.edge.toValid, s.edge.face⟩

end

/-!
Internal all-windows conditions and local kick criterion.
-/

public section

open SmoothBranching.Ultra

/-- State after localized high-order persistence. -/
structure Found (k : ℕ) (g : Hy Met) (h : Hy Sheet) : Prop where
  order : 2 ≤ k
  nice : Ev (Nice (k+3) g)
  front : Ev (h.Front g)
  inside : Ev (h.InShell rim stop)
  high : Ev (h.Reg k)
  window (τ : Hy ℝ) : ∃ g₀ h₀, Frame k g τ g₀ h₀ ∧ Sheet.Tracks k h τ h₀

/-- Local kick criterion at a centered window: backward doubling
of sufficiently small gaps in bounded time. -/
class Gust : Prop where
  window {k : ℕ} {g : Hy Met} {h : Hy Sheet} {g₀ : Met} {h₀ : Sheet}
      (station : Station k g₀ h₀) :
    Ev (h.Front g) →
    TendsCOn 1 uf @g g₀ univ →
    TendsCOn 1 uf (fun _ => h.extGraph.r) h₀.extGraph.r univ →
    ∃ D : ℝ, 1 ≤ D ∧ ∀ d : Hy ℝ, Near (𝓝[>] 0) d →
      Ev (∀ ε ∈ Ioc 0 d, Doubles g h 0 D ε (d * ε))

end

/-!
Epoch coordinates and tracking for radius profiles.
-/

section
open SmoothBranching.Ultra.Extensions

open SmoothBranching.Ultra

@[expose] public def tick (P t : ℝ) : ℤ := ⌊t / P⌋

@[expose] public def phase (P t : ℝ) : ℝ := t - tick P t * P

public lemma phase_mem {P : ℝ} (hp : 0 < P) (t : ℝ) : phase P t ∈ Ico 0 P := by
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le _)), ?_⟩
  have h : t < (tick P t + 1 : ℝ) * P :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  rw [add_mul, one_mul, add_comm] at h
  exact sub_lt_iff_lt_add.mpr h

public lemma split_time {P : ℝ} (hp : 0 < P) (τ : Hy ℝ) :
    ∃ (n : Hy ℤ) (s₀ : ℝ) (s : Hy ℝ), Near (𝓝 s₀) s ∧ @τ = fun [_i : UIdx] => s + n * P := by
  obtain ⟨s₀, -, hs⟩ := isCompact_Icc.exists_near (x := phase P τ)
    (Ev.of_forall fun {_} => Ico_subset_Icc_self (phase_mem hp τ))
  exact ⟨tick P τ, s₀, phase P τ, hs, funext fun _ => (sub_add_cancel ..).symm⟩

public lemma tracks_ext {k : ℕ} {h : Hy Sheet} {τ : Hy ℝ} {h₀ : Sheet}
    (t : Sheet.Tracks k h τ h₀) :
    TendsCOn k uf (fun _ p => h.extGraph.r (p.1 + τ, p.2)) h₀.extGraph.r univ :=
  Sheet.tends_ext (hi := fun (_ : UIdx) => h.shift τ)
    (WithTop.coe_le_coe.mpr le_top) (fun _ hx => (t _ hx).fst)

end

/-!
Basic lemmas: causal travel, shifts, cuts.
-/

section

variable {g : Met} {k : ℕ} {x y : V 4} {a : ℝ} {I : Set ℝ}

public lemma Safe.slide (h : Safe g) (a : ℝ) : Safe (shift a g) :=
  ⟨h.cd.comp (contDiff_id.add contDiff_const), fun _ => h.sliced _⟩

public lemma Nice.slide (h : Nice k g) (a : ℝ) : Nice k (shift a g) :=
  ⟨h.toSafe.slide a, h.high.comp (contDiff_id.add contDiff_const)⟩

public lemma compact_box (h : IsCompact I) : IsCompact (chamber I) :=
  Geometry.isCompact_tube h

namespace Travel

public lemma cut (c : Travel g x y) (ha : a ∈ Icc (x 0) (y 0)) :
    ∃ z, z 0 = a ∧ Travel g x z ∧ Travel g z y :=
  Signal.intermediate_causal c (continuous_apply 0).continuousOn ha

public lemma slice (c : Travel g x y) (g_ok : Safe g)
    (hI : I.OrdConnected) (hx : x 0 ∈ I) (hy : y 0 ∈ I) :
    (Lor.ofSlice g).Causal (chamber I) x y := by
  have ht := regular_temporal (S := shell rim stop) fun p _ => g_ok.regular p
  have cv : (Lor.ofSlice g).CausallyConvex (shell rim stop) (chamber I) :=
    fun _ _ _ c d hx hy =>
      ⟨hI.out hx.1 hy.1 ⟨c.temporal_le ht, d.temporal_le ht⟩, c.right_mem⟩
  exact cv.causal c ⟨hx, c.left_mem⟩ ⟨hy, c.right_mem⟩

variable [Lor.PathTheory]

public lemma shift_iff :
    Travel (shift a g) x y ↔ Travel g (x + tx a 0) (y + tx a 0) :=
  Lor.causal_shift_iff fun _ => by simp [shell, sp_add]

public lemma slide (c : Travel g x y) (a : ℝ) :
    Travel (shift a g) (x - tx a 0) (y - tx a 0) := by
  simpa only [shift_iff, sub_add_cancel]

end Travel

public lemma Doubles.of_shift [Lor.PathTheory] {h : Sheet} {t D ε w : ℝ}
    (hD : Doubles (shift t g) (h.shift t) 0 D ε w) : Doubles g h t D ε w := by
  intro g' ok close x y c hx hy gap
  have c' : Close (Icc (0-D) 0) (shift t g) (shift t g') w := by
    rintro p ⟨⟨h₁, h₂⟩, hp⟩
    apply close
    constructor
    · rw [Pi.add_apply, tx_zero]
      constructor <;> linarith only [h₁, h₂]
    · simpa [sp_add]
  have r := hD _ (ok.slide t) c' _ _ (c.slide t)
    (by rw [Pi.sub_apply, tx_zero, hx]; ring)
    (by rw [Pi.sub_apply, tx_zero, hy, sub_self])
  rw [Sheet.shift_gap] at r
  simpa using r (by simpa)

end

/-!
## Neighborhood of a strict periodic metric

The input to this application of persistence is an actual or
echo chamber metric, in both cases controlled uniformly on
all windows by a common periodic model. The horizon, obtained
as intrinsic edge (see persistence), comes with control in
turn uniform in these inputs.

This file gives the interface `Packing`. We fix constants and
a good set of inputs; relative continuity will follow **without**
needing uniform-on-all-windows convergence between inputs.
-/

section

open scoped NNReal

@[expose] public section

structure Model (k : ℕ) (P : ℝ) (base : Met) : Prop where
  order : 2 ≤ k
  station : Station k base (hull base)
  period : (hull base).Periodic base P
  high : (hull base).Reg k

/-- Filter on indices and moving epochs. -/
abbrev plus {ι : Type} (l : Filter ι) : Filter (ι × ℤ) := comap Prod.fst l

/-- Input convergence to a model, uniform over all epochs. -/
structure Comes (k : ℕ) (P : ℝ) (base : Met) {ι : Type}
    (l : Filter ι) (g : ι → Met) : Prop where
  nice : ∀ᶠ i in l, Nice (k+3) (g i)
  tends : TendsCOn (k+3 : ℕ) (plus l) (fun i => shift (i.2 * P) (g i.1)) base univ

structure Constants where
  C : ℝ≥0
  d : ℝ
  pos : 0 < d

def Apart (g g' : Met) (a : ℝ) : Prop :=
  ∀ t x, rad x = 1 → dist ((lip g).r (t,x)) ((lip g').r (t,x)) ≤ a

/-- Good inputs, for shared constants. -/
structure Good (k : ℕ) (base : Met) (b : Constants) (g : Met) : Prop
    extends Filled k g where
  kick : Kick g (hull g) b.d
  near : Apart g base (b.d/2)
  bound (y) : jnorm k (lip g).r y ≤ b.C

/-- Output convergence on moving epochs; also record uniform
zeroth order comparison unshifted. -/
structure Tracks (k : ℕ) (P : ℝ) (base : Met) {ι : Type}
    (l : Filter ι) (g : ι → Met) : Prop where
  tends : TendsCOn k (plus l)
    (fun i q => (lip (g i.1)).r (q.1 + i.2 * P, q.2)) (lip base).r univ
  close {a : ℝ} : 0 < a → ∀ᶠ i in l, Apart (g i) base a

def Suitable (k : ℕ) (P : ℝ) (base : Met) (b : Constants) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {g : ι → Met}, Comes k P base l g →
    (∀ᶠ i in l, Good k base b (g i)) ∧ Tracks k P base l g

class Packing : Prop where
  suitable {k : ℕ} {P : ℝ} {base : Met} :
    Model k P base → ∃ b, Suitable k P base b

variable {k : ℕ} {P : ℝ} {base g g' : Met} {b : Constants}

lemma Model.cd (m : Model k P base) : ContDiff ℝ k (lip base).r :=
  m.high.cd_ext (WithTop.coe_le_coe.mpr le_top)

def Model.params [Packing] (m : Model k P base) : Constants := (Packing.suitable m).choose

lemma Model.suitable [Packing] (m : Model k P base) : Suitable k P base m.params :=
  (Packing.suitable m).choose_spec

lemma Good.apart (ok : Good k base b g) (ok' : Good k base b g') : Apart g g' b.d :=
  fun t x hx => (dist_triangle_right _ _ _).trans
    ((add_le_add (ok.near t x hx) (ok'.near t x hx)).trans_eq (add_halves _))

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord
