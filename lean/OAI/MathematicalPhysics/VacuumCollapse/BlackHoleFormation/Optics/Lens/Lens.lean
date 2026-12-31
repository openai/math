module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere

/-!
# The optical lens

Input interface for abstract crease birth (Paper VI). The target sphere is the
sky. A winner is a point on the source sphere (edge) giving a first arrival in the
target direction. Near winners we transport the wavefront from the edge; each
point sends a ray that hits at most one target.

We separate:
* the elementary lens data/state (`Lens`, `Lens.Sound`) and convergence,
* the signatures of interest: unique first arrivals; regular first arrivals;
  and a slope-gap test used for area divergence,
* the special hypotheses on "fine" template families, for the genericity proof (in
  `Lens/Fine.lean`),
* theorems (in `Lens/API.lean`).

The time field is allowed to use either a Bondi frame or another time label.
Unlike the slopes (target-chart covectors), it is a scalar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

open SmoothBranching

/-- Total fields, used only on or near winners. In particular, we don't
assume all normals hit. -/
structure Lens where
  wins : sph 2 → sph 2 → Prop -- target, source
  hit : sph 2 → sph 2
  time : sph 2 → ℝ
  slope : Bool → sph 2 → V 2 -- face chart, source

namespace Lens

variable (L : Lens)

/-- Chart expressions for endpoint angle, time, slopes. -/
def X (s t : Bool) (x : V 2) : V 2 :=
  sph.stereo t (L.hit ((sph.stereo s).symm x))

def T (s : Bool) (x : V 2) : ℝ :=
  L.time ((sph.stereo s).symm x)

def P (s t : Bool) (x : V 2) : V 2 :=
  L.slope t ((sph.stereo s).symm x)

/-- A winner, expressed in charts. -/
def Winner (s t : Bool) (x : V 2) : Prop :=
  let z := (sph.stereo s).symm x
  ∃ y ∈ (sph.stereo t).source, L.wins y z

/-- Uniqueness. -/
def Single : Prop := ∀ y, Set.Subsingleton (Set.ofPred (L.wins y))

/-- Winner source with nonsingular angle derivative. -/
def Regular (y z : sph 2) : Prop :=
  ∃ s t : Bool, z ∈ (sph.stereo s).source ∧ y ∈ (sph.stereo t).source ∧
    Function.Injective (fderiv ℝ (L.X s t) (sph.stereo s z))

/-- Unique and regular winners. -/
def Clear : Prop := L.Single ∧ ∀ y z, L.wins y z → L.Regular y z

/-- There's a tie at some target with a gap in the slopes after a linear projection.
This is a finite-radius, robust test. -/
def Gap : Prop :=
  ∃ t y, y ∈ (sph.stereo t).source ∧ ∃ v : V 2, ∃ l r : ℝ, l < r ∧
    (∃ z, L.wins y z ∧ L.slope t z ⬝ᵥ v ≤ l) ∧
    (∃ z, L.wins y z ∧ r ≤ L.slope t z ⬝ᵥ v) ∧
    (∀ z, L.wins y z → L.slope t z ⬝ᵥ v ∉ Ioo l r)

/-- Basic convergence: graph of winners does not grow in the limit, and hit and
slope are controlled near winners.

Cubic order on X is used at birth for positive second derivatives of a signed Jacobian.
Only value convergence is needed on P. The higher-order use of P (partial Legendre
transforms) is in the analysis of the *template*. -/
structure Near {ι : Type*} (l : Filter ι) (F : ι → Lens) (L : Lens) : Prop where
  closed : ∀ y z, ¬ L.wins y z →
    ∀ᶠ w in l ×ˢ 𝓝 (y,z), ¬ (F w.1).wins w.2.1 w.2.2
  hit : ∀ y z, L.wins y z →
    Tendsto (fun w => (F w.1).hit w.2) (l ×ˢ 𝓝 z) (𝓝 (L.hit z))
  X : ∀ s t x, L.Winner s t x →
    TendsCAt 3 l (fun i => (F i).X s t) (L.X s t) x
  slope : ∀ t y z, y ∈ (sph.stereo t).source → L.wins y z →
    Tendsto (fun w => (F w.1).slope t w.2) (l ×ˢ 𝓝 z) (𝓝 (L.slope t z))

/-- Basic single-instance assumptions. The constant-net convergence
goal is just: closed graph for winners, hit angles C³ and slope continuous. -/
structure Sound : Prop where
  exists_win : ∀ y, ∃ z, L.wins y z
  hit : ∀ y z, L.wins y z → L.hit z = y
  distinct : ∀ t y, y ∈ (sph.stereo t).source → InjOn (L.slope t) (Set.ofPred (L.wins y))
  support : ∀ t (x : V 2), ∃ C : ℝ, ∀ᶠ ab in 𝓝 (x,x), ∀ z z',
    L.wins ((sph.stereo t).symm ab.1) z → L.wins ((sph.stereo t).symm ab.2) z' →
      L.time z' ≤ L.time z + L.slope t z ⬝ᵥ (ab.2 - ab.1) + C * ‖ab.2 - ab.1‖ ^ 2
  near : Near (pure ()) (fun _ => L) L

lemma Near.reindex {ι κ : Type*} {l : Filter ι} {m : Filter κ} {L : Lens} {F : ι → Lens}
    {f : κ → ι} (h : Near l F L) (hf : Tendsto f m l) :
    Near m (fun i => F (f i)) L where
  closed _ _ hn := (hf.prodMap tendsto_id).eventually (h.closed _ _ hn)
  hit _ _ hw := (h.hit _ _ hw).comp (hf.prodMap tendsto_id)
  X _ _ _ hw := (h.X _ _ _ hw).reindex hf
  slope _ _ _ hy hw := (h.slope _ _ _ hy hw).comp (hf.prodMap tendsto_id)

end Lens
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
