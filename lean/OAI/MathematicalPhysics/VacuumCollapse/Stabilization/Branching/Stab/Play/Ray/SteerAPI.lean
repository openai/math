module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.PulseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray

open scoped Names

open_stabilization_methods

/-!
# Steering ordinary jets

See V.H4, Hh3.1, Hj5.2, and V.M6.

Realize slot and wave specifications in smooth jets at a tuned station.
The wave specification is local along the ray; the variation field
itself may be taken smooth globally. The statement also deals with
Jordan lifting in jets: given a defect of the period condition, repair
to a formal solution, including the linearized constraints.

## Lower jets

The coefficients on which we linearize need not be smooth at the ray.
The jets we steer are obtained by smooth extension **from below** in
a wedge, without the explicit cusp. To identify these jets across
different extensions or choices of wedge it is enough to use agreement
as germs along the negative longitudinal axis.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open Branching.Wedge SmoothBranching.Wedge Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances

variable {θ : Turf}

local notation "F" => Ground (Ten ℝ)
local notation "Q" => ℝ → Slots θ

def axis (τ : Take θ) (t d : ℝ) : V 4 :=
  Frame.chart τ.frame (tx t (tx d 0))

section
variable {E : Type*}

/-- Germ agreement along the negative axis. -/
def Below (τ : Take θ) (f g : V 4 → E) : Prop :=
  ∀ t, ∀ᶠ d in 𝓝[<] (0 : ℝ), f =ᶠ[𝓝 (axis τ t d)] g

variable {τ : Take θ} {f g h : V 4 → E}

@[refl]
lemma Below.refl (τ : Take θ) (f : V 4 → E) : Below τ f f :=
  fun _ => .of_forall fun _ => .rfl

lemma Below.symm (e : Below τ f g) : Below τ g f :=
  fun t => (e t).mono fun _ h => h.symm

lemma Below.trans (e : Below τ f g) (e' : Below τ g h) : Below τ f h :=
  fun t => (e t).mp <| (e' t).mono fun _ h' h => h.trans h'

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def LowFlat (τ : Take θ) (f : V 4 → E) : Prop :=
  ∃ g : V 4 → E, (∀ t, ContDiffAt ℝ ∞ g (τ.tip.tip t)) ∧ Below τ f g ∧ Flat τ.tip g

end

/-! ## Conditions -/

structure Soft (u : F) : Prop where
  smooth : ContDiff ℝ ∞ u.uncurry
  per : u.Per univ
  fits : Ha.shopI.FitsOn univ u

def Heavy (τ : Take θ) (z : ℂ) : Prop :=
  Real.exp (-(θ.α ^ 7) * τ.rates.κ * τ.P) ≤ ‖z‖

def ClearC (τ : Take θ) (g : Song θ) : Prop :=
  ∀ t, EqOn (τ.scene.dC τ.u g.u t) 0 Ha.ki

section

variable [Cusp.Engine] [Gear.Climate] [Tracks]

structure Seal (τ : Take θ) : Prop where
  ready : τ.Ready
  circle : τ.Circle
  pool (p : Page) (hp : Page.Built θ p) :
    ∃ (s : Show θ) (M : Mold), Vocal s τ M ∧ Clears τ.rates M.lo p

structure Strong (τ : Take θ) : Prop extends Seal τ where
  constraint : ∀ t, EqOn (τ.scene.C τ.u t) 0 Ha.ki
  clear (g : Song θ) :
    τ.Plays g → Song.shift τ.P 1 g = g → g.force = 0 →
    Page.Built θ (g.tape 0) → ClearC τ g

def Steers (τ : Take θ) : Prop :=
  ∀ {z : ℂ}, Heavy τ z →
    ∀ {f : Cx F} {e : Cx Q},
      (∀ w, ContDiff ℝ ∞ (f w).uncurry) → f.Twist τ.P z →
      (∀ w, ContDiff ℝ ∞ (e w)) → e.Twist τ.P z →
      ∃ (h : Cx F) (q : Cx Q),
        (∀ w, Soft (h w)) ∧ h.Twist τ.P z ∧
        (∀ w, ContDiff ℝ ∞ (q w)) ∧ q.Twist τ.P z ∧
        (∀ w t, HasDerivAt (q w) (τ.tip.dfield (0, 0, h w, q w) t + e w t) t) ∧
        (∀ (l : V 4 → LC SymIx ℝ),
          (∀ t, ContDiffAt ℝ ∞ l (τ.tip.tip t)) →
          Below τ l (τ.scene.lc τ.u).uncurry →
          ∀ w, Flat τ.tip (fun x => (l x).resid (j2 (h w).uncurry x) - (f w).uncurry x))

def Repairs (τ : Take θ) : Prop :=
  ∀ {z : ℂ}, Heavy τ z →
    ∀ {h : Cx F} {q : Cx Q} {b : Cx (Song θ)},
      (∀ w, ContDiff ℝ ∞ (h w).uncurry) →
      (∀ w, ContDiff ℝ ∞ (q w)) →
      (∀ w, τ.Plays (b w) ∧ (b w).drive = 0 ∧ ClearC τ (b w)) →
      (∀ w, Below τ (Ground.uncurry (defect τ.P z h w)) (b w).u.uncurry) →
      (∀ w, defect τ.P z q w = (b w).slots) →
      ∃ (v : Cx F) (p : Cx Q),
        (∀ w, Soft (v w)) ∧ v.Twist τ.P z ∧
        (∀ w, ContDiff ℝ ∞ (p w)) ∧ p.Twist τ.P z ∧
        ∀ w,
          τ.tip.DLaw (0, 0, h w + v w, q w + p w) univ ∧
          LowFlat τ (op τ.tip (h w + v w).uncurry) ∧
          LowFlat τ (cons τ.tip (h w + v w).uncurry)

end

/-! ## Locality at ordinary stations -/

structure Tips (τ : Take θ) (x : V 4) : Prop where
  chamber : sp x ∈ Ha.ki
  good : Reduced.Good (τ.u.uncurry x)
  env : (τ.scene.env τ.u).uncurry x = τ.tip.env x
  lc : (τ.scene.lc τ.u).uncurry x = τ.tip.lc x
  wave : Reduced.form.resid (τ.tip.env x, j2 τ.u.uncurry x) = 0
  constraint : (τ.scene.C τ.u).uncurry x = τ.tip.constraint x
  dF (v : F) : (τ.dF v).uncurry x = op τ.tip v.uncurry x
  dC (v : F) : (τ.scene.dC τ.u v).uncurry x = cons τ.tip v.uncurry x

structure Interior [Cusp.Engine] (τ : Take θ) : Prop where
  tips (t : ℝ) : ∀ᶠ x in 𝓝 (τ.tip.tip t), Tips τ x
  axis_tendsto (t : ℝ) :
    Tendsto (axis τ t) (𝓝[<] 0) (𝓝 (τ.tip.tip t))
  lower (S : Sector) (h : S.Valid) (t : ℝ) (ht : t ∈ S.time) :
    ∀ᶠ d in 𝓝[<] (0 : ℝ), Frame.chart τ.frame '' S.lower ∈ 𝓝 (axis τ t d)
  dfield {u v : F} (hu : u.Class (θ.xt / 100) univ) (hv : v.Class (θ.xt / 100) univ)
      (e : Below τ u.uncurry v.uncurry) (q : Q) (r : Frame.Rates) :
    τ.tip.dfield (r, 0, u, q) = τ.tip.dfield (r, 0, v, q)
  dplay {u v : F} (hu : u.Class (θ.xt / 100) univ) (hv : v.Class (θ.xt / 100) univ)
      (e : Below τ u.uncurry v.uncurry) (q : Q) (r : Frame.Rates) :
    τ.tip.dplay (r, 0, u, q) τ.cut τ.P (fun _ => τ.tape) 0 =
    τ.tip.dplay (r, 0, v, q) τ.cut τ.P (fun _ => τ.tape) 0

namespace Interior

variable [Cusp.Engine] {τ : Take θ} (hi : Interior τ)
include hi

variable {E : Type*} {f g : V 4 → E}

lemma below (h : ∀ t, f =ᶠ[𝓝 (τ.tip.tip t)] g) : Below τ f g :=
  fun t => (hi.axis_tendsto t).eventually ((h t).eventually_nhds)

lemma below_of_lower {S : Sector} (hs : S.Valid) (ht : S.time = univ)
    (h : ∀ t, f =ᶠ[𝓝[Frame.chart τ.frame '' S.lower] (τ.tip.tip t)] g) :
    Below τ f g := by
  intro t
  have hg : ∀ᶠ x in 𝓝 (τ.tip.tip t), x ∈ Frame.chart τ.frame '' S.lower → f x = g x :=
    eventually_nhdsWithin_iff.mp (h t)
  filter_upwards [(hi.axis_tendsto t).eventually hg.eventually_nhds,
    hi.lower S hs t (ht ▸ trivial)] with _ hd he
  exact (eventually_mem_set.mpr he).mp hd

lemma frequently (h : Below τ f g) (t : ℝ) :
    ∃ᶠ x in 𝓝 (τ.tip.tip t), f =ᶠ[𝓝 x] g :=
  (hi.axis_tendsto t).frequently (h t).frequently

end Interior

/-! ## Contract -/

class SteerAPI [Cusp.Engine] [Gear.Climate] [Tracks] : Prop where
  interior {θ : Turf} {τ : Take θ} : τ.On → τ.k = 0 → Interior τ
  wave {θ : Turf} {τ : Take θ} : Seal τ → Steers τ
  repair {θ : Turf} {τ : Take θ} : Strong τ → Repairs τ

theorem sealed [Cusp.Engine] [Gear.Climate] [Tracks] [Stage] [Wedge.StageAPI]
    {e : Cal.Env} {laser : Bool} {s : Show e.θ} (hr : Rendered e laser s)
    (hd : s.Ready) (hc : s.Circle) :
    Seal s.toTake := by
  obtain ⟨hi, hhi⟩ := (Wedge.StageAPI.exists_vocal hr).exists
  have hw : s.rates.Weights := by
    obtain ⟨_, he⟩ := hhi.exists
    obtain ⟨_, h, _⟩ := he 1 one_pos
    exact h.base_on.aligned.valid.weights
  refine ⟨hd, hc, fun p hp => ?_⟩
  obtain ⟨r, hr, hb⟩ := hp.exists_box
  obtain ⟨_, he, ha⟩ := (hhi.and (clears_eventually hr hw)).exists
  obtain ⟨_, h, _, rfl, _⟩ := he 1 one_pos
  exact ⟨_, _, h, ha.self_of_nhds p hb⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray
