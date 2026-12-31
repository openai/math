module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClearDynamics
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Tangent
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules

/-!
# Momentum column calculus

Through various joins of Euler pieces we will carry a compact impulse.
`Bar` is the exact law we certify, in labels. Physical quantities follow
from `Bar`, in particular a global momentum equation in terms of any
physical velocity agreeing with the given motion at the positions.

We then **produce** these columns from K (analytic Euler) variations.
See the section below, culminating in `rod`.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ChamberPackets.Cast

open Analysis.AsymptoticField Set MovingDomain Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section Bar

@[expose] public section

abbrev Stage := 𝓡 × AsymptoticVector3
abbrev Vec := Stage → AsymptoticVector3
abbrev Field := AsymptoticVector3 → AsymptoticVector3

section Snapshot
variable {T : Set 𝓡} {U : Set AsymptoticVector3} {Y : Vec} {t : 𝓡} {x : AsymptoticVector3}

/-- Eulerian velocity on the image. -/
def snapshot (U : Set AsymptoticVector3) (Y : Vec) (t : 𝓡) :=
  MovingDomain.put U (MovingDomain.freeze Y t) (MovingDomain.freeze (MovingDomain.dot Y) t)

theorem snapshot_apply (m : MovingDomain.Move (T ×ˢ U) Y) (ht : t ∈ T) (hx : x ∈ U) :
    snapshot U Y t (Y (t, x)) = MovingDomain.dot Y (t, x) := by
  have g := m.slice t
  rw [MovingDomain.fibre_prod_of_mem ht] at g
  exact g.put_apply hx

theorem snapshot_jac (m : MovingDomain.Move (T ×ˢ U) Y) (ht : t ∈ T)
    {v : AsymptoticVector3 → AsymptoticVector3}
      (hv : ∀ a ∈ U, MovingDomain.dot Y (t, a) = v (Y (t, a))) (hx : x ∈ U) :
    jacobianWithin univ v (Y (t, x)) = MovingDomain.strainY Y (t, x) := by
  have g := m.slice t
  have r := m.reg_dot.freeze t
  rw [MovingDomain.fibre_prod_of_mem ht] at g r
  have e : v =ᶠ[𝓝 (Y (t, x))] snapshot U Y t := by
    filter_upwards [g.opImage.isOpen.mem_nhds ⟨x, hx, rfl⟩]
    rintro _ ⟨b, hb, rfl⟩
    exact (hv b hb).symm.trans (snapshot_apply m ht hb).symm
  exact (jacobianWithin_congr e).trans (g.jacobianWithin_put_image r hx)

end Snapshot

/-- Physical impulse $π=Y_* k$. -/
def impulse (Ω : Set AsymptoticVector3) (Y k : Vec) (q : Stage) : AsymptoticVector3 :=
  MovingDomain.put Ω (MovingDomain.freeze Y q.1)
    (MovingDomain.freeze (MovingDomain.worldForm Y k) q.1) q.2

/-- Self-induced velocity. -/
def beam (Ω : Set AsymptoticVector3) (Y k : Vec) (q : Stage) : AsymptoticVector3 :=
  NearlyInternal.cLeray (MovingDomain.freeze (impulse Ω Y k) q.1) q.2

/-- The setting for an impulse (`A` marks a smaller set of labels). -/
structure Carrier (U : Set 𝓡) (Ω A : Set AsymptoticVector3) (Y k : Vec) : Prop where
  op : OpenRep U
  space : OpenRep Ω
  inset : MovingDomain.Inset Ω A
  move : MovingDomain.Move (U ×ˢ Ω) Y
  reg : RegularOn k (U ×ˢ Ω)
  inside : MovingDomain.Inside (U ×ˢ Ω) (U ×ˢ A) k

/-- Momentum law, with curl flux η on labels; $h$ gives the incident. -/
structure Bar (U : Set 𝓡) (Ω A : Set AsymptoticVector3) (η : Field) (Y k h : Vec) : Prop
    extends Carrier U Ω A Y k where
  support : MovingDomain.Inside Ω A η
  law (p) : p ∈ U ×ˢ Ω →
    MovingDomain.dot k p =
      ((MovingDomain.frame Y p)⁻¹ *ᵥ (beam Ω Y k + h) (MovingDomain.along Y p)) ⨯₃ η p.2

end

variable {U V : Set 𝓡} {Ω A : Set AsymptoticVector3} {Y Z k m h : Vec} {p q : Stage}
variable {t : 𝓡} {η : Field}

namespace Carrier

variable (c : Carrier U Ω A Y k)
include c

public lemma place (ht : t ∈ U) : MovingDomain.Place Ω (MovingDomain.freeze Y t) :=
  MovingDomain.fibre_prod_of_mem ht Ω ▸ c.move.place t

public lemma sent_inside : MovingDomain.Inside (U ×ˢ Ω) (U ×ˢ A) (MovingDomain.worldForm Y k) :=
  fun _ hp hn => c.inside hp (fun e => hn (by rw [MovingDomain.worldForm, e, Matrix.mulVec_zero]))

public lemma impulse_apply (hp : p ∈ U ×ˢ Ω) :
    impulse Ω Y k (MovingDomain.along Y p) = MovingDomain.worldForm Y k p :=
  (c.place hp.1).put_apply hp.2

public lemma read (hp : p ∈ U ×ˢ Ω) :
    (MovingDomain.frame Y p)ᵀ *ᵥ impulse Ω Y k (MovingDomain.along Y p) = k p := by
  rw [c.impulse_apply hp]
  exact c.move.oneForm_worldForm hp k

public lemma sent_inside_freeze (ht : t ∈ U) : MovingDomain.Inside Ω A
    (MovingDomain.freeze (MovingDomain.worldForm Y k) t) :=
  fun x hx hn => (c.sent_inside (p := (t, x)) ⟨ht, hx⟩ hn).2

public lemma locate {y : AsymptoticVector3} (ht : t ∈ U) (hy : impulse Ω Y k (t, y) ≠ 0) :
    y ∈ MovingDomain.freeze Y t '' A :=
  (c.place ht).inside_put (c.sent_inside_freeze ht) (mem_univ _) hy

lemma inlage : MovingDomain.Inlage U (U ×ˢ Ω) (U ×ˢ A) :=
  .prod c.op c.space c.inset

omit c in
lemma via : EqOn (impulse Ω Y k)
    (MovingDomain.put2 (U ×ˢ Ω) Y (MovingDomain.worldForm Y k)) (U ×ˢ univ) :=
  fun _ hp => by rw [MovingDomain.put2, impulse, MovingDomain.fibre_prod_of_mem hp.1]

public lemma reg_impulse : RegularOn (impulse Ω Y k) (U ×ˢ univ) :=
  (c.move.reg_put c.inlage (c.move.reg_worldForm c.reg) c.sent_inside).congr via

lemma outside (ht : q.1 ∈ U) (hx : q.2 ∉ MovingDomain.freeze Y q.1 '' Ω) :
    impulse Ω Y k =ᶠ[𝓝 q] fun _ => 0 := by
  refine (via.eventuallyEq_of_mem
    ((c.op.isOpen.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).trans
    (c.move.eventually_put_off c.inlage c.sent_inside ht ?_)
  rintro ⟨p, hp, rfl⟩
  exact hx ⟨_, hp.2, rfl⟩

lemma regularAt_impulse (ht : q.1 ∈ U) : RegularAt (impulse Ω Y k) q :=
  c.reg_impulse.regAt ((c.op.isOpen.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)

variable {u : Field}

/-- Material derivative of physical impulse, reduced to the label derivative. -/
lemma material (hp : p ∈ U ×ˢ Ω)
    (hu : ∀ x ∈ Ω, u (Y (p.1, x)) = MovingDomain.dot Y (p.1, x)) :
    let π := impulse Ω Y k
    (MovingDomain.frame Y p)ᵀ *ᵥ
      (MovingDomain.dot π (MovingDomain.along Y p) +
        MovingDomain.frame π (MovingDomain.along Y p) *ᵥ u (Y p) +
        (jacobianWithin univ u (Y p))ᵀ *ᵥ π (MovingDomain.along Y p)) =
    MovingDomain.dot k p := by
  intro π
  have e : u (Y p) = MovingDomain.dot Y p := hu _ hp.2
  have y := c.move.regAt hp
  have i : RegularAt π (MovingDomain.along Y p) := c.regularAt_impulse hp.1
  have w : RegularAt (fun q => π (MovingDomain.along Y q)) p := i.comp y.along
  have ev : MovingDomain.oneForm Y (fun q => π (MovingDomain.along Y q)) =ᶠ[𝓝 p] k :=
    mem_of_superset (c.move.nhds hp) (fun _ hq => c.read hq)
  have jac : jacobianWithin univ u (Y p) = MovingDomain.strainY Y p :=
    snapshot_jac c.move hp.1 (fun x hx => (hu x hx).symm) hp.2
  rw [e, ← MovingDomain.dot_comp i y, jac, ← MovingDomain.dot_congr ev]
  exact (c.move.dot_oneForm_haul w hp).symm

end Carrier

/-- Global momentum equation. Velocity, curl, total variation velocity only
enter at one time. Velocity need only agree at placement points, no conditions
even on regularity elsewhere. -/
public theorem Bar.eqn (b : Bar U Ω A η Y k h) (ht : t ∈ U)
    {u v ω : Field}
    (hu : ∀ x ∈ Ω, u (Y (t, x)) = MovingDomain.dot Y (t, x))
    (hw : ∀ x ∈ Ω, ω (Y (t, x)) = MovingDomain.frame Y (t, x) *ᵥ η x)
    (hs : Function.support ω ⊆ MovingDomain.freeze Y t '' Ω)
    (hv : ∀ x ∈ A, v (Y (t, x)) = beam Ω Y k (t, Y (t, x)) + h (t, Y (t, x)))
    (y : AsymptoticVector3) :
    let π := impulse Ω Y k
    dirDerivWithin univ 1 (fun s => π (s, y)) t +
      dirDerivWithin univ (u y) (MovingDomain.freeze π t) y +
      (jacobianWithin univ u y)ᵀ *ᵥ π (t, y) = v y ⨯₃ ω y := by
  intro π
  have e : dirDerivWithin univ 1 (fun s => π (s, y)) t = MovingDomain.dot π (t, y) :=
    (b.regularAt_impulse (q := (t, y)) ht).cds_left [1]
  rw [e, ← jacobianWithin_mulVec]
  change MovingDomain.dot π (t, y) + MovingDomain.frame π (t, y) *ᵥ _ + _ = _
  by_cases hy : y ∈ MovingDomain.freeze Y t '' Ω
  · obtain ⟨x, hx, rfl⟩ := hy
    have hp : (t, x) ∈ U ×ˢ Ω := ⟨ht, hx⟩
    change _ = v (Y (t, x)) ⨯₃ ω (Y (t, x))
    apply Matrix.mulVec_injective_of_isUnit (A := (MovingDomain.frame Y (t, x))ᵀ)
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, b.move.vol _ hp]
      exact isUnit_one
    refine (b.material hp hu).trans ?_
    rw [hw x hx, VorticityClearance.Dynamics.cross_pull (b.move.vol _ hp), b.law _ hp]
    dsimp only
    by_cases hn : η x = 0
    · rw [hn, map_zero, map_zero]
    rw [hv x (b.support hx hn)]
    rfl
  · have hz : ω y = 0 := not_not.mp fun e => hy (hs e)
    have ev : π =ᶠ[𝓝 (t, y)] fun _ => 0 := b.outside ht hy
    have ez : MovingDomain.frame π (t, y) = 0 :=
      (MovingDomain.frame_congr ev).trans (MovingDomain.jacobianWithin_const _)
    rw [hz, map_zero, ev.eq_of_nhds, Matrix.mulVec_zero, add_zero, ez,
      Matrix.zero_mulVec, add_zero, MovingDomain.dot_congr ev]
    exact dirDerivWithin_const ..

/-- Transport a model; agreement of placements needed only on the active set. -/
public theorem Bar.patch (b : Bar U Ω A η Y k h) (ha : OpenRep A)
    (hv : OpenRep V) (sub : V ⊆ U)
    (move : MovingDomain.Move (V ×ˢ Ω) Z)
    (hy : EqOn Z Y (V ×ˢ A))
    (hk : EqOn m k (V ×ˢ Ω)) :
    Bar V Ω A η Z m h ∧
      ∀ t ∈ V, MovingDomain.freeze (impulse Ω Z m) t = MovingDomain.freeze (impulse Ω Y k) t := by
  have d : Carrier V Ω A Z m := {
    op := hv
    space := b.space
    inset := b.inset
    move := move
    reg := (b.reg.mono (prod_mono sub Subset.rfl)).congr hk
    inside := by
      intro p hp hn
      rw [hk hp] at hn
      exact ⟨hp.1, (b.inside ⟨sub hp.1, hp.2⟩ hn).2⟩ }
  have frame_eq : EqOn (MovingDomain.frame Z) (MovingDomain.frame Y) (V ×ˢ A) := fun _ hx =>
    MovingDomain.frame_congr (hy.eventuallyEq_of_mem ((hv.prod ha).isOpen.mem_nhds hx))
  have impulse_eq t (ht : t ∈ V) : MovingDomain.freeze
    (impulse Ω Z m) t = MovingDomain.freeze (impulse Ω Y k) t := by
    have g := b.place (sub ht)
    refine ((d.place ht).put_restrict ha d.inset.sub (d.sent_inside_freeze ht)).symm.trans
      (Eq.trans ?_ (g.put_restrict ha b.inset.sub (b.sent_inside_freeze (sub ht))))
    apply (g.mono ha b.inset.sub).put_congr (fun _ hx => hy ⟨ht, hx⟩)
    intro x hx
    dsimp only [MovingDomain.freeze, MovingDomain.worldForm]
    rw [frame_eq ⟨ht, hx⟩, hk ⟨ht, d.inset.sub hx⟩]
  refine ⟨⟨d, b.support, fun p hp => ?_⟩, impulse_eq⟩
  rw [MovingDomain.dot_congr (hk.eventuallyEq_of_mem (move.nhds hp)), b.law p ⟨sub hp.1, hp.2⟩]
  by_cases hz : η p.2 = 0
  · rw [hz, map_zero, map_zero]
  have ea : p ∈ V ×ˢ A := ⟨hp.1, b.support hp.2 hz⟩
  have ey : MovingDomain.along Z p =
    MovingDomain.along Y p := by rw [MovingDomain.along, MovingDomain.along, hy ea]
  have eb : beam Ω Z m (MovingDomain.along Y p) = beam Ω Y k (MovingDomain.along Y p) :=
    congrArg (NearlyInternal.cLeray · (Y p)) (impulse_eq p.1 hp.1)
  rw [ey, Pi.add_apply, Pi.add_apply, eb, frame_eq ea]

public theorem Bar.cover {ι : Type} [Countable ι] [Nonempty ι] (W : ι → Set 𝓡)
    (op : OpenRep U) (move : MovingDomain.Move (U ×ˢ Ω) Y)
    (cov : U ⊆ ⋃ i, W i)
    (patch : ∀ i, Bar (W i) Ω A η Y k h) :
    Bar U Ω A η Y k h := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact {
    op := op
    space := (patch i).space
    inset := (patch i).inset
    move := move
    reg := (regularOn_iUnion (fun j => (patch j).move.op) (fun j => (patch j).reg)).mono
      (by rw [← iUnion_prod_const]; exact prod_mono cov Subset.rfl)
    inside := by
      intro p hp hn
      obtain ⟨j, hj⟩ := mem_iUnion.mp (cov hp.1)
      exact ⟨hp.1, ((patch j).inside ⟨hj, hp.2⟩ hn).2⟩
    support := (patch i).support
    law := by
      intro p hp
      obtain ⟨j, hj⟩ := mem_iUnion.mp (cov hp.1)
      exact (patch j).law p ⟨hj, hp.2⟩ }

end Bar

/-!
## Casting momentum from K variations, on one piece

Take an analytic family of launched runs. Its velocity variation
$v = \dot{δY} - \dot F F^{-1} δY$
gives a particularly simple momentum. No integrations or choices
of gauges are needed: it is

$$ k = ψ\, dz + (F^{-1} δY) × η, $$

where $ψ$ is the launch variation and $η$ is the base label curl.
In fact, its time derivative is exactly
$(F^{-1} v) × η$. This means that the linearized momentum equation of
the engine shows $k$ and the one-form $F^t v$ have the same curl:
to see this, compare their time derivatives and then use anchor and
launch. Therefore the variation of the ambient self field also has
an exact formula: push $k$, then take its Leray projection.
See `PressureFeedback.ClearDynamics` which gives this computation in physical components
(equivalently: the pushed momentum is the `rub`).
-/

open Motor SupplementaryPaths VorticityClearance VorticityClearance.Dynamics

@[expose] public section

/-- Construction, from launch potential letter ψ and displacement D. -/
def spool (ψ : AsymptoticVector3 → 𝓡) (η : Field) (Y D : Vec) (p : Stage) : AsymptoticVector3 :=
  dz ψ p.2 + ((MovingDomain.frame Y p)⁻¹ *ᵥ D p) ⨯₃ η p.2

/-- Casting result on one analytic piece. -/
structure Spun (U : Set 𝓡) (Ω A : Set AsymptoticVector3) (τ : 𝓡) (ψ : AsymptoticVector3 → 𝓡)
    (η : Field) (Y D h : Vec) : Prop where
  bar : Bar U Ω A η Y (spool ψ η Y D) h
  start : EqOn (MovingDomain.freeze (spool ψ η Y D) τ) (dz ψ) Ω
  beam (p) : p ∈ U ×ˢ Ω →
    beam Ω Y (spool ψ η Y D) (MovingDomain.along Y p) = stir Y D p - h (MovingDomain.along Y p)

/-- After engine linearization. -/
structure Extract (U : Set 𝓡) (Ω K : Set AsymptoticVector3) (τ : 𝓡) (ψ : AsymptoticVector3 → 𝓡)
    (η : Field) (Y D h v : Vec) : Prop where
  op : OpenRep U
  space : OpenRep Ω
  conn : U.OrdConnected
  start : τ ∈ U
  reg : RegularOn D (U ×ˢ Ω)
  quiet : EqOn (MovingDomain.dot (ω Y)) 0 (U ×ˢ Ω)
  spin (p) : p ∈ U ×ˢ Ω → MovingDomain.swirl Y (MovingDomain.dot Y) p = η p.2
  delta : MovingDomain.Delta (U ×ˢ Ω) (U ×ˢ K) Y v (h ∘ MovingDomain.along Y) (fun _ => 0)
  velocity (p) : p ∈ U ×ˢ Ω → v p = stir Y D p
  anchor (x) : x ∈ Ω → D (τ, x) = 0
  launch : MovingDomain.Launch Ω (MovingDomain.freeze Y τ) (MovingDomain.freeze v τ) (dz ψ)

end

section Rod

variable {U : Set 𝓡} {Ω K A : Set AsymptoticVector3} {τ : 𝓡} {ψ : AsymptoticVector3 → 𝓡}
variable {η : Field} {Y D h v : Vec} {p : Stage}

namespace Extract

variable (e : Extract U Ω K τ ψ η Y D h v)

local notation "S" => SProd.sprod U Ω
local notation "n" => rub Y D (dz ψ)
local notation "k" => spool ψ η Y D

include e

lemma start_spool : EqOn (MovingDomain.freeze (spool ψ η Y D) τ) (dz ψ) Ω :=
  fun x hx => by simp [MovingDomain.freeze, spool, e.anchor x hx]

lemma letter : RegularOn (fun p => dz ψ p.2) S :=
  e.launch.reg_m.comp (by fun_prop) fun _ hp => hp.2

lemma reg_rub : RegularOn n S := Dynamics.reg e.delta.move e.reg e.letter

lemma pull : EqOn (MovingDomain.oneForm Y n) k S :=
  fun _ hp => by rw [key e.delta.move hp, ω, e.spin _ hp, add_comm]; rfl

public lemma loaded : EqOn (MovingDomain.freeze (MovingDomain.oneForm Y n) τ) (dz ψ) Ω :=
  fun _ hx => (e.pull ⟨e.start, hx⟩).trans (e.start_spool hx)

public lemma evolves : EqOn (MovingDomain.haul Y n) (MovingDomain.swirlDrive Y v) S :=
  fun _ hp => by
    rw [vary e.delta.move e.reg e.quiet e.letter hp,
      MovingDomain.swirlDrive, MovingDomain.swirlDrive, e.velocity _ hp]

/-- Feed the variation through to Dynamics in physical components. -/
public lemma played [NearlyInternal.ColKernelTheory]
    (inlay : MovingDomain.Inlage U S (U ×ˢ K)) (away : IsOpen (S \ (U ×ˢ K)))
    (src : MovingDomain.Inside S (U ×ˢ K) n) :
    Generates S (U ×ˢ K) Y v (h ∘ MovingDomain.along Y) 0 n := by
  have star : MovingDomain.TimeStar S τ :=
    fun _ hp _ hs => ⟨e.conn.uIcc_subset e.start hp.1 hs, hp.2⟩
  refine Dynamics.match_from inlay away star e.reg_rub src
    (by rw [zero_add]; exact e.evolves) e.delta ?_
  rw [MovingDomain.Starts, MovingDomain.fibre_prod_of_mem e.start]
  exact e.launch.congr (fun _ _ => rfl) (fun _ _ => rfl) e.loaded

lemma placed : EqOn (MovingDomain.worldForm Y k) n S :=
  fun _ hp => by
    rw [MovingDomain.worldForm, ← e.pull hp]
    exact e.delta.move.worldForm_oneForm hp _

lemma dot_spool (hp : p ∈ S) : MovingDomain.dot k p =
    ((MovingDomain.frame Y p)⁻¹ *ᵥ v p) ⨯₃ η p.2 := by
  rw [← MovingDomain.dot_congr (e.pull.eventuallyEq_of_mem (e.delta.move.nhds hp)),
    MovingDomain.haul_form e.delta.move e.reg_rub hp, MovingDomain.oneForm, e.evolves hp,
    drive e.delta.move hp, ω, e.spin _ hp]
  rfl

variable (ha : MovingDomain.Inset Ω A)
  (hψ : MovingDomain.Inside Ω A ψ) (hη : MovingDomain.Inside Ω A η)
include ha hψ hη

lemma carrier : Carrier U Ω A Y k where
  op := e.op
  space := e.space
  inset := ha
  move := e.delta.move
  reg := (e.delta.move.reg_oneForm e.reg_rub).congr e.pull.symm
  inside := by
    intro p hp hn
    refine ⟨hp.1, ?_⟩
    by_contra hx
    have a : ψ p.2 = 0 := not_not.mp fun z => hx (hψ hp.2 z)
    have b : η p.2 = 0 := not_not.mp fun z => hx (hη hp.2 z)
    exact hn (by rw [spool, b, map_zero, add_zero, dz, a, zero_smul])

lemma spin_up [NearlyInternal.ColKernelTheory] (sub : A ⊆ K)
    (hk : MovingDomain.Inset Ω K) (away : IsOpen (S \ (U ×ˢ K))) :
    Spun U Ω A τ ψ η Y D h ∧ EqOn (MovingDomain.glow S Y v) (beam Ω Y k) (U ×ˢ univ) := by
  have c := e.carrier ha hψ hη
  have g := e.played (.prod e.op e.space hk) away fun _ hp hn =>
    prod_mono Subset.rfl sub (c.sent_inside hp ((e.placed hp).trans_ne hn))
  have b : EqOn (MovingDomain.glow S Y v) (beam Ω Y k) (U ×ˢ univ) := by
    rw [g.glow]
    intro q hq
    change MovingDomain.freeze _ q.1 q.2 = _
    rw [e.delta.move.freeze_emit, MovingDomain.fibre_prod_of_mem hq.1]
    rw [(c.place hq.1).put_congr (fun _ _ => rfl)
      (show EqOn (MovingDomain.freeze n q.1)
        (MovingDomain.freeze (MovingDomain.worldForm Y k) q.1) Ω from
        fun x hx => (e.placed (show (q.1, x) ∈ S from ⟨hq.1, hx⟩)).symm)]
    rfl
  have atSeat (p) (hp : p ∈ S) : (beam Ω Y k + h) (MovingDomain.along Y p) = v p := by
    rw [e.delta.velo p hp, b (show MovingDomain.along Y p ∈ _ from ⟨hp.1, trivial⟩)]
    exact add_comm ..
  exact ⟨{
    bar := ⟨c, hη, fun p hp => by rw [e.dot_spool hp, atSeat p hp]⟩
    start := e.start_spool
    beam := fun p hp => eq_sub_of_add_eq ((atSeat p hp).trans (e.velocity p hp))
  }, b⟩

end Extract
end Rod

namespace RunPlot

variable {U : Set 𝓡} {Ω K : Set AsymptoticVector3} {τ : 𝓡} {g : Field}
variable {Y : 𝓡 → Vec} {P : 𝓡 → AsymptoticVector3 → 𝓡} {H : 𝓡 → 𝓡 → Field}

/-- Pass the engine solution to the momentum calculus (including scaling all
variations by r). -/
public lemma extract [NearlyInternal.ColKernelTheory]
    (run : ∀ z, ‖z‖ < 1 → LaunchedMotion U Ω K τ g (P z) (Y z) (H z) 0)
    (t : Linearized (U ×ˢ Ω) (U ×ˢ K) Y (fun z => Function.uncurry (H z)) (fun _ => 0))
    (co : U.OrdConnected)
    (pp : Pulse Ω P) (r : 𝓡) :
    Extract U Ω K τ (r • change P) (WaveMatch.spin (P 0)) (Y 0) (r • change Y)
      (r • change (fun z => Function.uncurry (H z))) (r • tangent Y) := by
  have h := run 0 (by simp)
  have hr := t.reg
  have hr' : RegularOn (r • change Y) (U ×ˢ Ω) := .smul (by fun_prop) hr
  exact {
    op := h.time
    space := h.op
    conn := co
    start := h.start
    reg := hr'
    quiet := Dynamics.quiet h.euler
    spin := fun _ hp => (MovingDomain.swirl_matrix (h.euler.move.regAt hp) (h.euler.regAt hp)).trans
      (h.seed_eq co hp)
    delta := by
      have d := t.delta.smul r
      have e : (fun p : Stage => r • change (fun _ => (0 : Vec)) p) = (fun _ => 0) :=
        funext fun _ => by simp [change]
      rw [e] at d
      exact d
    velocity := fun p hp => by
      have n := h.euler.move.nhds hp
      have dv := (hr'.regAt n).hasDerivAt_dot.unique
        ((hr.regAt n).hasDerivAt_dot.const_smul r)
      rw [stir, dv, t.dot hp, Pi.smul_apply, tangent, smul_sub, Pi.smul_apply,
        Matrix.mulVec_smul]
    anchor := fun x hx => by
      have ev : (fun z => Y z (τ, x)) =ᶠ[𝓝 0] fun _ => g x :=
        mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) fun z hz =>
          (run z (mem_ball_zero_iff.mp hz)).anchor hx
      rw [Pi.smul_apply, change, ev.deriv_eq]
      simp
    launch :=
      ((t.run_launch run pp).smul r).congr (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => by rw [dz, Pi.smul_apply, smul_eq_mul, mul_smul]; rfl) }

end RunPlot

/-- The compact impulse result for an analytic K leg (or station).
`r` is the magnification; no bounds needed here. -/
public theorem rod [NearlyInternal.ColKernelTheory]
    {U : Set 𝓡} {Ω K A : Set AsymptoticVector3} {τ : 𝓡} {g : Field}
    {Y : 𝓡 → Vec} {P : 𝓡 → AsymptoticVector3 → 𝓡} {H : 𝓡 → 𝓡 → Field}
    (run : ∀ z, ‖z‖ < 1 → LaunchedMotion U Ω K τ g (P z) (Y z) (H z) 0)
    (co : U.OrdConnected)
    (py : Pulse (U ×ˢ Ω) Y)
    (pp : Pulse Ω P)
    (r : 𝓡)
    (ha : MovingDomain.Inset Ω A)
    (hψ : MovingDomain.Inside Ω A (r • change P))
    (hη : MovingDomain.Inside Ω A (WaveMatch.spin (P 0))) :
    let D := r • change Y
    let ψ := r • change P
    let η := WaveMatch.spin (P 0)
    let k := spool ψ η (Y 0) D
    Spun U Ω A τ ψ η (Y 0) D (r • change (fun z => Function.uncurry (H z))) ∧
    (∀ t ∈ U, ∀ y, r • deriv (fun z => aura Ω (Y z) t y) 0 = beam Ω (Y 0) k (t, y)) := by
  obtain ⟨L, c, sub, inc⟩ := (run 0 (by simp)).inset.union ha
  have hk : MovingDomain.Inset Ω L := ⟨L, c, Subset.rfl, inc⟩
  have runs := fun z hz => (run z hz).grow (subset_union_left.trans sub) hk
  have l := Linearized.of_run runs py (fun _ _ => Disc.const _) (fun _ _ => rfl) c.isClosed
  have e := RunPlot.extract runs l co pp r
  have eq : (U ×ˢ Ω) \ (U ×ˢ L) = U ×ˢ (Ω \ L) := by
    rw [prod_sdiff_prod]; simp
  obtain ⟨play, b⟩ := e.spin_up ha hψ hη (subset_union_right.trans sub) hk
    (eq ▸ e.op.isOpen.prod (e.space.isOpen.sdiff c.isClosed))
  refine ⟨play, fun t ht => ?_⟩
  simp_rw [SupplementaryPaths.aura_glow ht]
  intro y
  refine (congrArg (r • ·) (l.glow_deriv (t, y)).deriv).trans ?_
  exact (l.delta.glow_smul (fun _ => r) (t, y)).symm.trans (b ⟨ht, trivial⟩)

end PressureFeedback.ChamberPackets.Cast

end

end OAI.MathematicalPhysics.NavierStokes
