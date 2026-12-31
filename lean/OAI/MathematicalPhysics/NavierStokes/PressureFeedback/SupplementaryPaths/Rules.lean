module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.LaunchedEulerMotion
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.Analysis.AsymptoticField.LaunchDerivative
import OAI.Analysis.AsymptoticField.IncidentVelocity

/-!
# Rules for launched motions

API for comparison, cutting and stitching (including the Cauchy
rule), used notably in assembling Journeys. A trim can shrink
both the workspace and the allowed support region, independently:
only needing the smaller workspace to cover all launch vorticity
and have room for the new allowed support.

Cutting and gluing Euler evolutions in a fixed workspace uses
regularity gluing over the time cover and slice properties. For a
trim, the transported launch law gives curl support in the smaller
workspace. Hence restricting each slice is legitimate: in particular
the ambient self field is unchanged.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace PressureFeedback.SupplementaryPaths

open Analysis.AsymptoticField Set MovingDomain
open scoped FastCol Matrix

variable [Scale]
variable {U V : Set 𝓡} {Ω K : Set AsymptoticVector3}
variable {Y Z h f : Motion}
variable {τ : 𝓡} {g : AsymptoticVector3 → AsymptoticVector3}
  {P : AsymptoticVector3 → 𝓡} {H : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

theorem aura_glow {t} (ht : t ∈ U) (x) :
    aura Ω Y t x = glow (U ×ˢ Ω) Y (MovingDomain.dot Y) (t, x) := by
  simp only [glow, fibre_prod_of_mem ht]
  rfl

theorem aura_eq {t} (ht : t ∈ U) :
    aura Ω Y t = NearlyInternal.cBs (WaveMatch.vort (U ×ˢ Ω) Y t) :=
  funext (aura_glow ht)

/-! ## Gluing by slices -/

private theorem of_slice (o : OpenRep (U ×ˢ Ω))
    (ry : RegularOn Y (U ×ˢ Ω)) (rf : RegularOn f (U ×ˢ Ω))
    (curr : ∀ t ∈ U, Velocity Ω K (freeze Y t) (freeze (MovingDomain.dot Y) t) (freeze h t))
    (eqn : ∀ p ∈ U ×ˢ Ω, curlY Y (MovingDomain.dot (MovingDomain.dot Y)) p = curlY Y f p) :
    Euler (U ×ˢ Ω) (U ×ˢ K) Y h f := by
  refine ⟨Current.of_velocity_on o ry (ry.timeDot o.isOpen) ?_ ?_, rf, eqn⟩
  · exact fun p hp => ⟨hp.1, (curr _ hp.1).inset.sub hp.2⟩
  · rintro t ⟨_, hp⟩
    rw [fibre_prod_of_mem hp.1, fibre_prod_of_mem hp.1]
    exact curr t hp.1

/-- Finite gluing for Euler evolution in fixed workspace. -/
theorem euler_glue (o : OpenRep Ω) (u : OpenRep U)
    {ι : Type} [Finite ι] (p : ι → Set 𝓡) (s : U ⊆ ⋃ i, p i)
    (e : ∀ i, Euler (p i ×ˢ Ω) (p i ×ˢ K) Y h f) :
    Euler (U ×ˢ Ω) (U ×ˢ K) Y h f := by
  have sub : U ×ˢ Ω ⊆ ⋃ i, p i ×ˢ Ω := by
    rw [← iUnion_prod_const]
    exact prod_mono s Subset.rfl
  have op i := (e i).move.op
  apply of_slice (u.prod o)
  · exact (regularOn_iUnion op fun i => (e i).move.reg).mono sub
  · exact (regularOn_iUnion op fun i => (e i).reg_force).mono sub
  · intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp (s ht)
    exact (e i).velocity_prod hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (sub hx)
    exact (e i).eqn x hi

theorem euler_on (e : Euler (U ×ˢ Ω) (U ×ˢ K) Y h f) (o : OpenRep Ω)
    {V Z j g} (s : V ⊆ U) (v : OpenRep V)
    (z : EqOn Z Y (V ×ˢ Ω)) (i : EqOn j h (V ×ˢ Ω)) (l : EqOn g f (V ×ˢ Ω)) :
    Euler (V ×ˢ Ω) (V ×ˢ K) Z j g := by
  have sub : V ×ˢ Ω ⊆ U ×ˢ Ω := prod_mono s Subset.rfl
  exact (of_slice (v.prod o) (e.move.reg.mono sub) (e.reg_force.mono sub)
    (fun _ ht => e.velocity_prod (s ht)) (fun p hp => e.eqn p (sub hp))).congr z i l

/-! ## Run mechanics -/

namespace LaunchedMotion

theorem starts (r : LaunchedMotion U Ω K τ g P Y H f) :
    Starts (U ×ˢ Ω) Y (MovingDomain.dot Y) τ (dz P) := by
  rw [Starts, fibre_prod_of_mem r.start]
  exact r.launch

theorem spin_inside (r : LaunchedMotion U Ω K τ g P Y H f) : Inside Ω K (WaveMatch.spin P) := by
  intro x hx h
  have hp : (τ, x) ∈ U ×ˢ Ω := ⟨r.start, hx⟩
  have e := r.euler.move.swirl_zero_iff (r.euler.regAt hp) hp
  rw [r.starts.swirl_eq hp] at e
  exact (r.euler.inside hp (fun z => h (e.mpr z))).2

theorem tight (r : LaunchedMotion U Ω K τ g P Y H f) (covers : Holds Ω P) : Holds K P :=
  fun _ h => r.spin_inside (covers h) h

section
variable (r : LaunchedMotion U Ω K τ g P Y H 0) (u : U.OrdConnected)
include r u

private theorem cauchy_eq {p} (hp : p ∈ U ×ˢ Ω) :
    swirl Y (MovingDomain.dot Y) p = WaveMatch.spin P p.2 :=
  (r.euler.cauchy_free (a := τ) (fun _ ht => ⟨u.uIcc_subset r.start hp.1 ht, hp.2⟩)
    (fun _ _ => curlY_const 0)).trans (r.starts.swirl_eq ⟨r.start, hp.2⟩)

theorem cauchy (p) (hp : p ∈ U ×ˢ Ω) :
    curlY Y (MovingDomain.dot Y) p = frame Y p *ᵥ WaveMatch.spin P p.2 := by
  rw [← r.cauchy_eq u hp, r.euler.move.frame_swirl (r.euler.regAt hp) hp]

theorem seed_eq {p} (hp : p ∈ U ×ˢ Ω) :
    axial ((frame Y p)ᵀ * frame (MovingDomain.dot Y) p) = WaveMatch.spin P p.2 := by
  rw [← swirl_matrix (r.euler.move.regAt hp) (r.euler.regAt hp), r.cauchy_eq u hp]

end

theorem grow (r : LaunchedMotion U Ω K τ g P Y H f) {K'} (s : K ⊆ K') (i : Inset Ω K') :
    LaunchedMotion U Ω K' τ g P Y H f :=
  { r with
    inset := i
    euler := of_slice (r.time.prod r.op) r.euler.move.reg r.euler.reg_force
      (fun _ ht => (r.euler.velocity_prod ht).widen i s) r.euler.eqn }

/-- Trim to a smaller workspace and/or change the allowed support,
preserving even the emitted field. Also for hops. -/
theorem trim (r : LaunchedMotion U Ω K τ g P Y H 0) (u : U.OrdConnected)
    {Ω' K'} (s : Ω' ⊆ Ω) (o : OpenRep Ω') (i : Inset Ω' K') (c : Holds K' P) :
    LaunchedMotion U Ω' K' τ g P Y H 0 ∧ EqOn (aura Ω' Y) (aura Ω Y) U := by
  have core t (ht : t ∈ U) :
      Inside Ω K' (curlAt (freeze Y t) (freeze (MovingDomain.dot Y) t)) := by
    intro x hx h
    apply c
    intro z
    apply h
    change curlY Y (MovingDomain.dot Y) (t, x) = _
    rw [r.cauchy u _ ⟨ht, hx⟩, show (t, x).2 = x from rfl, z, Matrix.mulVec_zero]
  have sub : U ×ˢ Ω' ⊆ U ×ˢ Ω := prod_mono Subset.rfl s
  constructor
  · refine ⟨r.time, r.start, o, i, ?_, fun _ hp => r.size _ (sub hp), r.anchor.mono s,
      r.launch.mono o s⟩
    refine of_slice (r.time.prod o) (r.euler.move.reg.mono sub) (r.euler.reg_force.mono sub)
      (fun t ht => ?_) fun _ hp => r.euler.eqn _ (sub hp)
    exact ((r.euler.velocity_prod ht).narrow (i.left s) (core t ht)).restrict o s i
  · intro t ht
    exact (r.euler.velocity_prod ht).place.glow_restrict o s ((core t ht).weaken i.sub)

/-! ### Splicing the launch and changing representatives -/

theorem aura_eqOn (r : LaunchedMotion U Ω K τ g P Y H f)
    {V Z} (s : V ⊆ U) (o : IsOpen V) (z : EqOn Z Y (V ×ˢ Ω)) :
    EqOn (aura Ω Z) (aura Ω Y) V :=
  let dz := dot_eqOn (o.prod r.op.isOpen) z
  fun _ ht => (r.euler.velocity_prod (s ht)).place.glow_congr
    (fun _ hx => z ⟨ht, hx⟩) (fun _ hx => dz ⟨ht, hx⟩)

/-- Build a run, getting the launch via agreement on an overlap. -/
theorem relaunch (r : LaunchedMotion U Ω K τ g P Y H f)
    {V Z J k} (o : OpenRep V) (a : τ ∈ V) (z : EqOn Z Y ((U ∩ V) ×ˢ Ω))
    (e : Euler (V ×ˢ Ω) (V ×ˢ K) Z (recv J Z) k)
    (size : ∀ p ∈ V ×ˢ Ω, ‖Z p‖ ≤ 1) :
    LaunchedMotion V Ω K τ g P Z J k :=
  let t := show τ ∈ U ∩ V from ⟨r.start, a⟩
  let dz := dot_eqOn (((r.time.inter o).prod r.op).isOpen) z
  let v : EqOn (freeze Z τ) (freeze Y τ) Ω := fun _ hx => z ⟨t, hx⟩
  ⟨o, a, r.op, r.inset, e, size, v.trans r.anchor,
    r.launch.congr v (fun _ hx => dz ⟨t, hx⟩) (fun _ _ => rfl)⟩

variable {J : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {k : Motion}

theorem patch (h : LaunchedMotion U Ω K τ g P Y H f)
    (s : V ⊆ U) (o : OpenRep V)
    (z : EqOn Z Y (V ×ˢ Ω)) (j : EqOn J H V) (e : EqOn k f (V ×ˢ Ω)) :
    Euler (V ×ˢ Ω) (V ×ˢ K) Z (recv J Z) k :=
  euler_on h.euler h.op s o z (fun p hp => by rw [recv, recv, j hp.1, z hp]) e

/-- Restrict in time (and optionally change representatives). -/
theorem restrictTime (h : LaunchedMotion U Ω K τ g P Y H f)
    (s : V ⊆ U) (o : OpenRep V) (a : τ ∈ V)
    (z : EqOn Z Y (V ×ˢ Ω)) (j : EqOn J H V) (e : EqOn k f (V ×ˢ Ω)) :
    LaunchedMotion V Ω K τ g P Z J k :=
  h.relaunch o a (fun _ hp => z ⟨hp.1.2, hp.2⟩) (h.patch s o z j e)
    fun p hp => (z hp).symm ▸ h.size p ⟨s hp.1, hp.2⟩

theorem congr (h : LaunchedMotion U Ω K τ g P Y H f)
    (z : EqOn Z Y (U ×ˢ Ω)) (j : EqOn J H U) (e : EqOn k f (U ×ˢ Ω)) :
    LaunchedMotion U Ω K τ g P Z J k :=
  h.restrictTime Subset.rfl h.time h.start z j e

theorem cut (h : LaunchedMotion U Ω K τ g P Y H f)
    (s : V ⊆ U) (o : OpenRep V) (a : τ ∈ V) :
    LaunchedMotion V Ω K τ g P Y H f :=
  h.restrictTime s o a (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end LaunchedMotion
end PressureFeedback.SupplementaryPaths

end

end OAI.MathematicalPhysics.NavierStokes
