module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserGlobalKBouquet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Foundation for the assembly table

At the planned wedge, we have the geometry of the key. The scene starts
shrinking with scale channel off; device selection uses a narrow width.
-/

set_option autoImplicit false

noncomputable section

section
namespace Ha.Setup
open SmoothBranching SmoothBranching.Ha

open Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

variable (s : Setup)

private def dell₀ : Reduced.Param →ₗ[ℝ] Vec ℝ where
  toFun p := p.2.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma push_dell {v : ℕ → Ground Reduced.Param} (r : Slots ℝ)
    (span : ℝ) (count : ℕ) (t : ℝ) (x : V 3) (hv : ∀ i, dell₀ (v i t x) = 0) :
    dell₀ (push span count v r t x) = 0 := by
  simp [push, hv]

private lemma act_dell (m : Signals ℝ) (t : ℝ) (x : V 3) :
    dell₀ (s.shrink.act m t x) = 0 := by
  unfold Scene.act
  simp only [Pi.add_apply, map_add, map_smul]
  rw [push_dell, push_dell, push_dell, show dell₀ _ = 0 from rfl, smul_zero]
  · exact (by simp)
  all_goals exact fun _ => rfl

public lemma shrink_env_dell (u : Ground (Ten ℝ)) (t : ℝ) (x : V 3) :
    (s.shrink.env u t x).2.1.1 = Pi.single 0 (-2) := by
  change dell₀ (_ + s.shrink.act _ t x) = _
  rw [map_add, act_dell, add_zero]
  change Pi.single 0 (2 * -1) = _
  norm_num

end Ha.Setup
end

namespace Stab.Laser.GlobalK
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.GlobalK

open SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Wedge SmoothBranching.Wedge Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

section

variable {θ : Turf} [Cusp.Engine]

private lemma station_eq {τ : Take θ} (h : τ.On) (off : τ.k = 0) (x : V 4)
    (hx : sp x ∈ Ha.ki) :
    Reduced.form.resid ((τ.scene.env τ.u).uncurry x, WJ.j2 τ.u.uncurry x) = 0 := by
  rw [← Ground.uncurry_j2]
  have e := h.zero (x 0) hx
  rw [Take.F, off, He.Damp.op_off, add_zero] at e
  rw [Ground.uncurry_apply, Ground.uncurry_apply]
  exact e

variable [Gear.Climate] [Tracks] [RegularityAPI]
  {s : Show θ} {M : Mold} {n : ℕ} {f : Fleet n} {ε : ℝ}

private lemma station_core (h : Vocal s s.toTake M)
    (hf : f.License s ε) (hg : f.g = s.site.i) {u : ℝ} (hu : |u| < 2) :
    (Key.station s f (M.D s.view u u) pulse).Core := by
  have le := ((le_abs_self u).trans hu.le)
  have sub : M.D s.view u u ⊆ M.D s.view 2 2 :=
    M.D_subset h.built.core_valid.weights le le
  have ki {x} (hx : x ∈ M.D s.view u u) : sp x ∈ Ha.ki :=
    (h.built.inside _ ((M.mem_D ..).mp (sub hx)).1.le).le
  exact {
    geometry := hf.core h.built (by rw [hg]; exact fun _ hx => h.smooth_i hx) hu hu
    metric hx := (congrFun hg _).trans (h.west (ki hx))
    base_good hx := h.base_on.studio.good _ _ (ki hx)
    base_cd hx := h.sounds.away.std_contDiffAt (sub hx)
    dell {x} _ := by
      change ((s.scene.env s.u).uncurry x).2.1.1 = _
      rw [h.base_on.shrink]
      exact s.setup.shrink_env_dell ..
    param_cd _ := WSmooth.Std.contDiffAt (A := 1) h.env (Set.mem_univ _)
    wave hx := station_eq h.base_on (ev_const.mp h.off) _ (ki hx) }

variable [Stab.Stage] [Wedge.StageAPI] [Requested] [Plan] [Keys] [Album.Base] [Base]
  [Layout] [Layout.Wedges] [RenderBaseAPI] [Plan.API]

private lemma for_table {e : Cal.Env} (he : Requested.valid e) {u : ℝ} (hu : |u| < 2) :
    (keyAt e u).Core :=
  let p := Plan.good he
  station_core ((RenderBaseAPI.rendered he).vocal p.built p.clears)
    (Layout.Wedges.license he) rfl hu

public theorem makeTableAPI : TableAPI where
  core he := for_table he (by norm_num)
  larger he := for_table he (by norm_num)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.GlobalK.makeTableAPI

end

open Branching.Stab.Laser.Polar SmoothBranching.Stab.Laser.Polar

variable [Plan] [Requested] [Base] [Layout] [Wick]

/-- The devices and seam seeds we will use in this campaign. -/
@[instance_reducible, expose]
public def makeBouquet : Bouquet :=
  have : Nonempty Bouquet := ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩⟩
  Classical.epsilon (fun b => @BouquetAPI _ _ _ b _ _)

public theorem makeBouquetAPI [WickAPI] [TableAPI] [PoolAPI] [SeedAPI] :
    @BouquetAPI _ _ _ makeBouquet _ _ := by
  apply Classical.epsilon_spec (p := fun b => @BouquetAPI _ _ _ b _ _)
  choose! dev amp bump spec using (fun (e : Cal.Env) (i : Fin (Base.count e))
      (he : Requested.valid e) =>
    SeedAPI.seeds (core he) narrow narrow ((PoolAPI.good he).gain i) (WickAPI.ready he i))
  let b : Bouquet := ⟨dev,amp,bump⟩
  refine ⟨b, ⟨fun he i => ?_⟩⟩
  obtain ⟨d,l,s⟩ := spec _ i he
  exact ⟨d,d.widen pulse.slim_le,l,s⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.GlobalK.makeBouquet
  Stabilization.Branching.Stab.Laser.GlobalK.makeBouquetAPI

end Stab.Laser.GlobalK

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
