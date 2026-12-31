module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RPieces
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFPrepDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoHomothetyBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid.Develop -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid.Fold -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.MidRays -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.RefAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRTrackAPI

-- internal

/-!
# AF construction
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

open Cyl Set Filter Topology

/-- [V] chapter Q output, in the setting of this paper.

The nearby actual data are to have the same mass parameter as the reference
datum (`IsRef`); in use this is achieved by scaling. Also they should match a
launch on the ball; then we get the spacetime pieces through the horizon to Scri.
Use seam gluing before interpreting these as one spacetime. -/
theorem construction {m : Model} {p : Orbit} {M J : ℕ} {κ δ : ℝ}
    (hm : LocalModel m p M J κ δ) (hM : 201000 ≤ M) (hJ : 10 * M ≤ J)
    (hκ : κ ∈ Ioo (0 : ℝ) 0.001) :
    ∃ s > 0, ∃ v₀ : AFData, v₀.IsRef J ∧
      EqOn v₀.data.eval (m.data.scale s).eval (Cyl.ball 1) ∧
      ∃ ε > 0, ∀ v : AFData, v.Valid J → v.mass = v₀.mass →
        AFData.gap 1000 v v₀ < ε → ∀ l : Launch, Tracks m l M J 0 ε →
        EqOn v.data.eval (EarlySlab.ofLaunch l s).data.eval (Cyl.ball 1) →
        ∃ P : Pieces, P.early = EarlySlab.ofLaunch l s ∧ P.Sound J ∧ P.FitsInitial v.data := /-impl-/ by
  obtain ⟨e, he, hr⟩ := reference hm hM hJ hκ
  obtain ⟨Y, hy, s, hs, v₀, B, w, hv₀, hm₀, hb, hen, hw⟩ :=
    ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT he.width_pos)).and hr).exists
  refine ⟨s, hs, v₀, hv₀, EarlySlab.data_ofModel m hs ▸ hm₀, ?_⟩
  -- Choose tolerances ε=ρ^1000; show they work eventually.
  let ρ : ℋ ℝ := (Cur.n : ℝ)⁻¹
  have hρ : Mid.Tiny ρ := by
    have hn : Tendsto @Cur.n curU atTop :=
      tendsto_atTop.2 Ev.le_n
    have hr := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hn
    exact ⟨tendsto_inv_atTop_zero.comp hr,
      (hr.eventually (eventually_gt_atTop 0)).mono fun _ h => inv_pos.mpr h⟩
  apply Ev.const_iff.mp
  rw [Ev.exists_iff]
  refine ⟨ρ ^ 1000, Ev.and_iff.mpr ⟨hρ.pos.mono (fun h => pow_pos h _), ?_⟩⟩
  refine Ev.forall_iff.mpr fun v =>
    Ev.imp_iff.mpr fun hv => Ev.imp_iff.mpr fun mass => Ev.imp_iff.mpr fun gap =>
    Ev.forall_iff.mpr fun l => Ev.imp_iff.mpr fun hl => Ev.imp_iff.mpr fun hv' => ?_
  obtain ⟨d, hd, lab⟩ := Mid.fold hm hM hJ hs hv₀ hm₀ hb hw hρ
    (hv.and (mass.and gap)) hl hv'
  obtain ⟨β, hβ, u, f, hp⟩ := Mid.cap hb hρ hd
  obtain ⟨_, h⟩ := Mid.develop hb hρ hβ hp
  obtain ⟨g, hg, straight⟩ := Mid.straighten hb hρ hβ h
  have far := Mid.gate hb hρ hβ hg he hy hen
  exact Mid.finish hb hρ hβ hg straight far lab

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
