module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light.Finish

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Fort.Fort
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.BoxProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Windows
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.Placed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Model
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Optic

/-!
# Outputs of the cut construction

Area expansion: use the optical model theorem also applied in VI.A,
here with depth parameter already smooth (no higher powers).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter Topology Physical.Fan
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

namespace Box.Optic

variable {B : Box} {b : Bool} {r : B.Optic b}

private def model (r : B.Optic b) : Model where
  g := B.g
  x p := p 0
  M := 1
  face := B.pos b
  vel := r.vel

private lemma F_eq : r.model.F = r.F := by
  funext p
  simp [model, Model.F, F]

variable [BoxTheory] [Lor.PathTheory]

private lemma ready (good : B.Good) (colors : B.Colors) (h : r.Ok) :
    r.model.Ready (B.phi b) r.active B.rim where
  data := h.data good
  gap := h.gap good colors
  into _ _ _ hl := by rw [F_eq]; exact h.into good hl
  optical z :=
    have lt := good.cut_lt ((sph.stereo b).symm z)
    have dom := good.through (good.face_mem lt.le ((sph.stereo b).symm z))
    {
      order := Nat.zero_lt_one
      cont := (regularAt dom).c1.continuousAt
      good := (isOpen_interior.eventually_mem dom).mono
        fun _ hx => (good.domain_reg.good _ hx).toLorentz
      cd := (good.pos_cd b _ lt.le).of_le (by decide)
      cd_vel := h.cd _ lt
      tip := h.tip good.toRegular lt
      leg a := by
        filter_upwards [h.leg (B.phi b z,z) lt a] with p leg _
        refine ⟨?_, by rw [F_eq]; exact leg.causal, by rw [F_eq]; exact leg.nonzero, ?_⟩
        · rw [F_eq]; simpa [model] using leg.depth
        · intro d hd
          obtain ⟨_, _, he⟩ := leg.contact
          rw [F_eq]
          simpa [model, hd] using he d
    }

end Box.Optic

open scoped ContDiff
open SmoothBranching.Glue

private lemma area
    [BoxTheory] [Lor.PathTheory] [ModelAPI] [Box.OpticAPI]
    {B : Box} (good : B.Good) (colors : B.Colors)
    {h : V 4 → Mat 4 4} (agree : EqOn B.g.cone (Far.farLor h).cone B.core)
    {Y : Tab} {e : OpenPartialHomeomorph (V 4) Y.N} {c : ℝ} (hc : 0 < c) {k : ℕ∞ω}
    (patch : (Far.tab h B.G c).Patch Y k B.core e)
    {U EH : Set Y.N} (maps : MapsTo e B.rim (U ∩ EH))
    (escape : ∀ θ K, IsCompact K → K ⊆ U → ∀ᶠ p in 𝓝 (B.corner θ), e p ∉ K) :
    Expands Y.g U EH := by
  obtain ⟨r, ok⟩ := Box.OpticAPI.exists_optic good false
  refine ModelAPI.expands (e := e) (r.ready good colors ok) (fun z => ?_)
  refine ⟨e.injOn.mono (fun _ hx => patch.source hx.1.1), maps, ?_,
    fun K hk cp => (escape ((sph.stereo false).symm z) K cp hk).mono fun _ he _ => he⟩
  refine ⟨c / Real.exp B.last, by positivity, ?_⟩
  have face := Far.tab_face (h := h) good.G_pos hc
    (x := B.corner ((sph.stereo false).symm z)) rfl
  filter_upwards [face] with p eq hr hp
  have hs := patch.source hr.1.1
  change 0 < p 0 at hp
  refine ⟨patch.iso.cdAt_one hs, (Far.y p / c)⁻¹, ?_, ?_⟩
  · calc
      _ ≤ c / Real.exp (Far.t p) :=
        div_le_div_of_nonneg_left hc.le (Real.exp_pos _) (Real.exp_le_exp.mpr hr.1.1.2.2)
      _ = p 0 * (Far.y p / c)⁻¹ := by rw [Far.y]; field_simp
  · erw [patch.phys.cone p hs, Tab.g_cone,
      ite_eq_left ((Far.tab_Ω_pos good.G_pos hc).mpr hp), eq.1, eq.2, inv_pow,
      ← agree hr.1.1]
    rfl

open SmoothBranching.Middle SmoothBranching.World Recut.Runway

attribute [local instance] fixedLabels fixedTrims makeWorlds

variable [BoxTheory] [Lor.PathTheory] [Box.OpticAPI]
    [BaseStation] [Deck] [Paint.Reference] [Twin.Both] [FortRef]

-- Before starting the run: position wedge configurations in
-- the reference box.

private theorem can_plan : ∃ _ : Wedges, refBox.Planned := by
  refine good_ref.wedges (fun _ => FortRef.face) (fun hc => ?_)
  obtain ⟨r, h⟩ := Box.OpticAPI.exists_optic good_ref false
  refine h.many good_ref colors_ref ((hc.image (sph.stereo false)).mono ?_)
  rintro a ⟨C,U,p,hl⟩
  obtain ⟨d,hd,hv,hb⟩ := h.wedge good_ref hl
  refine ⟨_, h.window good_ref a
    (h.vel_depth good_ref.toRegular (good_ref.cut_lt ((sph.stereo false).symm a))) d hd hv ?_,
    (sph.stereo false).right_inv (mem_univ _)⟩
  rw [nhds_prod_eq] at hb
  filter_upwards [hb.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl),
    tendsto_fst.eventually self_mem_nhdsWithin] with z he hpos
  exact he hpos

@[instance_reducible]
public noncomputable def plan : Wedges := can_plan.choose

attribute [local instance] plan

variable [Chambers] [Mids] [Fars] [Layouts] [Paint.Sequence] [FortRun] [Bridge]

-- In run, the positioned configurations are good in the physical
-- far tiles.

public theorem wedge_success : WedgesOK := by
  have hp : refBox.Planned := can_plan.choose_spec
  exact ⟨hp.2 converges (Bridge.ok.mono fun _ h => ⟨h.retained, h.black⟩)⟩

public theorem area_success [ModelAPI] [Run] [Rear] [LayoutsOK] : WinEHExpands := by
  constructor
  filter_upwards [runs, Bridge.ok, LayoutsOK.ok, FortRun.good] with n ok bridge lay fort
  exact area (Y := (Layouts.L n).Y) ok.1 ok.2 fort.agree
    lay.completed.c_pos lay.completed.patch
    (fun _ hr => ⟨bridge.retained hr.1, bridge.eh hr⟩) (fun θ _ => bridge.escape θ)

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Cut.plan
  BlackHoleFormation.Joint.Cut.wedge_success BlackHoleFormation.Joint.Cut.area_success
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut
