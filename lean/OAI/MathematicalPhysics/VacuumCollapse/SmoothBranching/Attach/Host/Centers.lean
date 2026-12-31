module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Cuts.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchCentersQuiet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Center station: application of past cap stability

Past cap for Σ, initially at high finite order: apply past prepend to
the chamber layer. Then use stability to switch to the actual centers.
This gets all-smooth caps, which we give in the original layer marking.
Change of labels to and from actual launch labels is recorded.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host

set_option autoImplicit false

open SmoothBranching.Extensions
open _root_.Filter Quiet
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

section

variable {x : V 3 ≃ₜ V 3}

public lemma cancel_back (d : Data) (cd : ContDiff ℝ ∞ x) (ci : ContDiff ℝ ∞ x.symm) :
    (d.pullback x).pullback x.symm = d := by
  funext y
  have fx := (cd.differentiable (by decide) (x.symm y))
  have fy := (ci.differentiable (by decide) y)
  rw [Data.pullback, Data.h_pullback, Data.k_pullback, ← Coord.pullback_comp fx fy,
    ← Coord.pullback_comp fx fy, show x ∘ x.symm = id from funext x.apply_symm_apply,
    Coord.pullback_id, Coord.pullback_id]

lemma det (cd : ContDiff ℝ ∞ x) (ci : ContDiff ℝ ∞ x.symm) (y) :
    (jacmat x.symm y).det ≠ 0 := by
  have h := congrArg Matrix.det
    (jacmat_comp (cd.differentiable (by decide) _) (ci.differentiable (by decide) y))
  rw [show x ∘ x.symm = id from funext x.apply_symm_apply,
    jacmat_id, Matrix.det_one, Matrix.det_mul] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

public lemma vac_pullback [CurvatureAPI] {d : Data}
    (cd : ContDiff ℝ ∞ x) (ci : ContDiff ℝ ∞ x.symm) (v : d.SmoothVac) :
    (d.pullback x.symm).SmoothVac where
  cd := contDiff_iff_contDiffAt.mpr fun _ =>
    Data.contDiffAt_pullback v.cd.contDiffAt (ci.contDiffAt.of_le (by decide))
  vac _ := (v.vac _).pullback (v.cd.contDiffAt.of_le (by decide))
    (Eventually.of_forall fun _ => (v.vac _).toValidAt)
    (ci.contDiffAt.of_le (by decide)) (det cd ci _)

public lemma Centered.quiet [Target] [LaunchBase] {m R : ℝ}
    (cen : Centered m R x) (mark : Marking x) :
    CentersQuiet where
  quiet c hc := by
    filter_upwards [hc.tail, cen _ hc] with n t b
    obtain ⟨⟨a, K, v, p, al⟩, e⟩ := b
    have eq : Function.invFun x = x.symm := by
      funext y
      exact x.injective ((Function.rightInverse_invFun x.surjective y).trans
        (x.apply_symm_apply y).symm)
    exact ⟨t.1, m, R, _, _, _, _, x, p, al, e, x.bijective, mark.cd,
      eq.symm ▸ mark.cd_inv, mark.tail,
      (cancel_back _ mark.cd_inv mark.cd).symm⟩

end

lemma same_flip (a b : Data) (x : V 3 → V 3) (y) (h : a (x y) = b (x y)) :
    a.flipK.pullback x y = b.flipK.pullback x y := by
  simp [Data.pullback, Data.flipK, Coord.pullback, Data.h, Data.k, h]

lemma aligned [Recolor] {m R d c K v} (p : Past ∞ m R d c K v) :
    ∃ c' K' v', Past ∞ m R d c' K' v' ∧ Aligned m R c' := by
  have h : Chamber (∞ + 10) R d K ∅ (fun _ => 0) :=
    ⟨isCompact_empty, by simp, by simp, by simp⟩
  obtain ⟨a, b, w, s, t, _⟩ := Recolor.past (k := ∞) (by decide) le_rfl
    (p.of_le (by decide)) h
  exact ⟨a, b, w, s, t⟩

public theorem makeCenterAPI [CurvatureAPI] [Stability] [Recolor] : CenterAPI where
  past := by
    intro _ _ m R e c K v x mark hx hr ref leg tail f hf
    let g n := (f n).flipK.pullback x.symm
    have eq : LaunchBase.ref.flipK.pullback x.symm = e := by
      rw [← ref, cancel_back _ mark.cd mark.cd_inv]
    have vac : ∀ᶠ n in atTop, (g n).SmoothVac :=
      hf.tail.mono fun _ h => vac_pullback mark.cd mark.cd_inv h.1.flipK
    have edge : ∀ᶠ n in atTop, ∀ y, 1 ≤ rad (x.symm y) → g n y = e y :=
      hf.tail.mono fun _ h _ hy => (same_flip _ _ _ _ (h.2 _ hy)).trans (congrFun eq _)
    have rmin y (hy : R ≤ rad y) : 1 < rad (x.symm y) := by
      nth_rw 1 [← hx y hy]
      rw [x.symm_apply_apply]
      exact hr.trans_le hy
    have pert : Perturbs 80 R e K g (fun _ _ => True) := by
      constructor
      · have order : (80 : ℕ∞ω) ≤ Launch.order Target.r := by
          exact_mod_cast (show 80 ≤ Launch.order Target.r by unfold Launch.order; omega)
        intro y _ _
        rw [← eq]
        exact Eventually.of_forall fun _ =>
          ((hf.tends _).of_le order).data_flipK.data_pullback
            (mark.cd_inv.contDiffAt.of_le (by decide)).tendsCAt
      · intro y hy
        have ev := (continuous_rad.comp x.symm.continuous).continuousAt.eventually
          (le_mem_nhds (rmin y hy.ge))
        filter_upwards [tendsto_fst.eventually edge, tendsto_snd.eventually ev]
          with z e h using e _ h
      · exact vac.mono fun _ h _ _ _ => Eventually.of_forall h.vac
    have smooth : SmoothInputs R K g :=
      fun _ _ _ => (tendsto_fst.eventually vac).mono fun _ h => h.cd.contDiffAt
    filter_upwards [Stability.smooth_past leg pert smooth, edge] with n h t
    obtain ⟨_, _, _, p⟩ := h
    exact ⟨aligned p, fun y hy => (t y (rmin y hy).le).trans (tail y hy)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Host.makeCenterAPI

/-! Station application: prepend the chamber slab on the past side
and recognize the Σ data using the quiet marking of the cuts. -/

open Cuts

public class CenterStation [Target] [LaunchBase] [Form] [Portal] : Prop where
  centered : Centered Portal.d.m Portal.d.R Form.pastX

section

variable [Target] [LaunchBase] [Form] [Portal] [BaseStation] [Setup] [Ship] [FormOK]

public theorem makeCenterStation [CenterAPI] [CapAPI] [PortalOK] :
    CenterStation where
  centered := by
    have h₁ : 80 + 10 ≤ cutOrder := by unfold cutOrder; omega
    have h₂ : ((80 + 10 : ℕ) : ℕ∞ω) ≤ doorOrder := by
      exact_mod_cast (show 80 + 10 ≤ doorOrder by unfold doorOrder; omega)
    obtain ⟨_, _, _, p, _⟩ :=
      CapAPI.past (by decide : 10 ≤ 80) (FormOK.past_fine.of_le h₁)
        (fun _ => zero_lt_one) (PortalOK.past.of_le h₂)
        PortalOK.aligned_m FormOK.past_meets
    exact CenterAPI.past FormOK.pastX (fun z hz => (FormOK.past_id z hz).self_of_nhds)
      PortalOK.large FormOK.launch p FormOK.past_end

public theorem makeCentersQuiet [CenterStation] : CentersQuiet :=
  CenterStation.centered.quiet FormOK.pastX

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Host.makeCenterStation
  SmoothBranching.Attach.Host.makeCentersQuiet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host
