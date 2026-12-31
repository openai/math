module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericMusicHigh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Wardrobe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot

/-!
# Smoothness on the interior

The stationary-phase experiments will take place strictly inside
the sheet. In this region the reference metric and slow fields are
smooth to all orders. We extract this from wedge regularity even
though chart dependence need not have this regularity, and globally
we only use finite-order control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stab Ultra Filter
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Weyl.Fast

variable [Tracks] [Stadium]

class StillAPI : Prop where
  metric {u : Arena} {p z} : u.Good → u.Has p →
    (u.star p).site.shell.sheet.gap z < 0 →
    ContDiffAt ℝ ∞ (u.star p).I z
  voice {u : Arena} {p z} {v : Voice} {r} : u.Good → u.Has p →
    v.OK (u.star p).toTake r →
    (u.star p).site.shell.sheet.gap z < 0 →
    ∀ w, ContDiffAt ℝ ∞ (v.metric (u.star p).toTake w) z

theorem StillAPI.choir [StillAPI] {u : Arena} {p z} {c : Choir}
    (h : u.Good) (hp : u.Has p) (hc : c.OK (u.star p).toTake)
    (hz : (u.star p).site.shell.sheet.gap z < 0) :
    ContDiffAt ℝ ∞ (c.metric (u.star p).toTake) z := by
  rw [c.metric_eq_sum, Finset.sum_fn]
  exact ContDiffAt.sum fun i _ => StillAPI.voice h hp (hc i) hz 1

open Wedge EAlg.Reduced

omit [Tracks] [Stadium] in
private lemma inside {M : Mold} {a : ℕ} {R : Ref a} (h : M.Built R)
    {z : V 4} (hz : R.h.gap z < 0) : z ∈ M.D R.view 2 2 := by
  have hw : R.view.r.Weights := h.ok.aligned.valid.weights
  apply M.D_subset hw (show (-2 : ℝ) ≤ 2 by norm_num) (show (-2 : ℝ) ≤ 2 by norm_num)
  apply h.covers z hz.le
  intro ez
  have e : (R.s (z 0)).X 0 = sp z := by
    rw [← ez]
    exact (h.ok.aligned.good _).ok.X_inv _
  have E : R.h.gap (tx (z 0) ((R.s (z 0)).X 0)) = 0 :=
    congrArg Prod.fst (h.ok.match_ray _)
  rw [e, tx_sp] at E
  exact hz.ne E

variable [Costumer] [Cusp.Engine] [Gear.Climate] [Wardrobe]
  [Stage] [PrimedAPI] [MusicAPI] [Wedge.StageAPI]

private lemma backing {u : Arena} {p : Page} (h : u.Good) (hp : u.Has p) :
    ∃ M : Mold, Vocal (u.star p).toShow (u.star p).toTake M ∧
      ∀ {v : Voice} {r}, v.OK (u.star p).toTake r → ∀ w,
        WInput .base (u.star p).toTake M.lo (v.song (u.star p).toTake w)
          (fun t => Real.exp (v.ν * (u.star p).rates.κ * t)) := by
  obtain ⟨R, hR⟩ := MusicAPI.plays h hp
  obtain ⟨_, hhi⟩ := ((h.dress.primed hp).rendered.exists_vocal).exists
  obtain ⟨_, hlo⟩ := hhi.exists
  obtain ⟨_, hM, -⟩ := hlo 1 one_pos
  have hw : (u.star p).rates.Weights := hM.built.ok.aligned.valid.weights
  obtain ⟨_, hlo, hc⟩ := (hhi.and (clears_eventually hR.pos hw)).exists
  obtain ⟨M, hM, _, rfl, -⟩ := hlo 1 one_pos
  refine ⟨M, hM, fun {v r} hv => ?_⟩
  have sings : Singing (u.star p).toTake R v := hR.ordinary hv hp
  exact sings.input fun w => hc.self_of_nhds _ (sings.support w)

theorem stillAPI [RegularityAPI] : StillAPI where
  metric h hp hz := by
    obtain ⟨M, hM, -⟩ := backing h hp
    exact decode_cd (hM.sounds.away.std_contDiffAt (inside hM.built hz))
  voice {u p z _ _} h hp hv hz w := by
    obtain ⟨M, hM, hi⟩ := backing h hp
    have mem := inside hM.built hz
    have hu := hM.sounds.away.std_contDiffAt mem
    have hv := (hM.sounds_song (hi hv w)).away.std_contDiffAt mem
    have hd : ContDiffAt ℝ (∞ + 1) decode ((u.star p).u.uncurry z) := decode_cd contDiffAt_id
    exact ((hd.fderiv_right le_rfl).comp _ hu).clm_apply hv

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.stillAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
