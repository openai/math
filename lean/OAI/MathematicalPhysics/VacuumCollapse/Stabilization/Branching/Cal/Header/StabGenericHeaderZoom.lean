module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header

/-!
# Strong station movement in red zoom coordinates

Apply the zoom convergence result: the baseline metric and sheet convergence
are automatic, on a region in chamber I that contains the reference sheet.
Thus it suffices to track higher regularity at the red ray, and convergence
of rates and slot frames.
-/

set_option autoImplicit false
public section

open scoped SmoothBranching.Ultra.UPar
open SmoothBranching

open Filter Set SmoothBranching.Geometry Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra
open scoped Topology Matrix.Norms.Elementwise

variable [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Show φ.θ}

/-- Match the geometry of the I sheet to red zoom coordinates. -/
lemma matched_show (hd : Header φ r s.site.shell) (h : s.Framed) :
    s.site.shell.sheet.Matched s.site.i s.site.P s.site.shell.src s.site.shell.sink
      s.rates s.ref.s :=
  hd.matched (by rw [show s.site.shell.P = s.P from h.period]; exact h.aligned) h.red h.high

lemma zoomLimit [HeaderStrong] [Sheet.ZoomGentleAPI] {σ : Hy (Show φ.θ)}
    (hd : Header φ r s.site.shell) (h : s.Framed) (family : Ev σ.Framed)
    (strong : StrongShell φ uf (fun _ => σ.site.shell) s.site.shell)
    (red : ∀ t, TendsCAt (φ.θ.a + 20 : ℕ) uf (fun _ => σ.site.i) s.site.i ((s.ref.s t).pt t))
    (rates : Near (𝓝 s.rates) σ.rates)
    (slots : TendsCOn 5 uf (fun _ => σ.ref.s) s.ref.s univ) :
    Sheet.ZoomLimit σ.site.shell.sheet σ.site.i σ.rates σ.ref.s
      s.site.shell.sheet s.site.i s.site.shell.sink s.rates s.ref.s := by
  let U := {z : V 4 | rad (sp z) < Sector.R}
  have uo : IsOpen U := isOpen_lt (continuous_rad.comp continuous_sp) continuous_const
  have reg {t : Show φ.θ} (ht : Header φ r t.site.shell) (z : V 4) (hz : z ∈ U) :
      Bichar.Regular t.site.i z :=
    ht.setting.setup.regular z ⟨rad_nonneg _, le_of_lt hz⟩
  have hd' := hd.strong' strong
  refine (hd.matched_show h).zoomLimit (U := U) ?_ ?_ ?_ ?_ red ?_ rates slots
  · filter_upwards [hd', family, strong.same_P] with i hi hf he
    change σ.site.P = s.site.P at he
    exact he ▸ ⟨_, _, hi.matched_show hf⟩
  · intro t x _
    change rad _ < Sector.R
    rw [Sheet.sp_pt, hd.setting.valid.rad_phase]
    exact (hd.setting.inside ..).2
  · refine ⟨uo, reg hd, fun z hz => ?_, fun z _ =>
      (strong.chamber_i z trivial).of_le (by exact_mod_cast Nat.zero_le _)⟩
    filter_upwards [tendsto_fst.eventually hd', tendsto_snd.eventually (uo.eventually_mem hz)]
      with y hy hz
    exact reg hy _ hz
  · have n : 2 ≤ φ.j := by upar at hd.farm.turf.tower
    exact fun z _ => (strong.chamber_i z trivial).of_le (by exact_mod_cast n)
  · have n : 1 ≤ φ.θ.G := by upar at hd.farm.turf.tower
    exact fun z hz => ((hd.faceConvergence' strong).sheet z hz).of_le (by exact_mod_cast n)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header
