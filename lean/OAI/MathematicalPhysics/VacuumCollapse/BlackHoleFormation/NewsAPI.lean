module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.News
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Tools for coordinates

The chart does give coordinates (image open, formulas for the inverse).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

open Set Filter SmoothBranching.News.Power
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {D : Set X} {n : X → News}

public lemma PulseFamily.schwartz (h : PulseFamily D n) {z} (hz : z ∈ D) :
    (n z).Schwartz :=
  (h.smooth z hz).schwartz (h.compactTime hz)

public lemma PulseFamily.tendsto (h : PulseFamily D n) {z} (hz : D ∈ 𝓝 z) :
    Tendsto (fun x => n x - n z) (𝓝 z) newsSmall := by
  have hz' := mem_of_mem_nhds hz
  have sn := h.schwartz hz'
  refine tendsto_newsSmall.mpr ⟨?_, fun k w ε hε => ?_⟩
  · filter_upwards [hz] with x hx
    exact (h.schwartz hx).sub sn
  · obtain ⟨R, hR⟩ := h.support
    refine News.Control.eventually_confined (a := -R) (b := R) ?_ ?_ k w hε
    · intro p hp
      simpa only [Function.uncurry_apply_pair, sub_self] using!
        (((tendsCAt_const (tendsto_id (x := 𝓝 z))).prodMk tendsCAt_id).andThen
          (h.cd z hz' p hp).tendsCAt).sub (sn.angular p hp).cd.tendsCAt
    · filter_upwards [hz] with x hx p hp
      have ht := (lt_of_not_ge (mt abs_le.mp hp)).le
      rw [Pi.sub_apply, hR x hx p ht, hR z hz' p ht, sub_self]

public lemma newsSmall_le_nhds : newsSmall ≤ 𝓝 0 := by
  apply tendsto_id'.mp
  refine tendsto_pi_nhds.mpr fun p => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_newsSmall_schwartz, eventually_newsSmall_control 0 0 (half_pos hε)]
    with f hf hc
  rw [Pi.zero_apply, dist_zero_right, id_eq, hf.degree p]
  by_cases hp : sp p = 0
  · simpa only [hp, dir_zero, hf.zero, norm_zero]
  · apply lt_of_le_of_lt _ (half_lt_self hε)
    have m : tx (p 0) (dir (sp p)) ∈ NP.cyl := by
      change rad (sp _) = 1; rw [sp_tx]; exact rad_dir hp
    simpa using hc [] le_rfl _ m

/-- In particular, the image is open for the Schwartz topology, and coordinates unique. -/
public lemma PulseFamily.coordinates (h : PulseFamily D n)
    (ho : IsOpen D) (L : News →L[ℝ] X) (a : X)
    (hL : ∀ z ∈ D, L (n z) = a + z)
    {U : Set News} (hU : NewsOpen U) :
    let P := D ×ˢ {s ∈ U | L s = 0}
    let F := fun x : X × News => n x.1 + x.2
    let G := fun f : News => (L f - a, f - n (L f - a))
    NewsOpen (F '' P) ∧ InvOn G F P (F '' P) := by
  intro P F G
  have right (f) : F (G f) = f := add_sub_cancel _ _
  have left : LeftInvOn G F P := by
    rintro ⟨z, s⟩ ⟨hz, -, hLs⟩
    simp [G, F, hLs, hL z hz]
  refine ⟨?_, left, fun f _ => right f⟩
  rintro _ ⟨⟨z, s⟩, ⟨hz, hs, hLs⟩, rfl⟩
  change z ∈ D at hz
  change L s = 0 at hLs
  refine ⟨(h.schwartz hz).add (hU s hs).1, ?_⟩
  have tl : Tendsto L newsSmall (𝓝 0) := by
    simpa using (L.continuous.tendsto 0).mono_left newsSmall_le_nhds
  have tz : Tendsto (fun f => z + L f) newsSmall (𝓝 z) := by simpa using tl.const_add z
  have ts : Tendsto (fun f => f - (n (z + L f) - n z)) newsSmall newsSmall :=
    tendsto_newsSmall_sub tendsto_id ((h.tendsto (ho.mem_nhds hz)).comp tz)
  filter_upwards [tz.eventually (eventually_mem_set.mpr (ho.mem_nhds hz)),
    ts.eventually (hU s hs).2] with f hzf hsf
  refine ⟨(z + L f, s + (f - (n (z + L f) - n z))), ⟨hzf, hsf, ?_⟩, ?_⟩
  · simp only [map_add, hLs, map_sub, hL _ hzf, hL _ hz]
    abel
  · simp only [F]
    abel

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
