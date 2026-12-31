module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.TwinTest.TwinTest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools

/-!
# Twin-test transfer

A fixed finite-window strict test (in-chamber forcing through two channels);
hence open under local-uniform perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.TwinTest

set_option autoImplicit false

open Set Filter Bichar Geometry World
open scoped Topology Matrix.Norms.Elementwise

public theorem stable [TubeAPI] {ι : Type} {l : Filter ι} {G : ι → Met} {g : Met}
    {u : ι → unitInterval} {d : unitInterval} {D : ℝ}
    (h : TwinTest g d D)
    (hg : Geometry.Setup g rim stop)
    (lim : TendstoLocallyUniformlyOn G g l (shell rim stop))
    (ev : ∀ᶠ i in l, Geometry.Setup (G i) rim stop)
    (hd : Tendsto u l (𝓝 d)) :
    ∀ᶠ i in l, TwinTest (G i) (u i) D := by
  unfold TwinTest at h ⊢
  rw [← tube_univ] at h lim ⊢
  refine ev_all_ultra fun v hv x => ev_all fun y => ev_all fun z => ?_
  rw [Ultrafilter.eventually_imp]; intro tx
  rw [Ultrafilter.eventually_imp]; intro ty
  rw [Ultrafilter.eventually_imp]; intro tz
  rw [Ultrafilter.eventually_imp]; intro c₁
  rw [Ultrafilter.eventually_imp]; intro c₂
  have slot {x : ι → V 4} {t} (ht : ∀ᶠ i in v, x i 0 = t)
      (hx : ∀ᶠ i in v, x i ∈ tube rim stop univ) : ∃ a : V 4, a 0 = t ∧ Tendsto x v (𝓝 a) := by
    have hs : ∀ᶠ i in v, x i ∈ tube rim stop {t} :=
      (ht.and hx).mono fun _ h => ⟨h.1, h.2.2⟩
    obtain ⟨a, ha, h⟩ := compact_lim (isCompact_tube isCompact_singleton) hs
    exact ⟨a, ha.1, h⟩
  obtain ⟨p, hp, lx⟩ := slot tx (c₁.mono fun _ hi => hi.left_mem)
  obtain ⟨q, hq, ly⟩ := slot ty (c₁.mono fun _ hi => hi.right_mem)
  obtain ⟨r, hr, lz⟩ := slot tz (c₂.mono fun _ hi => hi.right_mem)
  have a := hg.causal_limit isClosed_univ (window_mono lim hv) (ev.filter_mono hv) c₁ lx ly
  have b := hg.causal_limit isClosed_univ (window_mono lim hv) (ev.filter_mono hv) c₂ ly lz
  have val := tendsto_pi_nhds.mp ly (Fin.succ 2)
  rcases h p q r hp hq hr a b with ⟨high, ne⟩ | ⟨low, ne⟩
  · exact ((val.eventually (lt_mem_nhds high)).and ((hd.mono_left hv).eventually_ne ne)).mono
      fun _ => Or.inl
  · exact ((val.eventually (gt_mem_nhds low)).and ((hd.mono_left hv).eventually_ne ne)).mono
      fun _ => Or.inr

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.TwinTest
