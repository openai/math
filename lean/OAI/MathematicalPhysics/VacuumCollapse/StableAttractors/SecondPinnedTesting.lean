module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Robust
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI

-- internal

/-!
# Slice test for skew

In aligned coordinates on any admissible slice (even a test
slice with the pose ODE only at that time), the metric passes
a finite local compatibility test: the skew is zero. This is the
Taylor constraint that allows robust outflow verification all
the way to the tip.

Thus to verify the augmented guard (at fixed rates) it suffices to
show that pointwise guards persist on symmetric skew-free slices with
nearby jets (`SliceSafe.guard`). For this criterion see
`Third.Wedge.Robust`: `Guards.stable` gives such stability of a given
field, with an unspecified positive tolerance. In the context of
families depending on frequency one may need control of the inverse
tolerance too (see `Base`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate
public section
noncomputable section

section
namespace Focus.Cabin
open scoped Source.Config
open Aug Wedge
open Source Set Filter ER Cyl

variable {c : Source.Config} [c.Ready]

/-- Predicate used to test nearby slices for outflow. -/
structure Slice (c : Config) (D : Drum) (t : ℝ) (g : X 3 → Mat 4) : Prop where
  smooth (x : X 3) (hx : X.cons t x ∈ D.wedge) : CAt (↑(c.N+1)) g x
  temporal (x : X 3) (hx : X.cons t x ∈ D.wedge) : Temporal (g x)
  tracks : skew c D.b g = 0

/-- Slice of aligned tensor. -/
@[expose] def cut (p : Play c) (t : ℝ) := p.aligned ∘ X.cons t

theorem slice_test {p : Play c} {D : Drum} {I : Set ℝ} {t : ℝ}
    (hd : D.Sound) (he : p.D = D.wedge) (hb : p.rates = D.b) (ht : t ∈ I)
    (ho : p.Ok I) (hr : p.Reg I c.W p.path)
    (hs : HasDerivAt p.pose (p.velocity t).pose t) :
    Slice c D t (cut p t) := /-impl-/ by
  let N := c.N+1
  have hn : (N : ℕ∞)+1 ≤ c.W := by unfold N; budget c []
  have hz : CAt ((N : ℕ∞)+1) p.pose t := ((hr.slots t ht).lower hn).fst.fst
  have hv := ho.pose t ht
  have hg (x : X 3) (hx : X.cons t x ∈ D.wedge) :
      TemporalAt N p.tensor (p.phi (X.cons t x)) := by
    have hy : p.phi (X.cons t x) ∈ p.lab I := ⟨_, ⟨by rwa [he], ht⟩, rfl⟩
    exact TemporalAt.of_symm (((hr.g _ hy).lower (le_self_add.trans hn)).tensor)
      (ho.temporal _ hy) (Eventually.of_forall (tensor_symm _))
  have h (x : X 3) (hx : X.cons t x ∈ D.wedge) : TemporalAt N p.aligned (X.cons t x) :=
    Ray.ChartAt.temporalAt (φ := Source.chart p.pose)
      ⟨Source.chart_reg hz hv, Eventually.of_forall (Source.chart_time _),
        (Source.chart_det (hz.lower le_add_self) hv).ne'⟩ (hg _ hx)
  have sl (x : X 3) : CAt N (X.cons t) x :=
    (X.contDiff_cons.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  refine ⟨fun x hx => (h x hx).smooth.comp x (sl x), fun x hx => (h x hx).temporal, ?_⟩
  rw [← hb]
  refine skew_of_pose (hz.lower le_add_self) hv ?_ hs
  have hf : X.cons t focus ∈ D.wedge := by rw [← hd.center]; exact hd.axis_mem_wedge _
  exact hg focus hf

end Focus.Cabin
end

open Aug Focus.Cabin Wedge Set
variable {c : Source.Config} [c.Ready] {p : Play c} {D : Drum}

theorem Aug.Play.Solves.slice_test (hs : p.Solves) (hd : D.Sound) (he : p.D = D.wedge)
    (hb : p.rates = D.b) (t : ℝ) : Slice c D t (cut p t) := /-impl-/
  Focus.Cabin.slice_test hd he hb (mem_univ t) hs.sol.ok hs.sol.reg
    (hs.sol.slots t trivial).fst.fst

variable {ε δ : ℝ}

-- begin internal

omit [c.Ready] in
private theorem apply_tape (hε : 0 ≤ ε) (safe : D.SliceSafe c p.aligned D.wedge ε δ)
    {x} {q : Play c} (hx : x ∈ D.wedge) (hs : Slice c D (x 0) (cut q (x 0)))
    (hclose : ∀ w : List (Fin 3), w.length ≤ c.N+1 →
      ∀ y, X.cons (x 0) y ∈ D.wedge →
      ‖pds w (cut q (x 0)) y - pds w (cut p (x 0)) y‖ ≤ ε) :
    D.GuardsAt δ (q.aligned x) x := by
  have hc : COn (c.N+1) (cut q (x 0)) (X.cons (x 0) ⁻¹' D.wedge) :=
    fun y hy => by simpa using hs.smooth y hy
  rw [← X.cons_tail x]
  refine safe _ _ hc hs.tracks ?_ _ (by simpa)
  intro y hy
  refine ⟨(hs.temporal _ hy).lorentz.symm, ?_⟩
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hε]
  exact fun i => hclose i.1 i.2 y hy

-- end internal

namespace Wedge.Drum.SliceSafe

/-- If guards extend to symmetric aligned slices with nearby
jets, we get the augmented outflow guard. -/
theorem guard (hd : D.Sound) (he : p.D = D.wedge) (hb : p.rates = D.b)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (safe : D.SliceSafe c p.aligned D.wedge ε δ) :
    p.Guard false ε := /-impl-/ by
  intro t q hD hr ho hreg hv hz x hx ht
  subst t
  rw [he] at hx ⊢
  apply GuardsAt.barrier_wedge hd _ hδ hx
  have hs := slice_test hd (hD.trans he) ((hr rfl).trans hb)
    (mem_singleton _) ho hreg hv
  refine apply_tape hε safe (hd.isClosed_wedge.frontier_subset hx) hs ?_
  intro w hw y hy
  exact (hz w (by omega) y (by unfold Stage.slice; rw [he]; exact hy)).le

theorem guards (hd : D.Sound) (he : p.D = D.wedge) (hb : p.rates = D.b)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (safe : D.SliceSafe c p.aligned D.wedge ε δ)
    (hs : p.Solves) : D.Guards p.aligned D.wedge := /-impl-/
  ⟨δ, hδ, fun _ hx => apply_tape hε safe hx (hs.slice_test hd he hb _)
    (fun _ _ _ _ => by simpa using hε)⟩

end Wedge.Drum.SliceSafe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
