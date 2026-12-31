module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeWeb
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Aiming through the old solution

First read the limiting address bijection for an ideal strand. Then,
after fixing a rotation sending some pulse-side targets into the
desired open region on the core side via this bijection, we obtain
cap neighborhoods whose labels are sent into that open region via
propagation along the Cauchy horizon. The size of the caps does not
depend on the later choice of mass, and this strict inclusion is
stable under the perturbations we use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open Set _root_.Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

structure Aim where
  target : Set (V 3)
  cap : ℝ
  safe : Set (V 3)

structure Aim.Pins (x : Aim) (A : V 3 → V 3) : Prop where
  open_safe : IsOpen x.safe
  maps : MapsTo A ({n | rad n = 1} ∩ Metric.cthickening x.cap x.target) x.safe

lemma Aim.Pins.hit {A} {x : Aim} (h : x.Pins A) {n z} (hn : rad n = 1)
    (hz : z ∈ x.target) (d : dist n z ≤ x.cap) : A n ∈ x.safe :=
  h.maps ⟨hn, Metric.mem_cthickening_of_dist_le _ _ _ _ hz d⟩

lemma Aim.Pins.eventually {A} {x : Aim} (h : x.Pins A)
    {B : ℕ → V 3 → V 3}
    (ht : ∀ n, rad n = 1 → Tendsto (fun p : ℕ × V 3 => B p.1 p.2)
      (atTop ×ˢ 𝓝[{n | rad n = 1}] n) (𝓝 (A n))) :
    ∀ᶠ i in atTop, x.Pins (B i) := by
  let K := {n | rad n = 1} ∩ Metric.cthickening x.cap x.target
  have hK : IsCompact K :=
    (isCompact_rad_eq 1).inter_right Metric.isClosed_cthickening
  have : ∀ᶠ i in atTop, ∀ n ∈ K, B i n ∈ x.safe :=
    hK.eventually_forall_within fun n hn =>
      ((ht n hn.1).eventually (h.open_safe.mem_nhds (h.maps hn))).filter_mono
        (prod_mono le_rfl (nhdsWithin_mono n inter_subset_left))
  exact this.mono fun _ hi => ⟨h.open_safe, fun _ => hi _⟩

lemma SphereIso.continuousOn {A} (h : SphereIso A) :
    ContinuousOn A {n | rad n = 1} := by
  obtain ⟨C, hC, f⟩ := h.bounds
  exact (lipschitzOnWith_iff_dist_le_mul (K := ⟨C, hC.le⟩) |>.mpr
    fun _ hn _ hm => (f hn hm).1).continuousOn

open Matrix in
lemma Aim.exists_pins {A} (h : SphereIso A) {R : Mat 3 3} (hR : Rᵀ * R = 1)
    {T S} (ht : IsClosed T) (hs : IsOpen S)
    (hm : MapsTo (fun n => A (R *ᵥ n)) T S) :
    ∃ cap > 0, Aim.Pins ⟨T, cap, S⟩ (fun n => A (R *ᵥ n)) := by
  let X := {n : V 3 | rad n = 1}
  have f : ContinuousOn (fun n => A (R *ᵥ n)) X := by
    refine h.continuousOn.comp
      (continuous_const.matrix_mulVec continuous_id').continuousOn ?_
    intro n hn
    change rad (R *ᵥ n) = 1
    rwa [rad, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hR, vecMul_one]
  have hX : IsCompact X := isCompact_rad_eq 1
  have hk := hX.of_isClosed_subset
    (f.preimage_isClosed_of_isClosed hX.isClosed hs.isClosed_compl) inter_subset_left
  obtain ⟨cap, hc, hd⟩ := Disjoint.exists_cthickenings
    (disjoint_left.mpr (fun _ hn ht => hn.2 (hm ht))) hk ht
  exact ⟨cap, hc, hs, fun _ hn => by_contra fun h => disjoint_left.mp hd
    (Metric.self_subset_cthickening _ ⟨hn.1, h⟩) hn.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
