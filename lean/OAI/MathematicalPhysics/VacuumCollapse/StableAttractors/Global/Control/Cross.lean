module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Generator -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Crossing a compact cut (`[V] Q5.1`)

Theorem `cross`: local continuation on a neighborhood of the cut,
with finite derivative loss (classical regularity version). See
`Front.crossing` for the heart of the proof, shared with the rank argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Set

-- begin internal

section
open Correction Wave ER Filter Topology

variable {Λ t : ℝ} {n : ℕ} {U : Set (X 3)} {F : Front Λ n}

theorem Front.traces_of_reg (h : COn (↑(n+4 : ℕ)) F.g F.W) : F.Traces t := by
  intro x hx
  have hg := h _ hx
  have hp (i : Fin 4) : CAt (↑(n+3 : ℕ)) (pd i F.g) (X.cons t x) :=
    hg.pd i (by norm_cast)
  exact ⟨CAt.hAt ((cAt_cons t x).thenPost hg), fun i =>
    CAt.hAt ((cAt_cons t x).thenPost (hp i))⟩

namespace Shelter
variable {A : Generator Λ t n U} {C : Loc.Harm} {x : X 3} (h : Shelter F A C x)
include h

/-- Return to original coordinates, fixing the base control. -/
theorem old :
    let G := pullMetric C.Y (A.out 0).g
    ∀ᶠ y in 𝓝 (X.cons t x), t < y 0 →
      CAt (level n) G y ∧ Temporal (G y) ∧
      Loc.Einstein Λ G y ∧ (F.d y ≤ 0 → G y = F.g y) := by
  intro G
  have v := tendsto_const_nhds (x := (0 : Knob n U)) |>.prodMk_nhds h.y_tendsto
  have he : ∀ᶠ y in 𝓝 (X.cons t x), t ≤ y 0 → F.d y ≤ 0 → G y = F.g y := by
    filter_upwards [h.left, v.eventually h.agree] with y hy e hs hd
    have hpre : F.d (C.F (C.Y y)) ≤ 0 := by rw [hy.inverse]; exact hd
    have eq : (A.out 0).g (C.Y y) = C.H (C.Y y) := e (hy.side.mpr hs) hpre
    unfold G pullMetric
    rw [eq]
    exact hy.iso.pull
  have hm : ∀ᶠ y in 𝓝 (X.cons t x), MetricAt (level n) (A.out 0).g (C.Y y) := by
    filter_upwards [v.eventually (A.eventually_ready A.zero (X.cons_zero t x))] with y hy
    exact ⟨(A.high_g A.zero).cAt (by unfold level; omega),
      .of_forall fun _ => unpack_swap _, hy.temp.lorentz.det⟩
  have l := h.left.self_of_nhds
  have hc : TemporalAt (level n) G (X.cons t x) :=
    TemporalAt.of_metricAt (hm.self_of_nhds.pull l.reg l.iso.det)
      (by rw [he.self_of_nhds (by simp) h.cut.le]; exact F.temporal _ h.mem)
  filter_upwards [h.left, hm, hc.eventually (by simp), v.eventually h.vacuum, he]
    with y hy ht hc hv he hs
  refine ⟨hc.smooth, hc.temporal, ?_, he hs.le⟩
  have hl' : (2:ℕ∞) ≤ level n := F.width (by decide)
  have ev : ric (A.out 0).g (C.Y y) = Λ • (A.out 0).g (C.Y y) := hv (hy.strict.mpr hs)
  unfold Loc.Einstein G
  rw [ric_pull (ht.lower hl')
    (hy.reg.lower (add_le_add_left hl' 1)) hy.iso.det, ev, Mat.smul_pull]
  rfl

end Shelter
end

-- end internal

/-- Correct across a slice, then evolve in harmonic coordinates and return
to the original coordinates. Here `d ≤ 0` is the pre (known vacuum) side. -/
public theorem cross {k : ℕ} (hk : 200 ≤ k) {Λ t : ℝ}
    {K : Set (X 3)} (hK : IsCompact K) (hπ : ∀ x ∈ K, ‖x‖ < 3)
    {g : X 4 → Mat 4} {d : X 4 → ℝ} {U : Set (X 4)} (hU : IsOpen U)
    (hcut : ∀ x ∈ K, X.cons t x ∈ U ∧ d (X.cons t x) = 0)
    (hreg : COn k g U) (htem : ∀ p ∈ U, Temporal (g p))
    (hv : ∀ p ∈ U, d p ≤ 0 → ric g p = Λ • g p)
    (hd : COn 2 d U)
    (hn : ∀ p ∈ U, d p = 0 →
      Lightlike (g p) dtCov (-(g p).inv.mv (fun i => pd i d p))) :
    ∃ W ⊆ U, IsOpen W ∧ (∀ x ∈ K, X.cons t x ∈ W) ∧
    ∃ G : X 4 → Mat 4, ∀ p ∈ W, t < p 0 →
      CAt (↑(k - 30 : ℕ)) G p ∧ Temporal (G p) ∧ ric G p = Λ • G p ∧
      (d p ≤ 0 → G p = g p) := /-impl-/ by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+4 := ⟨k-4, by omega⟩
  let F : Front Λ n :=
    ⟨U, hU, g, d, by omega, htem, fun _ hp => (hreg _ hp).hAt, hv, hd, hn⟩
  have ht : F.Traces t := Front.traces_of_reg hreg
  obtain ⟨_, A, C, H⟩ := Front.crossing ht hK hcut (o := 0)
    (fun x hx => by simpa using hπ x hx)
  let G := pullMetric C.Y (A.out 0).g
  let S := {p | t < p 0 →
    CAt (level n) G p ∧ Temporal (G p) ∧
    Loc.Einstein Λ G p ∧ (d p ≤ 0 → G p = g p)}
  refine ⟨U ∩ interior S, inter_subset_left, hU.inter isOpen_interior,
    fun x hx => ⟨(hcut x hx).1, mem_interior_iff_mem_nhds.mpr (H x hx).old⟩, G, ?_⟩
  intro p hp ht
  have hs := interior_subset hp.2 ht
  refine ⟨hs.1.of_le ?_, hs.2⟩
  exact_mod_cast (by unfold level; omega : n+4-30 ≤ level n)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control
