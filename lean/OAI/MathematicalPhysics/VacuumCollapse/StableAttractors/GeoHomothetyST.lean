module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature

/-!
# Scaling spacetimes

Constant rescaling, preserving regularity and scaling Kretschmann.
Homotheties are isometries after such a rescaling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open Set

variable {S T : ST} {k : ℕ∞} {r : ℝ}

namespace ST

theorem metric_scale (c : Chart 4 S) :
    c.metric (S.scale r).g = r ^ 2 • c.metric S.g := by
  funext x
  exact Mat.smul_pull _ _ _

theorem Regular.scale (hs : S.Regular k) (hr : 0 < r) :
    (S.scale r).Regular k where
  good := hs.good
  oriented p hp := (hs.oriented p hp).smul (pow_pos hr _)
  metric c hc := by
    rw [metric_scale (S := S)]
    exact cNear_const.smul (hs.metric c hc)
  orient c hc x hx := by
    obtain ⟨v, hv⟩ := hs.orient c hc x hx
    refine ⟨v, ?_⟩
    rw [metric_scale (S := S)]
    exact hv.mono fun _ => (timelike_smul (pow_pos hr 2)).mpr

end ST

theorem Chart.RepMetric.scale {c : Chart 4 S} {G}
    (hg : c.RepMetric k S.g G) (hr : 0 < r) :
    c.RepMetric k (S.scale r).g (r ^ 2 • G) := by
  rw [Chart.repMetric_iff] at hg ⊢
  rw [ST.metric_scale]
  exact ⟨fun _ hx => congrArg (r ^ 2 • ·) (hg.1 hx),
    fun x hx => (hg.2 x hx).smul (pow_pos hr 2).ne'⟩

namespace ST

theorem Regular.kretsch_scale (hs : S.Regular 2) (hr : 0 < r)
    {p : S} (hp : p ∈ S.pts) :
    (S.scale r).kretsch p = r⁻¹ ^ 4 * S.kretsch p := by
  obtain ⟨c, hc, hp⟩ := hs.good.cover p hp
  have hc' := hs.good.isChart hc
  have hv := hs.good.valid hc
  have hg := hs.repMetric hc'
  have hck : S.IsChart 2 c := hc'.of_le (by decide)
  rw [(hs.scale hr).kretsch_chart hck hp ((hg.scale hr).rep_coord hv hp),
    hs.kretsch_chart hck hp (hg.rep_coord hv hp), StableAttractors.kretsch_scale hr.ne']
  rfl

theorem future_scale (hr : 0 < r) {p : S} {v} :
    (S.scale r).Future p v ↔ S.Future p v :=
  future_smul (pow_pos hr _)

theorem lightlike_scale (hr : 0 < r) {p : S} {v} :
    (S.scale r).Lightlike p v ↔ S.Lightlike p v :=
  lightlike_smul (pow_pos hr _)

namespace Homothety

variable {f : S → T}

theorem lightlike (hf : S.Homothety T r f) (hs : S.Regular k) (ht : T.Regular k)
    {p : S} (hp : p ∈ S.pts) {v} (hv : S.Lightlike p v) :
    T.Lightlike (f p) ((S.diff T.toAtlas f p).mv v) :=
  ((hf.emb.isoAt hp).lightlike_iff (hs.scale hf.pos) ht hp).mpr
    ((lightlike_scale hf.pos).mpr hv)

theorem kretsch_eq (hf : S.Homothety T r f) (hs : S.Regular 2) (ht : T.Regular 2)
    {p : S} (hp : p ∈ S.pts) :
    T.kretsch (f p) = r⁻¹ ^ 4 * S.kretsch p :=
  ((hf.emb.isoAt hp).kretsch (hs.scale hf.pos) ht hp).symm.trans (hs.kretsch_scale hf.pos hp)

theorem inverse (hf : S.Homothety T r f) (hs : S.Regular 1) (ht : T.Regular 1)
    {g : T → S} (hg : LeftInvOn g f S.pts) :
    T.Homothety S r⁻¹ g where
  pos := inv_pos.mpr hf.pos
  onto _ hp := ⟨_, hf.emb.emb.maps hp, hg hp⟩
  emb := by
    have he := hf.emb.inverse (hs.scale hf.pos) ht hf.onto hg
    refine ⟨he.emb, ?_, ?_⟩
    · intro q hq
      have h : r ^ 2 • T.pull S.toAtlas g S.g q = T.g q :=
        (Mat.smul_pull _ _ _).symm.trans (he.metric hq)
      change _ = r⁻¹ ^ 2 • T.g q
      rw [← h, inv_pow, inv_smul_smul₀ (pow_pos hf.pos _).ne']
    · intro q hq v hv
      exact (future_scale hf.pos).mp
        (he.future q hq v ((future_scale (inv_pos.mpr hf.pos)).mp hv))

end Homothety
end ST

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
