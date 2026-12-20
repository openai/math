module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Jump
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Rays
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.HMat.Cone

/-!
# Regularity of the endpoint rank gap

For each x use a jump from K to T of size a‖x‖² at raw width zero.
By the endpoint spot values this tests a matrix

  adjusted = M + a * rank(K) * identity.

By ray monotonicity (w=0) the matrix is order-reversing in the PSD
order. It has Lipschitz trace, so is Lipschitz because PSD spans.
Right derivatives in spanning directions give the gradient identity.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology
open scoped RealInnerProductSpace

variable {D : Type} [Finite D]

lemma psd_spans : Spans {Y : HMat D | 0 ≤ Y} where
  smul_mem hy ht := Set.mem_ofPred.mpr <| smul_nonneg ht hy
  span := by
    apply top_unique
    intro y _
    rw [← sub_sub_cancel (‖y‖ • 1) y]
    exact Submodule.sub_mem _
      (Submodule.subset_span (smul_nonneg (norm_nonneg y) HMat.posDef_one.nonneg))
      (Submodule.subset_span (sub_nonneg.mpr y.le_norm_smul_one))

variable {s : Kit} {Ω : Samples} {C : Type} {a : D → C}
  (S : Stage s Ω a) (K T : S.Tpl) (M : HMat D → HMat D)

def corrected (Z : HMat D) : HMat D :=
  M Z + ((s.a : ℝ) * S.ρ Z K) • 1

variable {S K T M} [s.Law] [s.CostLimit]

lemma anti_corrected (hle : K ≤ T) {Y Z : HMat D} (hy : Y ∈ S.dom) (hyz : 0 ≤ Z - Y)
    (hy' : EndAt S K T Y (M Y)) (hz' : EndAt S K T Z (M Z)) :
    corrected S K M Z ≤ corrected S K M Y := by
  rw [HMat.le_iff]
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have : Nonempty D := by
    by_contra hempty
    exact hx (QMat.ext fun i => (hempty ⟨i⟩).elim)
  have hz := S.mem_dom_of_le hy (sub_nonneg.mp hyz)
  have hl : 0 < (s.a : ℝ) * ‖x‖ ^ 2 :=
    mul_pos (by exact_mod_cast s.pos) (pow_pos (norm_pos_iff.mpr hx) _)
  have hp : (Pens.empty (L := S.Tpl)).Nonneg := fun i => i.elim
  have h := S.jumpLim_anti hp hl hy hle hle x 0 0 hyz
  rw [QMat.mul_zero, add_zero, HMat.quad_zero, mul_zero, sub_zero, add_sub_cancel,
    S.jumpLim_empty hz x hle hz', S.jumpLim_empty hy x hle hy'] at h
  simp only [corrected, HMat.add_quad, HMat.smul_quad, HMat.one_quad]
  linear_combination h

lemma lip_M (h : EndpointIn S K T M) : LipAt M 0 := by
  have hc : LipAt (fun Z => (s.a : ℝ) * S.ρ Z K) 0 :=
    (LipAt.const _).mul ((S.locallyLipschitzOn_ρ K).lipAt
      (S.isOpen_dom.mem_nhds S.zero_mem_dom))
  suffices LipAt (corrected S K M) 0 by
    simpa [corrected] using this.sub (hc.smul (LipAt.const (1 : HMat D)))
  have ht : LipAt (fun Z => (corrected S K M Z).tr) 0 := by
    simp only [corrected, HMat.tr_add, HMat.tr_smul]
    exact h.traceLip.add (hc.mul (LipAt.const _))
  apply psd_spans.lipAt_of_drop
    (inter_mem (S.isOpen_dom.mem_nhds S.zero_mem_dom) h.near) ht
  intro y hy z hz hyz
  rw [dist_comm, dist_eq_norm, ← HMat.tr_sub]
  exact HMat.norm_le_tr (sub_nonneg.mpr (anti_corrected h.le hy.1 hyz hy.2 hz.2))

lemma endpoint (h : EndpointIn S K T M) : EndpointOut S K T M := by
  have hl := lip_M h
  let df (Z) := innerSL ℝ (M Z)
  have hld : LipAt df 0 := (innerSL ℝ).lipschitzWith.lipAt.comp hl
  have hc : ∀ᶠ Z in 𝓝 (0 : HMat D), ContinuousAt (S.mass K T) Z :=
    (S.isOpen_dom.eventually_mem S.zero_mem_dom).mono fun _ hz =>
      (S.continuousAt_ρ hz T).sub (S.continuousAt_ρ hz K)
  have hd : ∀ᶠ Z in 𝓝 (0 : HMat D), HasFDerivAt (S.mass K T) (df Z) Z := by
    filter_upwards [hld.eventually, eventually_eventually_nhds.mpr hc,
      eventually_eventually_nhds.mpr h.near] with Z hd hc hn
    exact (psd_spans.strict hc (hn.mono fun _ hn _ hy => hn.deriv hy)
      hd.continuousAt).hasFDerivAt
  exact {
    lip := hl
    reg := {
      diff := hd.mono fun _ hz => hz.differentiableAt
      lip := hld.congr (hd.mono fun _ hz => hz.fderiv.symm)
    }
    grad := hd.mono fun _ hz Y => by rw [hz.fderiv]; rfl
  }

-- Service proof is independent of any other service.
end OAI.NumberTheory.BSD.RADCOM.C10

namespace OAI.NumberTheory.BSD.RADCOM.C10

public theorem endpointService : EndpointService where
  out _ := ⟨endpoint⟩

end OAI.NumberTheory.BSD.RADCOM.C10
