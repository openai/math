module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Letter
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Ready
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Readiness on the gateway letter
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [BareTheory.{1}] [Coh.ChartTheory]

namespace Letter
variable {E : Engine} (L : Letter E) [E.F.toMap.Here]
variable {φ : CoreAction E.W E.G} [φ.Optimal] {M : Rig E.F E.L φ}


private theorem offset_V (x) (z) :
    L.offset (.V x z) = (z.lim E.U).R * (-L.g.quad x) := by
  rw [offset, probe, WaveCfg.effective_V, Quat.translate, mul_neg]
  generalize z.lim E.U = a
  -- As in C10/Qry/Zone.lean: scalar multiplication scales covariance.
  have h : QMat.scalar a.s * (QMat.scalar a.s).adj = a.R • 1 := by
    rw [QMat.adj_scalar, ← QMat.scalar_mul, Quaternion.self_mul_star, QMat.scalar_real, a.normSq_s]
  have k : (x * QMat.scalar a.s).cov = a.R • x.cov := by
    apply HMat.ext
    change x * QMat.scalar a.s * (x * QMat.scalar a.s).adj = a.R • (x * x.adj)
    rw [QMat.adj_mul, QMat.mul_assoc, ← QMat.mul_assoc (QMat.scalar a.s), h,
      QMat.smul_mul, QMat.one_mul, QMat.mul_smul]
  rw [← HMat.inner_cov,k,real_inner_smul_right,HMat.inner_cov]

private theorem ready_sites (h : E.r.Ready M) (x) :
    ∃ c, M.Ready c (E.r.wordPack (0 : L.C → E.Mode))
      (fun z => E.r.wordObj (L.cfg (.V x z))) := by
  unfold Realize.wordPack Realize.wordObj Finset.ten
  induction (Finset.univ (α := L.C)).toList with
  | nil => exact ⟨_, M.one⟩
  | cons i l ih =>
    obtain ⟨_,k⟩ := ih
    obtain ⟨_,j⟩ := h.ready (pad L.a x i ())
    simp only [List.map_cons, List.prod_cons]
    exact ⟨_,j.mul k⟩

private theorem ready_whole (h : E.r.Ready M) (x) :
    ∃ c, M.Ready c (E.packs L.s.y (0 : L.C → E.Mode) 0)
      (fun z => E.whole L.s.y (L.cfg (.V x z)) (L.offset (.V x z))) := by
  obtain ⟨_,k⟩ := L.ready_sites h x
  have t := k.mul (M.blank (E.external.nl L.s.y))
  rw [packs, Pack.shift_zero]
  simp_rw [offset_V]
  exact ⟨_,t.shift _⟩

theorem ready (h : E.r.Ready M) : L.realize.Ready M where
  ready x := by
    obtain ⟨_,t⟩ := L.ready_whole h x
    change ∃ c, M.Ready c (E.pack L.s 0 (L.offset .blank)) _
    rw [offset_blank]
    exact ⟨_, t.slice (L.live.pack_ok (E.atBlank _) (fun _ => trivial) _)
      (L.live.ok (L.at_cfg (.V x 1)) _)⟩

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
