module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectTemplate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Comparisons of patterns

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Patterns

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Topology

open SmoothBranching
variable {N : ℕ} {F G H : Patterns N} {u : Tilt N} {a b : ℝ}

lemma Close.raise (h : F.Close G a) (hle : a ≤ b) : F.Close G b :=
  ⟨fun z hz => (h.f_est z hz).trans hle, fun z hz => (h.A_est z hz).trans hle⟩

lemma Close.joinEst (h : F.Close G a) (h' : G.Close H b) (hf : F.Reg) (hg : G.Reg)
    (hh : H.Reg) : F.Close H (a+b) where
  f_est z hz := by
    rw [← sub_add_sub_cancel F.f G.f H.f]
    exact (jnorm_add ((hf.f_cd z hz).sub (hg.f_cd z hz))
      ((hg.f_cd z hz).sub (hh.f_cd z hz))).trans (add_le_add (h.f_est z hz) (h'.f_est z hz))
  A_est z hz := by
    rw [← sub_add_sub_cancel F.A G.A H.A]
    exact (jnorm_add ((hf.A_cd z hz).sub (hg.A_cd z hz))
      ((hg.A_cd z hz).sub (hh.A_cd z hz))).trans (add_le_add (h.A_est z hz) (h'.A_est z hz))

lemma Reg.afterTilt (h : F.Reg) (hs : u.Small) : (F.tilt u).Reg := by
  have hbox : MapsTo u.map (box 3) (box N) := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    have h1 : ‖p.2‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hp.2
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (norm_add_le u.p (u.L p.2)).trans ?_
    apply (add_le_add hs.1 (u.L.le_opNorm _)).trans
    have := mul_le_mul hs.2 h1 (norm_nonneg _) (by norm_num)
    linarith
  let g (p : (ℝ × V 3) × V 3) := (u.map p.1,p.2)
  have hm : MapsTo g (panel 3) (panel N) := fun _ hp => ⟨hbox hp.1,hp.2⟩
  have hd {k} : ContDiff ℝ k g :=
    (contDiff_fst.fst.prodMk
      (contDiff_const.add (u.L.contDiff.comp contDiff_fst.snd))).prodMk contDiff_snd
  exact ⟨fun z hz => (h.f_cd _ (hm hz)).comp z hd.contDiffAt,
    fun z hz => (h.A_cd _ (hm hz)).comp z hd.contDiffAt,
    fun _ hw => h.A_unit _ (hbox hw)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Patterns
