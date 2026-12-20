module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Plan
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Mesh
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-! EI via the threshold criterion. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation.Cell
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Energy
open scoped RealInnerProductSpace Topology

universe w
variable {L : Type w} [RankLat L] {D : Type} [Fintype D] [DecidableEq D]
variable {c : Cell L D} {β : Beta} {e : QEuler D}


lemma xy (g : HMat D) (y x : D × Fin 4 → ℝ) :
    (β.xy y x).dot (β.realify g) =
    ⟪g.mat * (QMat.split D).vec x, (QMat.split D).vec y⟫ := by
  rw [β.xy_dot, real_inner_comm]
  have h := β.realify_quad g (y+x)
  rw [map_add, HMat.quad_add, Form.quad, map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply, Form.bilin_self, Form.bilin_self,
    β.realify_quad, β.realify_quad, Form.bilin_comm _ x y] at h
  linarith

lemma twist {Y : HMat D} {T : F L} (h : c.Problem β e Y T)
    {y : D × Fin 4 → ℝ} (hy : ((QMat.split D).vec y).cov ≤ Y)
    (x : D × Fin 4 → ℝ) (p : FChain L) (i : p.ι) :
    ∃ v : QCol D,
      β.val * (p.mass i * ((β.xy y x).dot ((c.realify β).means p i))^2) ≤
      c.rebate β ((QMat.split D).vec x) Y v (p.hi i) -
        c.rebate β ((QMat.split D).vec x) Y v (p.lo i) := by
  let k := (β.xy y x).dot ((c.realify β).means p i)
  obtain ⟨v,hv⟩ := h.solve ((β.val * k) • (QMat.split D).vec y)
  have le : β.val⁻¹ * Y.quad v ≤ β.val * k^2 := by
    rw [inv_mul_le_iff₀ β.pos]
    calc
      _ ≤ (β.val * k)^2 / 1 := Problem.cost zero_lt_one (by rwa [one_smul]) hv
      _ = _ := by ring
  have mass : 0 ≤ p.mass i := sub_nonneg.mpr (len_mono (p.le i))
  use v
  rw [rebate, rebate, hv, real_inner_smul_right, real_inner_smul_right,
      ← xy (β := β), ← xy (β := β), sub_sub_sub_comm, ← mul_sub, ← mul_sub, ← map_sub]
  rw [show β.realify (c.d.deg (p.hi i)) - β.realify (c.d.deg (p.lo i)) =
      p.mass i • (c.realify β).means p i from ((c.realify β).mass_smul_means p i).symm,
      map_smul, smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_right le mass
  unfold FChain.mass at hh ⊢
  linarith

public theorem threshold (kb : KnotTheorem.{w}) (hb : c.Base) (hf : c.Fit β)
    (he : e.IsSymm) (hd : c.Dual β e) :
    (c.realify β).ThresholdBound (β.qe e) := by
  rintro ⟨⟨⟩, y⟩ ε hε X T hT δ hδ
  have hx : X.PD := (Form.pd_one.smul hε).add' (β.sq_nonneg y)
  let Y := β.ease X
  have hy : ((QMat.split D).vec y).cov ≤ Y := by
    rw [← β.ease_sq]
    exact β.ease_monotone (le_add_of_nonneg_right (Form.pd_one.smul hε).nonneg)
  have h := hb.problem hf hd hT hx
  refine ⟨T, _, by simpa, (dist_self _).trans_lt hδ, ?_⟩
  rw [realify_test]
  rintro P ⟨⟨⟩, x⟩
  refine ⟨Set.univ, dense_univ, ?_⟩
  intro p hp
  have hp' : ∀ i, p.hi i = ⊤ ∨ ∃ r, p.hi i = cut P r := by simpa using hp
  let z := (QMat.split D).vec x
  obtain ⟨u,hu⟩ := h.solve ((2:ℝ)⁻¹ • z)
  choose v hv using twist h hy x p
  let J (p : Position D) := (c.d.fd T).quad p.1 + p.2 * len T
  have cj : Continuous J := by unfold J; fun_prop
  have ht := hb.ebase.adm h.charge
  rw [β.probe_k, Probe.mk_xy]
  change (β.sq x).dot _ + β.qe e X (β.sq x) + _ ≤ (β.sq x).dot _
  rw [fd_realify β ht, fd_realify β (show c.d.Adm P from h.adm),
    β.sq_dot, β.sq_dot, β.realify_quad, β.realify_quad,
    β.qe_apply, he _ _, β.ease_sq, add_comm ((c.d.fd T).quad _), Finset.mul_sum]
  refine le_trans ?_ (h.mesh kb hp' hu (Set.finite_singleton 0) True (by simp)
    v (by simp) cj ?_)
  · simp only [J, zero_mul, add_zero]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => hv i)
  · intro w
    refine ⟨T, (hb.subdegree _).finReg h.charge, ?_, ?_, fun _ => rfl⟩
    · simp [hb.fd_h ht, J]
    · rw [displ_self]
      simp [MeasureTheory.ae_iff]

end OAI.NumberTheory.BSD.RADCOM.Variation.Cell
