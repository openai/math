module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Variation
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.Mix.Width
import OAI.NumberTheory.BSD.RADCOM.C13.MixedBasic
import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Graded
import OAI.NumberTheory.BSD.RADCOM.HMat.ElimOrder

/-!
# Two algebraic properties used to prove mixed semistability

Approximation from below on split classes; after multiplying by
marker determinant, affinity along square directions.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix.Frame
open scoped RealInnerProductSpace Topology
open Filter

variable {a : ℕ} {b : Frame a} {Q : HMat ℕ}

theorem OK.elimOn_width (hq : b.OK Q) :
    (Q.elimOn b.mark).Width b.aux := by
  refine ⟨?_, hq.elimOn_on⟩
  exact (hq.allowed.restr b.mark).schur
    ((QMat.Graded.select fun _ => rfl).mul hq.allowed.mat) hq.allowed

/-- Closed properties at the auxiliary energies of split classes below
`Q` hold at `b.energy Q`. -/
theorem OK.energy_induction (hq : b.OK Q) {P : ℝ → Prop}
    (hclosed : IsClosed {x | P x})
    (hsplit : ∀ A B, (Frame.mk (a := a) b.mark ∅).OK A → (Frame.mk ∅ b.slots).OK B →
      A + B ≤ Q → P ⟪B,b.gram⟫) :
    P (b.energy Q) := by
  obtain ⟨q,r,hqp,-,hle⟩ := mixedDom.exists_tail_minus_le hq.dom (HMat.on_zero _)
  rw [zero_add, sub_eq_add_neg] at hle
  let A := q • HMat.diagId b.mark
  let B := -(r • HMat.diagId b.aux)
  let S := Q.elimOn b.mark
  have hA : (Frame.mk (a := a) b.mark ∅).OK A :=
    hq.valid.split.left.ok_diag.rat_smul hqp
  have hB : B.Width b.aux := ((HMat.Width.diagId _).rat_smul _).neg
  have hlim : Tendsto (fun t : ℚ => ⟪t • B + (1-t) • S,b.gram⟫) (𝓝[>] 0)
      (𝓝 (b.energy Q)) := by
    have ht : Tendsto (fun t : ℚ => (t : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Rat.continuous_coe_real.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp_rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_sub, Rat.cast_one]
    change Tendsto _ _ (𝓝 ⟪S,b.gram⟫)
    simpa only [zero_smul, sub_zero, one_smul, zero_add] using
      ((ht.smul (tendsto_const_nhds (x := B))).add
        ((tendsto_const_nhds.sub ht (a := 1)).smul (tendsto_const_nhds (x := S)))).inner
      (tendsto_const_nhds (x := b.gram))
  refine hclosed.mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with t (ht : 0 < t) (ht' : t < 1)
  refine hsplit _ _ (hA.rat_smul ht)
    (ok_mk_aux.mpr ((hB.rat_smul _).add (hq.elimOn_width.rat_smul _))) ?_
  rw [← add_assoc, ← smul_add]
  exact (add_le_add (smul_le_smul_of_nonneg_left hle ht.le)
    (smul_le_smul_of_nonneg_left hq.pd.elimOn_le (sub_nonneg.mpr ht'.le))).trans
      (by rw [← add_smul, add_sub_cancel, one_smul])

end OAI.NumberTheory.BSD.RADCOM.Mix.Frame

namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι : Type} {s : Finset ι} {A : HMat ι}

theorem PosDefOn.exists_det_elimOn_deriv (ha : A.PosDefOn s) (y : QCol ι) :
    ∃ D : HMat ι, ∀ t : ℝ, (A + t • y.cov).PosDefOn s →
      ((A + t • y.cov).restr s).det • (A + t • y.cov).elimOn s =
        (A.restr s).det • A.elimOn s + t • D := by
  let x := QMat.pick s * y
  let B := QMat.pick s * A.mat
  have he : y.cov.restr s = x.cov := by
    apply ext
    rw [mat_restr, mat_cov, mat_cov]
    simp only [x, QMat.adj_mul, QMat.mul_assoc]
  refine ⟨(A.restr s).det •
    ((A.restr s)⁻¹.quad x • (A.restr s).schur B A +
     (y - B.adj * (A.restr s)⁻¹.mat * x).cov), fun t ht => ?_⟩
  have hp := ht.restr
  rw [elimOn_eq_schur, elimOn_eq_schur]
  rw [add_restr, smul_restr, he] at hp ⊢
  rw [mat_add, QMat.mul_add, mat_smul, QMat.mul_smul, mat_cov, ← QMat.mul_assoc]
  exact det_schur_update ha.restr hp B A y

end OAI.NumberTheory.BSD.RADCOM.HMat

namespace OAI.NumberTheory.BSD.RADCOM.Mix.Frame
open scoped RealInnerProductSpace

variable {a : ℕ} {b : Frame a} {Q d : HMat ℕ}

theorem OK.midpoint_det_energy (hq : b.OK Q) (hd : d.Step) :
    (Q.restr b.mark).det * b.energy Q +
      ((Q+d+d).restr b.mark).det * b.energy (Q+d+d) =
      2 * (((Q+d).restr b.mark).det * b.energy (Q+d)) := by
  have hp := hq.pd.of_le (le_add_of_nonneg_right hd.nonneg)
  have hp' := hp.of_le (le_add_of_nonneg_right hd.nonneg)
  obtain ⟨c,v,t,_,_,he⟩ := hd
  rw [← QMat.cov_adj, ← Rat.cast_smul_eq_qsmul ℝ] at he
  subst d
  rw [add_assoc, ← add_smul] at hp' ⊢
  obtain ⟨D,hD⟩ := hq.pd.exists_det_elimOn_deriv v.adj
  simp only [energy, ← real_inner_smul_left, hD _ hp, hD _ hp']
  simp only [inner_add_left, real_inner_smul_left]
  ring

end OAI.NumberTheory.BSD.RADCOM.Mix.Frame
