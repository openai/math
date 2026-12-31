module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Meeting.Pattern
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.TransverseStable
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Meeting.MeetingReturn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.MeetingGraph
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.MeetingTensor
import OAI.NumberTheory.Langlands.TFun.Compresses.Mask
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Moment
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Obtaining collisions from diagonal geometry
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M] {m : TFun N M}

namespace Meeting

variable {c : Corner R m} {j : Map R S} (D : Meeting c j) {w U V : N}

variable [Abel M] [Measured M]

/-- Amplify the wire of a pair to express it by an atom. The cost is
tensoring by a rank-one bundle. -/
theorem amplify [TensorMeasured M] [Abel N] [Measured N]
    (hm : m.Scales 1) (hc : m.Compresses (len N)) (hd : D.low.Scales 1)
    (p : Pair c) :
    ∃ (a : c.Atom) (A : S.N), len S.N A = 1 ∧
      Nonempty (IsoA (D.Z a) (D.Q p ⊗ₒ S.nObj A)) := by
  obtain ⟨Y,hY,f,_,hf⟩ := hc.mask_some p.b

  have hr : f.range = (p.tensor (.free c Y)).b := by
    rw [hf]
    simp only [Pair.tensor, Pair.free, box, Sb.boxPlus, AF.sub_bot, sup_bot_eq]
    rfl
  obtain ⟨a,ha⟩ := D.Q_atom hd.exact (p.tensor (.free c Y)) f hr
  refine ⟨a, D.low (m Y), ?_, ?_⟩
  · rw [hd.len_eq, hm.len_eq, hY]
  · rw [ha]
    obtain ⟨i⟩ := D.Q_tensor hd.exact p (.free c Y)
    obtain ⟨k⟩ := D.Q_free Y
    exact ⟨i.trans ((IsoA.refl _).tensor k)⟩

omit [S.NeutralTensor] in
private theorem deg_amp (X : S.C) (A : S.N) (hA : len S.N A = 1) :
    S.deg (X ⊗ₒ S.nObj A) = S.deg X := by
  have hn := S.neutralObj_nObj A
  have hr : S.rk (S.nObj A) = 1 := (S.ofN A).rank_eq_rk.symm.trans hA
  let := hn.isBundle
  rw [S.deg_tensor_right, hr, hn.deg, mul_zero, mul_one, zero_add]

variable [SlopeTensor S] {v : S.Place} {e : v.Eval}

/-- Take moments inside the tensor orbit of the fresh seed. -/
private theorem grow (h : D.Pattern e) (p : Pair c) (r : ℝ) (hr : 0 ≤ r)
    (hp : r < e.slope (D.Q p) 0) :
    ∃ q : Pair c, j.IsFresh (D.Q q) ∧ 0 < S.deg (D.Q q) ∧
      r * S.deg (D.Q q) < S.deg (D.Q p ⊗ₒ D.Q q) := by
  obtain ⟨a,ha,hs⟩ := h.seed
  let A := {q : Pair c // j.IsFresh (D.Q q)}
  have step (q : A) : ∃ z : A, Nonempty (IsoA (D.Q z.1) (D.Q p ⊗ₒ D.Q q.1)) := by
    obtain ⟨i⟩ := D.Q_tensor h.scales.exact q.1 p
    exact ⟨⟨_,(q.2.tensor _).of_monic i.hom_monic⟩,⟨i.trans (tBraid ..)⟩⟩
  obtain ⟨q,hq⟩ := e.moment hr hp (fun z : A => D.Q z.1) ⟨a,ha⟩
    (fun q => q.2.toIsTorsion) hs step
  exact ⟨q.1,q.2,hq⟩

variable [Abel N] [Measured N] [TensorMeasured M]

/-- Collision criterion in terms of diagonal geometry in an extension. -/
public theorem collides (hm : m.Scales 1) (hc : m.Compresses (len N)) (h : D.Pattern e)
    {θ : Cardinal} (L : ReturnFilter j θ) [CountableInterFilter L.l] :
    c.Collides := by
  intro U V hV g hg δ hδ
  -- Diagonal growth of the rational difference block.
  obtain ⟨b,p,hp,hp',⟨block⟩⟩ := D.graph hg
  have hs : max 0 (len N V - δ) < e.slope (D.Q (c.double p)) 0 := by
    rw [h.diag p hp, hp', hm.len_eq]
    exact max_lt hV (sub_lt_self _ hδ)
  obtain ⟨q,hf,hd,hg⟩ := D.grow h (c.double p) _ (le_max_left ..) hs
  -- Put into atomic form.
  obtain ⟨a,A,hA,⟨amp⟩⟩ := D.amplify hm hc h.scales q
  have ha := (hf.tensor _).of_monic amp.hom_monic
  -- Return both experiments.
  refine ⟨a,b,D.growth_render L h.scales a b δ ha.toIsTorsion ?_ ?_,
    D.fresh_render L h.scales a ha⟩
  · rwa [S.deg_iso amp, deg_amp _ A hA]
  · rw [S.deg_iso (tBraid _ (D.block b)), S.deg_iso (block.symm.tensor amp),
      ← S.deg_iso (tAssoc ..), S.deg_iso amp, deg_amp _ A hA, deg_amp _ A hA]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) hd.le).trans hg.le

end Meeting

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
