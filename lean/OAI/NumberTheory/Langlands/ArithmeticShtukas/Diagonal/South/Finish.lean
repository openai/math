module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Assemble
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Static
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactPrimeBounds
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ArcPrefix
import OAI.NumberTheory.Langlands.BaseAmbient

/-! Anchoring via tape markers; south wind kit assembly. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
open ArithmeticIntersections Arith FundamentalCurve

variable [HaveCompactRead] [HaveMixed] [WindowCore] [HaveCanSpec]
    [ChamberGrade] [HaveTapeDepth]

private theorem hit {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid] {p : Nat.Primes} (e : (B.prime p).Eval)
    (lines : WinRead.Lines (meter T e)) : Hit A e := by
  intro w hw i j r d hr hi hj hd h
  let ww : NNReal := ⟨w, hw⟩
  let u : NNReal := ⟨w - r, by linarith [i.mass_pos]⟩
  have le : u ≤ ww := show w - r ≤ w from sub_le_self _ hr
  have hp : p ∈ A.tape.uses := by rw [A.uses]; trivial
  have up := A.isTape.compact_upper hp e d (C := i) le_rfl le
    (by rw [Box.mass_profile]; show i.mass ≤ w - r; linarith)
  have lo := A.isTape.compact_lower hp e d (C := j) le_rfl le
    (by rw [Box.mass_profile]; exact hj)
  have diff : (ww : ℝ) - u = r := sub_sub_cancel _ _
  rw [diff] at up lo
  have z (X) : (meter T e d).mark (j.lowerDepth p r) X = ⊥ := by
    apply Eq.symm
    apply eq_of_le_of_rk_ge bot_le
    rw [(lines.good d).rk_mark, max_eq_left hd.le, max_eq_left (hd.le.trans h),
      max_eq_right (sub_nonpos.mpr h), zero_mul, RankPP.rk_bot]
  erw [z, sup_bot_eq] at lo
  have k (f : Profile T.K) : A.isTape.kernel ww f = A.unaryKernel hw f :=
    Tower.Level.takeCut_of_mem _ (A.isTape.mem_kernel hw f)
  rw [k] at up lo
  exact up.trans (sup_le_sup le_rfl lo)

theorem finish [EvalRank] [RedSpTensor]
    [HaveDiagFlat] [BandContactAPI] [SecantAPI] : SouthKit := by
  apply assemble
  intro _ B _ _ T _ _ _ _ L A _ _ s hs
  obtain ⟨e, f, h⟩ := hs
  have := HaveCanSpec.good (B.compact (some s.d.p))
  have lines : WinRead.Lines (meter T e) :=
    WinRead.chamber_lines (v := B.compact (some s.d.p)) e _ _
  intro w hw
  exact anchored h lines (hit A e lines) hw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
