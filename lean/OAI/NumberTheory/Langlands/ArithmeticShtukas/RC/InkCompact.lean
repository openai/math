module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.BenchLimit
import OAI.NumberTheory.Langlands.Law.Ink.Basic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.BiproDefs

/-! # Exact Ink signatures by compactness -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open Law Filter Topology

variable {A K : Ac.{0}}
  [Tensor K] [Abel K] [Measured K]
  {ι κ : Type} [Fintype ι]

omit [Fintype ι] in
private theorem rkE (b : Bench K) {X : b.H} (hx : len _ X = 1)
    {Y : K} (k : Ink ι Y) :
    (len _).rk (k.E b.S.toBiAF X) = (len K).rk k.e := by
  have h := (b.meas.left_scales X).rk_mul k.e
  rw [hx, one_mul] at h
  exact h

private theorem rkEval {H : Ac.{0}} {S : ActionA H K} (b : Bench K)
    (F : S.ModFun b.S) {X : H} (x : ι → Mor X X) {Y : K} (q : Option ι → Mor Y Y) :
    (len _).rk (Ink.eval b.S.toBiAF (fun i => F.map (x i)) q) =
      (len _).rk (F.map (Ink.eval S.toBiAF x q)) := by
  apply (len _).respectsSplit.sq (F.move X Y) (F.move X Y)
  rw [Ink.eval,Ink.eval,AF.map_sum,Mor.sum_seq,Mor.seq_sum]
  simp_rw [Ink.adjoin_map,F.natural]

open BenchLimit

variable [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [TensorMeasured K] [EnvelopeAPI] [Calc]

theorem compact_ink {j : TFun A K} (hj : j.ArrowCofinal)
    {Y : κ → K} (k : ∀ t, Ink ι (Y t))
    (h : ∀ ε : ℝ, 0 < ε → ∃ b, Admits j b ∧ ∃ (X : b.H) (_ : len _ X = 1) (x : ι → Mor X X),
      ∀ t, (k t).Near b.S.toBiAF x ε) :
    ∃ b, Admits j b ∧ ∃ (X : b.H) (_ : len _ X = 1) (x : ι → Mor X X),
      ∀ t, (k t).Holds b.S.toBiAF x := by
  obtain ⟨e,_,he,he'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose b a X u x hx using (fun n => h (e n) (he n))
  let U := Ultrafilter.of (atTop (α := ℕ))
  obtain ⟨c,ac,F,hF⟩ := limit b U hj a
  let W : shape b := ⟨X,1,fun i => (u i).le⟩
  let w (t) : Mor W W := Ac.piMor fun i => x i t
  have hlen : len _ (F W) = 1 := by
    have ht := hF (aid W)
    simp only [AF.map_aid,Length.rk_aid] at ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun i => (u i).symm))
  let y t := F.map (w t)
  refine ⟨c,ac,F W,hlen,y,?_⟩
  intro t
  have pass (q : Option ι → Mor (Y t) (Y t)) (r : ℝ)
      (hqr : ∀ i, |(len _).rk (Ink.eval (b i).S.toBiAF (x i) q) - r| ≤ e i) :
      (len _).rk (Ink.eval c.S.toBiAF y q) = r := by
    rw [rkEval c F]
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    refine le_of_tendsto_of_tendsto'
      ((hF _).sub tendsto_const_nhds).abs (he'.mono_left (Ultrafilter.of_le _)) ?_
    intro i
    rw [← rkEval (b i) (eval b i)]
    exact hqr i
  refine ⟨?_,?_⟩
  · rw [rkE c hlen]
    apply pass
    intro i
    rw [← rkE (b i) (u i) (k t)]
    exact (hx i t).1
  · rw [c.meas.len_mul,hlen]
    apply pass
    intro i
    rw [← u i,← (b i).meas.len_mul]
    exact (hx i t).2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
