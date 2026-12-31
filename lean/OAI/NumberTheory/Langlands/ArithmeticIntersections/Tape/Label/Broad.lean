module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
import OAI.NumberTheory.Langlands.Profile.LayerInduction

/-!
# Broad contact upstairs

On an arbitrary rooted profile. Approximate in rooted cells by
constant columns, shaving a little to preserve payment tests.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open TimeGroup _root_.MeasureTheory Profile Set

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {p : Nat.Primes} {L : ℝ}
variable {u : G} {N M : ℕ} {f g : Profile G} {U V W : Cell G}

open Filter Topology

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
private lemma fits_discrete (z : TimeGroup G) (I : FBand L) (a : Ages)
    {d} (fits : FitsPairs p u d f)
    (le : ∀ i ≤ N, a.col i ≤ f (z * annual p u ^ i))
    (le' : ∀ i ≤ N, a.col i * I.upper ≤ f (z * annual p u ^ i) * scale z) :
    SinglePairs p N (logPrime p * I.upper) d a := by
  intro i j ij hj hi hp
  let pt := fun i : ℕ => z * annual p u ^ i
  have eq {k : ℕ} (ik : i ≤ k) : pt i * annual p u ^ (k-i) = pt k := by
    rw [show pt i = z * _ from rfl,mul_assoc,← pow_add,Nat.add_sub_cancel' ik]
  have iN := ij.le.trans hj
  have hj' : 0 < f (pt i * annual p u ^ (j-i)) := by
    rw [eq ij.le]; exact hp.trans_le (le j hj)
  obtain ⟨h,h'⟩ := fits (pt i) (hi.trans_le (le i iN)) _ (Nat.sub_pos_of_lt ij) hj'
  change (_ + f (pt i * annual p u ^ (j-i))) * _ * _ ≤ d at h
  rw [eq ij.le] at h
  have scale' : scale (pt i) = scale z * (year p).ratio ^ i := by
    simp [pt,scale,annual,Real.exp_add,Real.exp_nat_mul,Stride.ratio,Stride.time,year]
  constructor
  · refine le_trans ?_ h
    rw [scale']
    have m := mul_le_mul_of_nonneg_right (add_le_add (le' i iN) (le' j hj))
      (mul_nonneg (logPrime_pos p).le (pow_nonneg (year p).ratio_pos.le i))
    unfold pt
    linarith
  · intro k jk hk
    have zero : f (pt k) = 0 := by
      rw [← eq (ij.trans jk).le]
      exact h' _ (by omega)
    exact ((le k hk).trans_eq zero).antisymm (a.nn k)

private abbrev StampSpace := ℝ × (ℕ → ℝ)

/-- At a time-and-height tag, choose discrete columns valid on a neighborhood. -/
private lemma shave (N : ℕ) (x : StampSpace) (pos : 0 < L)
    {ε : ℝ} (ε0 : 0 < ε) :
    ∃ (I : FBand L) (a : Ages), I.hi ≤ x.1+1 ∧
      ∀ᶠ y : StampSpace in 𝓝 x, y.1 ∈ I.region ∧
        ∀ i ≤ N, 0 ≤ y.2 i →
          a.col i ≤ y.2 i ∧ a.col i * I.upper ≤ y.2 i * Real.exp y.1 ∧
          y.2 i ≤ a.col i + 2*ε := by
  let a : Ages := ⟨fun i => max 0 (x.2 i - ε),fun _ => le_max_left ..⟩
  have small {i} (hp : 0 < a.col i) : a.col i < x.2 i := by
    change 0 < max _ _ at hp
    simpa [a,max_eq_right ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)).le] using ε0
  have ev : ∀ᶠ t in 𝓝 x.1,
      ∀ i ∈ Iic N, 0 < a.col i → a.col i * Real.exp t < x.2 i * Real.exp x.1 := by
    refine (eventually_all_finite (finite_Iic N)).mpr fun i _ => ?_
    by_cases hp : 0 < a.col i
    · simp only [hp,true_implies]
      have lt := mul_lt_mul_of_pos_right (small hp) (Real.exp_pos x.1)
      exact (continuousAt_const.mul Real.continuous_exp.continuousAt).eventually
        (gt_mem_nhds lt)
    · exact .of_forall fun _ h => (hp h).elim
  have ev' := ev.and ((gt_mem_nhds (by linarith : x.1 < x.1+1)).and
    (gt_mem_nhds (by linarith : x.1 < x.1+L/2)))
  obtain ⟨t,⟨et,st,lt⟩,xt⟩ := (ev'.filter_mono (nhdsWithin_le_nhds (s := Ioi x.1)) |>.and
    self_mem_nhdsWithin).exists
  change t < _ at st lt
  change x.1 < t at xt
  let I : FBand L := ⟨x.1-L/2,t,by linarith,by linarith⟩
  refine ⟨I,a,st.le,Eventually.and ?_ ((eventually_all_finite (finite_Iic N)).mpr ?_)⟩
  · exact continuous_fst.continuousAt.eventually (Ioc_mem_nhds (show x.1-L/2<x.1 by linarith) xt)
  intro i hi
  have ct : Continuous (fun y : StampSpace => y.2 i) := by fun_prop
  have upper : ∀ᶠ y in 𝓝 x, y.2 i ≤ a.col i + 2*ε := by
    refine ct.continuousAt.eventually (ge_mem_nhds ?_)
    have : x.2 i - ε ≤ a.col i := le_max_right ..
    linarith
  rcases (a.nn i).eq_or_lt with eq|hp
  · filter_upwards [upper] with y hy
    intro nn
    refine ⟨eq ▸ nn,?_,hy⟩
    rw [← eq,zero_mul]
    exact mul_nonneg nn (Real.exp_pos _).le
  · filter_upwards [upper, ct.continuousAt.eventually (le_mem_nhds (small hp)),
      (ct.mul continuous_fst.rexp).continuousAt.eventually (le_mem_nhds (et i hi hp))]
      with y high low paid
    exact fun _ => ⟨low,paid,high⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable [LengthComplete R.G] [EvalRank] (r : Track l h e)
variable {U V W : Cell G} {N : ℕ} {f g : Profile G} {x C d : ℝ}

open Filter Topology

private def Approx (N : ℕ) (d : ℝ) (f : Profile G) (ε : ℝ) (U : Cell G) : Prop :=
  ∃ g : Profile G, r.Correct d g ∧ Based p (h e) U N g ∧ g ≤ f ∧
    ∀ z ∈ U, ∀ i ≤ N,
      let y := z * annual p (h e) ^ i
      f y ≤ g y + 2 * ε

private lemma approx_empty (N d f ε) (emp : ∀ z, z ∉ U) :
    r.Approx N d f ε U := by
  refine ⟨0,?_,fun _ h => (h rfl).elim,bot_le,fun z hz => (emp z hz).elim⟩
  simp [Correct,panel_zero,RowGeometry.Flow.rk_bot,contact]

private lemma approx_glue (pit : Pitched p U) (j : Halves U V W) (d0 : 0 ≤ d)
    {ε} (v : r.Approx N d f ε V) (w : r.Approx N d f ε W) :
    r.Approx N d f ε U := by
  obtain ⟨g,cg,hg,leg,log⟩ := v
  obtain ⟨k,ck,hk,lek,lok⟩ := w
  refine ⟨_, r.glue_correct pit j hg hk d0 cg ck, (hg.up j.left).sup (hk.up j.right),
    sup_le leg lek, ?_⟩
  intro z hz i hi
  rw [j.1] at hz
  rcases hz with hz|hz
  · exact (log z hz i hi).trans (add_le_add (le_max_left ..) le_rfl)
  · exact (lok z hz i hi).trans (add_le_add (le_max_right ..) le_rfl)

/-- Lag allowing height ≤ C, root times in year from x. -/
public def lag (p : Nat.Primes) (x C : ℝ) (N : ℕ) :=
  logPrime p * Real.exp (x + logPrime p + 1) * (year p).span N * (((N+1:ℕ) : ℝ) * C)

variable [HaveTapeDepth]

private lemma approximate (fit : U ≤ strip x (x+logPrime p))
    (bd : ∀ z, f z ≤ C) (d0 : 0 ≤ d)
    (pay : lag p x C N ≤ d ∨ FitsPairs p (h e) d f)
    {ε} (ε0 : 0 < ε) :
    r.Approx N d f ε U := by
  have pit : Pitched p U := ⟨x,fit⟩
  let pt (z : TimeGroup G) (i : ℕ) := z * annual p (h e) ^ i
  let tag (z : TimeGroup G) : StampSpace := (z.1.toAdd,fun i => f (pt z i))
  let K : Set StampSpace := Icc x (x+logPrime p) ×ˢ Icc (fun _ => 0) (fun _ => C)
  have tm : Measurable tag := by
    refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun i => ?_)
    exact f.measurable.comp (by unfold pt; fun_prop)
  have kc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have mt : MapsTo tag U K :=
    fun _ hz => ⟨Ioc_subset_Icc_self (fit hz), (fun _ => f.nonneg _), fun _ => bd _⟩
  refine Cell.subdivide tm kc mt _ (r.approx_empty _ _ _ _ fun _ h => h) ?_ ?_
  · exact fun _ _ v w disj => r.approx_glue (pit.mono (sup_le v w)) ⟨rfl,disj⟩ d0
  intro y hy
  obtain ⟨I,a,high,ev⟩ := shave N y r.val.tape.pos ε0
  refine ⟨_,ev,fun V vu loc => ?_⟩
  by_cases empty : ∀ z, z ∉ V
  · exact r.approx_empty _ _ _ _ empty
  push Not at empty
  let X : Tile G L := ⟨I,V,fun _ hz => (loc hz).1⟩
  have root := based_years p (h e) V a N
  refine ⟨_, r.discrete X d0 ?_,root,root.le ?_,?_⟩
  · obtain ⟨z,hz⟩ := empty
    have low (i) (hi : i ≤ N) := (loc hz).2 i hi (f.nonneg _)
    rcases pay with long|short
    · refine .inl (le_trans ?_ long)
      have H : X.H p ≤ logPrime p * Real.exp (x + logPrime p + 1) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (high.trans (add_le_add hy.1.2 le_rfl))) (logPrime_pos p).le
      refine mul_le_mul (mul_le_mul_of_nonneg_right H ((year p).span_nn _)) ?_
        (a.total_nn _) (mul_nonneg (X.Hpos.le.trans H) ((year p).span_nn _))
      rw [Ages.total_eq,← nsmul_eq_mul,← Finset.card_range (N+1),← Finset.sum_const]
      simp only [Finset.card_range]
      exact Finset.sum_le_sum fun i hi =>
        (low i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1.trans (bd _)
    · exact .inr (fits_discrete z I a short (fun i hi => (low i hi).1)
        (fun i hi => (low i hi).2.1))
  · intro z hz i hi
    rw [years_eval _ (pit.mono vu) a hi hz]
    exact ((loc hz).2 i hi (f.nonneg _)).1
  · intro z hz i hi
    dsimp only
    rw [years_eval _ (pit.mono vu) a hi hz]
    exact ((loc hz).2 i hi (f.nonneg _)).2.2

public lemma broad (fit : U ≤ strip x (x+logPrime p)) (hf : Based p (h e) U N f)
    (bd : ∀ z, f z ≤ C) (d0 : 0 ≤ d)
    (pay : lag p x C N ≤ d ∨ FitsPairs p (h e) d f) :
    r.Correct d f := by
  apply r.limit_correct ⟨x,fit⟩ hf d0
  intro ε pos
  obtain ⟨g,c,_,le,lo⟩ := r.approximate fit bd d0 pay pos
  refine ⟨g,c,le,fun z => ?_⟩
  by_cases e : f z = 0
  · rw [e]
    exact add_nonneg (g.nonneg _) (by positivity)
  obtain ⟨i,hi,y,hy,rfl⟩ := hf e
  exact lo y hy i hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
