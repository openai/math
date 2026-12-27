module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SoundPlay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Leakage estimate for arithmetic propagation

Charging entries forces exponential decay on crossing rectangles.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.Bound BSD.SharedCat
open scoped ENNReal
namespace BSD.P4.Sound

variable {I : Type} {u : I → ℝ} {m : I → Label}

private lemma s_mono (w : Label) : Monotone w.s := by
  intro i j hij; unfold Label.s; gcongr

/-- On a crossing (x,y) above s(l), total deviation controls depths,
allowing us to absorb all extra logs. -/
private lemma dev_depth {l x y d : I → ℝ} (r : RRegular u m)
    (hl : Moderate u l)
    (h : ∀ i, d i = x i - (m i).s (y i))
    (cross : ∀ i, (m i).s (l i) ≤ x i) (hy : ∀ i, y i ≤ l i)
    (hd : Moderate u d) :
    Moderate u x ∧ Moderate u y := by
  have an := r.a
  have bn := r.b
  have sl : Moderate u (fun i => (m i).s (l i)) := by unfold Label.s; growth_bound
  have sy : Moderate u (fun i => (m i).s (y i)) := by
    apply (sl.abs.add hd.abs).of_le'
    intro i
    apply abs_le.mpr
    constructor
    · linarith [cross i,h i, neg_abs_le ((m i).s (l i)), le_abs_self (d i)]
    · exact (s_mono _ (hy i)).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (abs_nonneg _)))
  constructor
  · exact (hd.add sy).congr (fun i => by rw [h, sub_add_cancel])
  · have yy : Moderate u (fun i => Real.exp (m i).b * |(m i).s (y i)|) := by growth_bound
    refine yy.of_le' fun i => ?_
    rcases le_total (y i) 0 with e|e
    · rw [Label.s_of_nonpos _ e, abs_mul, abs_of_pos (Real.exp_pos _),
        ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    · rw [Label.s_of_nonneg _ e, abs_mul, abs_of_pos (Real.exp_pos _),
        ← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr
        (sub_nonneg.mpr (m i).ab))

private structure Deviant (u : I → ℝ) (m : I → Label) (P : Growth) where
  i : I
  x : ℝ
  y : ℝ
  l : ℝ
  t : ℝ
  hy : y ≤ l
  hx : (m i).s l ≤ x
  charge : -(m i).phi x y ≤ P (|u i| + ell x + ell y + t)

private lemma dev_absorb (r : RRegular u m) (P : Growth) :
    ∃ Q : Growth, ∀ i x y l t, 0 ≤ t → y ≤ l →
      -(m i).phi x y ≤ P (|u i| + ell x + ell y + t) →
      x ≤ (m i).s l + Q (|u i| + ell l + t) := by
  let d (e : Deviant u m P) := e.x - (m e.i).s e.y
  let v (e : Deviant u m P) := |u e.i| + ell e.l + |e.t|
  have pd : Poly v d := by
    apply Poly.absorb_ell
    let b (e : Deviant u m P) := |v e| + ell (d e)
    have hu : Poly b (fun e => u e.i) := by dsimp [b,v]; growth_bound
    have ht : Poly b Deviant.t := by dsimp [b,v]; growth_bound
    have hl : Moderate b Deviant.l := by dsimp [b,v]; growth_bound
    have hd : Moderate b d := by dsimp only [b]; growth_bound
    have s := (r.reindex Deviant.i).mono hu
    obtain ⟨px,py⟩ := dev_depth s hl (fun _ => rfl) Deviant.hx Deviant.hy hd
    have p : Poly b (fun e => P (|u e.i| + ell e.x + ell e.y + e.t)) := by growth_bound
    refine (p.mul s.poly_K).of_le' fun e => ?_
    have pos : 0 ≤ d e := sub_nonneg.mpr ((s_mono _ e.hy).trans e.hx)
    have h := e.charge
    rw [Label.phi, neg_neg, max_eq_left pos] at h
    rw [abs_of_nonneg pos]
    exact (div_le_iff₀ (m e.i).pos).mp h
  obtain ⟨Q,hQ⟩ := pd
  refine ⟨Q, fun i x y l t ht hy h => ?_⟩
  rcases le_total x ((m i).s l) with hx|hx
  · exact hx.trans (le_add_of_nonneg_right (Q.nonneg _))
  specialize hQ ⟨i,x,y,l,t,hy,hx,h⟩
  dsimp [d,v] at hQ
  rw [abs_of_nonneg ht, abs_of_nonneg (show 0 ≤ |u i| + ell l + t by positivity)] at hQ
  linarith [le_abs_self (x - (m i).s y), s_mono (m i) hy]

private def grade {S : I → Shape} (h : Format u S) :
    Grading u (fun i => (S i).ι) where
  deg i x := ((S i).d x).natAbs
  finite i := (S i).finite
  moderate := h

private lemma allocate {X Y : I → Shape} (hx : Format u X) (hy : Format u Y) :
    ∃ P : Growth, ∃ a : ∀ i, ((Y i).ι × (X i).ι) → ℝ,
      (∀ i s, ∑ p ∈ s, Real.exp (-a i p) ≤ 1) ∧
      (∀ i p, 0 ≤ a i p) ∧
      ∀ i p, a i p ≤ P (|u i| + ell ((X i).d p.2) + ell ((Y i).d p.1)) := by
  let g := (grade hy).prod (grade hx)
  obtain ⟨a,ha,hn,h⟩ := g.allocation
  let v (z : Σ i, (Y i).ι × (X i).ι) :=
    |u z.1| + ell ((X z.1).d z.2.2) + ell ((Y z.1).d z.2.1)
  have hv : Poly v g.param := by
    unfold Grading.param
    simp only [g, Grading.prod_deg, grade, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    dsimp only [v]
    growth_bound
  obtain ⟨P,hP⟩ := ha.mono hv
  refine ⟨P, fun i p => a ⟨i,p⟩, h, fun _ _ => hn _, fun i p => ?_⟩
  specialize hP ⟨i,p⟩
  dsimp only [v] at hP
  rw [abs_of_nonneg (a := _ + _) (by positivity)] at hP
  exact (le_abs_self _).trans hP

variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]
  {X Y : I → DSeq C}

/-- Rank-charge condition on a family of matrices. -/
structure Echo (u : I → ℝ) (m : I → Label) (F : ∀ i, Mat (X i) (Y i)) : Prop where
  left : Format u (fun i => (X i).toShape)
  right : Format u (fun i => (Y i).toShape)
  charge : ∃ P : Growth, ∀ i y x t, 1 ≤ t →
    ENNReal.ofReal (Real.exp (-t)) < erk (F i y x) →
    -(m i).phi ((X i).d x) ((Y i).d y) ≤
      P (|u i| + ell ((X i).d x) + ell ((Y i).d y) + t)

namespace Echo

variable {F : ∀ i, Mat (X i) (Y i)}

/-- High-to-low leakage, exponentially small after giving up
polynomial depth. -/
lemma soft (h : Echo u m F) (r : RRegular u m) :
    ∃ Q : Growth, ∀ i (k l : ℤ) t, 1 ≤ t →
      (m i).s l + Q (|u i| + ell l + t) < k →
      Soft (F i) k l (ENNReal.ofReal (Real.exp (-t))) := by
  obtain ⟨P,hP⟩ := h.charge
  obtain ⟨A,a,ha,hn,hA⟩ := allocate h.left h.right
  obtain ⟨Q,hQ⟩ := dev_absorb r (P.comp (Growth.id + A))
  refine ⟨Q, fun i k l t ht hk s hs => ?_⟩
  have t0 : 0 ≤ t := zero_le_one.trans ht
  refine (Finset.sum_le_sum (g := fun p => ENNReal.ofReal (Real.exp (-(t+a i p)))) ?_).trans ?_
  · intro p hp
    by_contra! big
    have c := hP i p.1 p.2 _ (ht.trans (le_add_of_nonneg_right (hn i p))) big
    apply (not_le_of_gt hk)
    have hx : (k : ℝ) ≤ (X i).d p.2 := Int.cast_le.mpr (hs p hp).1
    refine hx.trans (hQ i _ ((Y i).d p.1) l t t0
      (Int.cast_le.mpr (hs p hp).2.le) (c.trans (P.mono ?_)))
    rw [← add_assoc, Growth.add_apply]
    refine add_le_add (le_max_right ..) ((hA i p).trans (A.mono ?_))
    exact le_add_of_nonneg_right t0
  · rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [neg_add, Real.exp_add, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (ha ..)

private lemma find_low (m : Label) (Q : Growth) (x t k : ℝ) :
    ∃ l : ℤ, m.s l + Q (x + ell l + t) < k := by
  let a := Real.exp (-m.b) / 2
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨c,_,hc⟩ := (Q.comp (Growth.const x + Growth.id + Growth.const t)).ell_absorb ap
  obtain ⟨l,hl⟩ := exists_int_lt (min ((k-c)/a) 0)
  obtain ⟨h,h0⟩ := lt_min_iff.mp hl
  refine ⟨l,?_⟩
  have cost : Q (x + ell l + t) ≤ c + a * -l := by
    rw [← abs_of_neg h0]
    refine le_trans ?_ (hc l)
    exact Q.mono (add_le_add (add_le_add (le_abs_self _) (le_max_right ..)) (le_abs_self _))
  rw [m.s_of_nonpos h0.le]
  have e := (lt_div_iff₀ ap).mp h
  unfold a at *
  linarith

open Filter Topology in
private lemma tiny (ε : ℝ≥0∞) (e : 0 < ε) :
    ∃ t : ℝ, 1 ≤ t ∧ ENNReal.ofReal (Real.exp (-t)) ≤ ε := by
  have h := (ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero)
  rw [ENNReal.ofReal_zero] at h
  exact ((eventually_ge_atTop 1).and (h.eventually (ge_mem_nhds e))).exists

section Uniform

variable {m : Label} (h : Echo (fun _ => 0) (fun _ => m) F)
include h

private lemma uniform_soft (k l : ℤ) {ε : ℝ≥0∞} (e : 0 < ε) :
    ∃ r s : ℤ, (∀ i, Soft (F i) r l ε) ∧ ∀ i, Soft (F i) k s ε := by
  obtain ⟨Q,hQ⟩ := h.soft (.const ..)
  obtain ⟨t,ht,ht'⟩ := tiny ε e
  obtain ⟨r,hr⟩ := exists_int_gt (m.s l + Q (|(0 : ℝ)| + ell l + t))
  obtain ⟨s,hs⟩ := find_low m Q |0| t k
  exact ⟨r,s,fun i S hS => (hQ i _ _ _ ht hr S hS).trans ht',
    fun i S hS => (hQ i _ _ _ ht hs S hS).trans ht'⟩

lemma quiet (i : I) : Quiet (F i) where
  low k _ e := let ⟨_,s,_,g⟩ := h.uniform_soft k 0 e; ⟨s,g i⟩
  high l _ e := let ⟨r,_,g,_⟩ := h.uniform_soft 0 l e; ⟨r,g i⟩

end Uniform

open Filter Topology in
/-- On each rectangle, total entry rank tends to zero. -/
lemma evaporate {m : Label} {X Y : DSeq C} {G : I → Mat X Y}
    (h : Echo (fun _ => 0) (fun _ => m) G) {L : Filter I}
    (fade : ∀ y x, Tendsto (fun i => erk (G i y x)) L (𝓝 0))
    (k l : ℤ) {ε : ℝ≥0∞} (e : 0 < ε) :
    ∀ᶠ i in L, Soft (G i) k l ε := by
  have t := ENNReal.half_pos (ENNReal.half_pos e.ne').ne'
  obtain ⟨r,s,right,left⟩ := h.uniform_soft k l t
  let W := window Y.toShape s l ×ˢ window X.toShape k r
  have a := tendsto_finsetSum W (fun p _ => fade p.1 p.2)
  rw [Finset.sum_const_zero] at a
  filter_upwards [a.eventually (ge_mem_nhds t)] with i hi F' hF
  rw [← Finset.sum_filter_add_sum_filter_not F' (fun p => r ≤ X.d p.2)]
  refine (add_le_add ((right i _ ?_).trans ENNReal.half_le_self) ?_).trans_eq
    (ENNReal.add_halves ε)
  · intro p hp
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
    exact ⟨hx,(hF p hp).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => Y.d p.1 < s)]
  refine (add_le_add (left i _ ?_) (le_trans ?_ hi)).trans_eq (ENNReal.add_halves _)
  · intro p hp
    obtain ⟨hp,hy⟩ := Finset.mem_filter.mp hp
    exact ⟨(hF p (Finset.mem_filter.mp hp).1).1,hy⟩
  refine Finset.sum_le_sum_of_subset (fun p hp => ?_)
  obtain ⟨hp,hy⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_product.mpr ⟨(mem_window ..).mpr ⟨not_lt.mp hy,(hF p hp).2⟩,
    (mem_window ..).mpr ⟨(hF p hp).1,not_le.mp hx⟩⟩

end Echo

open Depth.RankCat

private lemma detect (c t r : ℝ) (hr : 0 ≤ r)
    (h : ENNReal.ofReal (Real.exp (-t)) < ENNReal.ofReal (c * r)) :
    Real.exp (-(t + |c|)) < r := by
  have h' : Real.exp (-t) < c * r :=
    not_le.mp fun e => h.not_ge (ENNReal.ofReal_le_ofReal e)
  rw [neg_add, Real.exp_add, Real.exp_neg |c|, ← div_eq_mul_inv]
  exact (div_lt_iff₀' (Real.exp_pos _)).mpr
    (lt_of_lt_of_le h' <| mul_le_mul_of_nonneg_right
      ((le_abs_self c).trans (by linarith [Real.add_one_le_exp |c|])) hr)

lemma Echo.from_rank {D : Type*} [Category* D] [Preadditive D] [RankCat D]
    {T : TameSys D} {r : Regime}
    {A B : I → DSeq D} {G : ∀ i, Mat (A i) (B i)}
    (w : RWt T r u m G)
    (H : D → C) (F : ∀ i, Mat ((A i).map H) ((B i).map H))
    (c : ℝ) (le : ∀ i y x, erk (F i y x) ≤ ENNReal.ofReal (c * rk (G i y x))) :
    Echo u m F where
  left := w.source.format
  right := w.target.format
  charge := by
    obtain ⟨P,hP⟩ := w.charge
    refine ⟨P.comp (Growth.id + Growth.const c), fun i y x t ht h => ?_⟩
    have h' := detect c t _ (rk_nonneg _) (lt_of_lt_of_le h (le i y x))
    refine (hP ⟨i,x,y⟩ (t+|c|) (ht.trans (le_add_of_nonneg_right (abs_nonneg _))) h').trans
      (P.mono ?_)
    rw [abs_of_nonneg (Entry.param_nonneg ..), ← add_assoc]
    exact add_le_add (le_max_right ..) le_rfl

end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
