module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.SumCost

/-!
## Convexity from submodularity and shift-affinity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology CAT

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w : X} {r s t : ℝ}


lemma near_mix [CAT0 X] (t : ℝ) (h : Near z x) (k : Near z y) :
    Near z (mix t x y) :=
  (h.inf k).of_between (h.sup k) (inf_le_mix ..) (mix_le_sup ..)

variable (f : X → WithTop ℝ) (c : ℝ)
  (lsc : LowerSemicontinuous f)
  (submod : ∀ a b, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b)
  (aff : ∀ t a, f (shift t a) = f a + ↑(t*c))

include submod aff

omit [MetricSpace X] [Loose X] in
lemma fold_cost {a b} (h : Fold x y a b) : f a + f b ≤ f x + f y := by
  induction h with
  | start => exact le_rfl
  | sort _ ih => exact (submod ..).trans ih
  | @move a b _ t ih =>
    rw [aff,aff,add_add_add_comm, ← WithTop.coe_add, neg_mul, add_neg_cancel,
      WithTop.coe_zero, add_zero]
    exact ih

include lsc

lemma midpoint_convex_cost (h : Near x y) (hz : IsMix (1/2) x y z) :
    f z + f z ≤ f x + f y := by
  obtain ⟨a,b,k,ha,hb⟩ := h.fold_mid hz
  refine Cost.lower_add fun s t hs ht => ?_
  obtain ⟨n,hn,hn'⟩ := ((ha.eventually (lsc z _ hs)).and (hb.eventually (lsc z _ ht))).exists
  rw [WithTop.coe_add]
  exact (add_le_add hn.le hn'.le).trans (fold_cost f c submod aff (k n))

variable [CAT0 X]

lemma mix_convex_cost_real (h : Near x y) (hx : f x ≤ ↑r) (hy : f y ≤ ↑s)
    (ht : t ∈ Icc 0 1) :
    f (mix t x y) ≤ ↑((1-t)*r+t*s) := by
  let g (t : ℝ) := (1-t)*r+t*s
  have cg : Continuous g := by unfold g; fun_prop
  let S := Icc (0:ℝ) 1 ∩ {t | f (mix t x y) ≤ ↑(g t)}
  refine (interval_of_mid (s := S) ?_ ?_ ?_ ?_ ht).2
  · refine isClosed_Icc.inter (isClosed_iff_frequently.mpr fun a ha => ?_)
    refine Cost.lower fun u hu => WithTop.coe_le_coe.mpr (le_of_not_gt fun k => ?_)
    have cm : Continuous fun t => mix t x y := by fun_prop
    obtain ⟨b,hb,lo,hi⟩ := (ha.and_eventually
      (((cm.tendsto a).eventually (lsc _ _ hu)).and
       ((cg.tendsto a).eventually (gt_mem_nhds k)))).exists
    exact hi.not_ge (WithTop.coe_le_coe.mp (lo.le.trans hb))
  · simpa [S,g]
  · refine ⟨by simp, ?_⟩
    rw [_root_.Set.mem_ofPred, show g 1 = s by simp [g]]
    simpa
  · rintro a ⟨ha,la⟩ b ⟨hb,lb⟩
    simp only [_root_.Set.mem_ofPred] at la lb
    rw [show (a+b)/2 = (1-1/2)*a+1/2*b by ring]
    refine ⟨in_combo ha hb in_half, ?_⟩
    simp only [_root_.Set.mem_ofPred, ← mix_mix ha hb in_half]
    have hn := ((near_mix a (.refl x) h).symm.trans (near_mix b (.refl x) h))
    have e := (midpoint_convex_cost f c lsc submod aff hn (isMix_mix in_half ..)).trans
      (add_le_add la lb)
    refine Cost.lower fun u hu => ?_
    have v := (add_le_add hu.le hu.le).trans e
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at v
    rw [WithTop.coe_le_coe]
    unfold g at *
    linarith only [v]

theorem mix_convex_cost (h : Near x y) (ht : t ∈ Icc 0 1) :
    f (mix t x y) ≤ (1-t).toNNReal • f x + t.toNNReal • f y := by
  rcases ht.1.eq_or_lt with e|p
  · simp [← e]
  rcases ht.2.eq_or_lt with e|q
  · simp [e]
  refine Cost.upper_lin (Real.toNNReal_pos.mpr (sub_pos.mpr q)).ne'
    (Real.toNNReal_pos.mpr p).ne' (fun a b ha hb => ?_)
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht.2), Real.coe_toNNReal _ ht.1]
  exact mix_convex_cost_real f c lsc submod aff h ha.le hb.le ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
