module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Fork
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SheetFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Sheet
open scoped BigOperators

/-! ## A tool to compare families of flags -/

namespace CompareFlags
open MeasureTheory

variable {ι L : Type*} [Fintype ι] [RankLat L]
variable {x x' y y' : ι → F L}

private lemma peel
    (h : ∀ t, ∑ i, pair (ind (cut (x i) t)) (y i) ≤
               ∑ i, pair (ind (cut (x' i) t)) (y' i))
    (k : ∑ i, pair (ind ⊤) (y i) = ∑ i, pair (ind ⊤) (y' i)) :
    ∑ i, pair (x i) (y i) ≤ ∑ i, pair (x' i) (y' i) := by
  rw [← Finset.sum_congr rfl (fun i _ => integral_layer_pair (x i) (y i)),
    ← Finset.sum_congr rfl (fun i _ => integral_layer_pair (x' i) (y' i))]
  rw [← integral_finsetSum, ← integral_finsetSum]
  · refine integral_mono (integrable_finsetSum _ (fun i _ => integrable_layer_pair ..))
      (integrable_finsetSum _ (fun i _ => integrable_layer_pair ..)) ?_
    intro t
    simp only [layer]
    split_ifs <;> simp only [sub_zero, Finset.sum_sub_distrib, k]
    · exact sub_le_sub (h t) le_rfl
    · exact h t
  all_goals exact fun i _ => integrable_layer_pair ..

def EqualMarginals (x x' : ι → F L) : Prop :=
  ∀ t, ∑ i, len (cut (x i) t) = ∑ i, len (cut (x' i) t)

lemma EqualMarginals.symm (hx : EqualMarginals x x') : EqualMarginals x' x :=
  fun t => (hx t).symm

lemma pair_ind_le {V V' : ι → L}
    (k : ∑ i, len (V i) = ∑ i, len (V' i))
    (h : ∀ t, ∑ i, len (cut (x i) t ⊓ V i) ≤ ∑ i, len (cut (x' i) t ⊓ V' i)) :
    ∑ i, pair (x i) (indic (V i)) ≤ ∑ i, pair (x' i) (indic (V' i)) :=
  peel (by simpa only [indic, pair_ind] using h)
    (by simpa only [indic, pair_ind, top_inf_eq] using k)

private lemma pair_top_le (hx : EqualMarginals x x') :
    ∑ i, pair (ind ⊤) (x i) ≤ ∑ i, pair (ind ⊤) (x' i) := by
  simp_rw [pair_comm (ind ⊤)]
  exact pair_ind_le rfl fun t => by simpa only [inf_top_eq] using (hx t).le

lemma len_eq (hx : EqualMarginals x x') :
    ∑ i, len (x i) = ∑ i, len (x' i) := by
  simpa only [ind_top, pair_anchor_left, one_mul] using
    (pair_top_le hx).antisymm (pair_top_le hx.symm)

def crossLen (x y : ι → F L) (s t : ℝ) : ℝ :=
  ∑ i, len (cut (x i) s ⊓ cut (y i) t)

lemma pair_le (hx : EqualMarginals x x') (hy : EqualMarginals y y')
    (h : ∀ s t, crossLen x y s t ≤ crossLen x' y' s t) :
    ∑ i, pair (x i) (y i) ≤ ∑ i, pair (x' i) (y' i) := by
  refine peel (fun s => ?_) ((pair_top_le hy).antisymm (pair_top_le hy.symm))
  simp_rw [pair_comm (ind _)]
  refine pair_ind_le (hx s) fun t => ?_
  simp_rw [inf_comm (cut _ t)]
  exact h s t

lemma pair_eq (hx : EqualMarginals x x') (hy : EqualMarginals y y')
    (h : ∀ s t, crossLen x y s t = crossLen x' y' s t) :
    ∑ i, pair (x i) (y i) = ∑ i, pair (x' i) (y' i) :=
  (pair_le hx hy (fun s t => (h s t).le)).antisymm
    (pair_le hx.symm hy.symm (fun s t => (h s t).ge))

lemma size_sq_eq (hx : EqualMarginals x x') :
    ∑ i, size (x i) ^ 2 = ∑ i, size (x' i) ^ 2 := by
  simp_rw [← pair_self]
  refine pair_eq hx hx (fun s t => ?_)
  have h (z : F L) : cut z (max s t) = cut z s ⊓ cut z t :=
    Antitone.map_sup (f := cut z) (isFil_cut z).anti _ _
  simp_rw [crossLen, ← h]
  exact hx _

lemma dist_sq_le (hx : EqualMarginals x x') (hy : EqualMarginals y y')
    (h : ∀ s t, crossLen x y s t ≤ crossLen x' y' s t) :
    ∑ i, dist (x' i) (y' i) ^ 2 ≤ ∑ i, dist (x i) (y i) ^ 2 := by
  simp_rw [dist_sq_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [size_sq_eq hx, size_sq_eq hy]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (pair_le hx hy h) (by norm_num))

end CompareFlags

variable {C : Sheet} {V : C.Ob} [C.Length] [C.Complete]

def StableF (a : V.End) (x : V.Flag) : Prop :=
  ∀ t, Stable a (cut x t)

lemma StableF.indic {a : V.End} {U : Lat V} (h : Stable a U) : StableF a (OAI.NumberTheory.ShaFiniteness.indic U) := by
  intro t
  rw [OAI.NumberTheory.ShaFiniteness.indic, cut_ind]
  split_ifs
  · exact le_top
  · exact h
  · exact (act_bot _).le

/-- Action when a is a unit. -/
def actF (a : V.End) (x : V.Flag) : V.Flag :=
  pushF (act a) x

lemma act_top {a : V.End} (ha : IsUnit a) : act a (⊤ : Lat V) = ⊤ :=
  eq_of_len_eq le_top (len_act_unit ha _)

lemma push_act {a : V.End} (ha : IsUnit a) : Push 1 (act a) := by
  refine Grade.toPush ⟨zero_le_one, act_top ha, act_mono _, fun X => ?_⟩
  rw [one_mul, len_act_unit ha]

lemma cut_actF {a : V.End} (ha : IsUnit a) (x : V.Flag) (t : ℝ) :
    cut (actF a x) t = act a (cut x t) :=
  (push_act ha).cut_pushF x t

lemma dist_actF_le {a : V.End} (ha : IsUnit a) (x y : V.Flag) :
    dist (actF a x) (actF a y) ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    (((push_act ha).dist_pushF_sq_le _ _).trans (one_mul _).le)

lemma actF_mul {a b : V.End} (ha : IsUnit a) (hb : IsUnit b) (x : V.Flag) :
    actF (a*b) x = actF a (actF b x) := by
  refine cut_ext fun t => ?_
  rw [cut_actF (ha.mul hb), cut_actF ha, cut_actF hb, act_mul]

lemma actF_eq_self {a : V.End} {x : V.Flag} (ha : IsUnit a) (hx : StableF a x) :
    actF a x = x := by
  refine cut_ext fun t => ?_
  rw [cut_actF ha]
  exact eq_of_len_eq (hx t) (len_act_unit ha _)

namespace Mask

variable (m : Mask V)

lemma stableF_compl {x : V.Flag} (hx : StableF m.p x) : StableF mᶜ.p x :=
  fun t => m.stable_compl (hx t)

def gradeF : V.Flag → V.Flag :=
  pushF m.grade

lemma push : Push 1 m.grade := by
  refine Grade.toPush ⟨zero_le_one, m.grade_top, m.grade_mono, fun X => ?_⟩
  rw [one_mul, len_grade]

@[simp] lemma cut_gradeF (x : V.Flag) (t : ℝ) :
    cut (m.gradeF x) t = m.grade (cut x t) := m.push.cut_pushF x t

lemma gradeF_fixed {x : V.Flag} (hx : StableF m.p x) : m.gradeF x = x := by
  refine cut_ext fun t => ?_
  rw [cut_gradeF, m.grade_of_stable (hx t)]

lemma stable_gradeF (x : V.Flag) : StableF m.p (m.gradeF x) := by
  intro t
  rw [cut_gradeF]
  exact m.stable_grade _

lemma stable_gradeF_comm {x : V.Flag} {p : V.End} (h : Commute p m.p) (hx : StableF p x) :
    StableF p (m.gradeF x) := by
  intro t
  rw [cut_gradeF]
  exact m.stable_grade_comm h (hx t)

lemma dist_gradeF (x y : V.Flag) :
    dist (m.gradeF x) (m.gradeF y) ^ 2 ≤ dist x y ^ 2 :=
  (m.push.dist_pushF_sq_le x y).trans (one_mul _).le

lemma act_gradeF {p : V.End} (hp : IsUnit p) (h : Commute p m.p) (x : V.Flag) :
    actF p (m.gradeF x) = m.gradeF (actF p x) := by
  refine cut_ext fun t => ?_
  rw [cut_actF hp, cut_gradeF, cut_gradeF, cut_actF hp, m.grade_act h hp]

/-- Signed mean for mask-stable flags. -/
def contrast (x : V.Flag) : ℝ :=
  pair x (indic mᶜ.space) - pair x (indic m.space)

@[simp] lemma contrast_compl (x : V.Flag) : mᶜ.contrast x = -m.contrast x := by
  simp [contrast]

end Mask

namespace Pencil.Fork
open CompareFlags

variable (f : Fork V) {x y : V.Flag}

lemma push (b) : Push 2 (f.out b) := by
  refine ⟨by norm_num, f.out_bot b, f.out_top b, fun U W => ?_⟩
  unfold gap
  rw [mul_sub, ← f.lengths, ← f.lengths]
  have h := len_mono <|
    le_inf (f.out_mono b (inf_le_left (a := U) (b := W))) (f.out_mono b inf_le_right)
  have k := len_mono (f.out_mono (!b) (inf_le_left (a := U) (b := W)))
  cases b <;> simp only [Bool.not_false, Bool.not_true] at k <;> linarith

def outF (b : Bool) : V.Flag → V.Flag :=
  pushF (f.out b)

@[simp] lemma cut_outF (b) (x : V.Flag) (t : ℝ) :
    cut (f.outF b x) t = f.out b (cut x t) := (f.push b).cut_pushF x t

lemma act_outF {p : V.End} (h : f.Keeps p) (hp : IsUnit p) (x : V.Flag) (b) :
    actF p (f.outF b x) = f.outF b (actF p x) := by
  refine cut_ext fun t => ?_
  rw [cut_actF hp, cut_outF, cut_outF, cut_actF hp, f.act_out h hp]

lemma stable_outF_false {p q : V.End} (hx : StableF p x)
    (h : ∀ a, p * f.lo.r a = f.lo.r a * q) : StableF q (f.outF false x) := by
  intro t
  rw [cut_outF]
  exact f.stable_out_false (hx t) h

lemma stable_outF_true {p q : V.End} (hx : StableF p x)
    (h : ∀ a, q * f.hi.i a = f.hi.i a * p) : StableF q (f.outF true x) := by
  intro t
  rw [cut_outF]
  exact f.stable_out_true (hx t) h

lemma stable_outF {p : V.End} (h : f.Keeps p) (hx : StableF p x) (b) :
    StableF p (f.outF b x) := by
  intro t
  rw [cut_outF]
  exact f.stable_out h (hx t) _

lemma marginal_outF (x : V.Flag) :
    EqualMarginals (fun _ => x) (fun b => f.outF b x) := by
  intro t
  simp only [Fintype.sum_bool, cut_outF]
  rw [← two_mul, ← f.lengths, add_comm]

lemma len_outF (x : V.Flag) :
    len (f.outF false x) + len (f.outF true x) = 2 * len x := by
  rw [add_comm, two_mul]
  simpa only [Fintype.sum_bool] using (len_eq (f.marginal_outF x)).symm

lemma pair_outF (hx : StableF f.m.p x) (hy : StableF f.m.p y) :
    pair (f.outF false x) (f.outF false y) +
      pair (f.outF true x) (f.outF true y) = 2 * pair x y := by
  have H := pair_eq (f.marginal_outF x) (f.marginal_outF y) (by
    intro s t
    simp only [crossLen, Fintype.sum_bool, cut_outF, ← f.out_inf _ (hx s) (hy t)]
    rw [← two_mul, ← f.lengths, add_comm])
  rw [add_comm, two_mul]
  simpa only [Fintype.sum_bool] using H.symm

lemma dist_outF (x y : V.Flag) :
    dist (f.outF false x) (f.outF false y) ^ 2 +
      dist (f.outF true x) (f.outF true y) ^ 2 ≤ 2 * dist x y ^ 2 := by
  have H := dist_sq_le (f.marginal_outF x) (f.marginal_outF y) (by
    intro s t
    simp only [crossLen, Fintype.sum_bool, cut_outF]
    rw [← two_mul, ← f.lengths, add_comm]
    apply add_le_add <;>
      exact len_mono (le_inf (f.out_mono _ inf_le_left) (f.out_mono _ inf_le_right)))
  rw [add_comm, two_mul]
  simpa only [Fintype.sum_bool] using H

lemma outF_indic (b) (U : Lat V) :
    f.outF b (indic U) = indic (f.out b U) := (f.push b).pushF_indic U

lemma pair_mask_outF {m : Mask V} (h : f.Keeps m.p) (hx : StableF f.m.p x) :
    pair (f.outF false x) (indic m.space) + pair (f.outF true x) (indic m.space) =
      2 * pair x (indic m.space) := by
  simpa only [outF_indic, f.fixed h] using
    f.pair_outF hx (StableF.indic (m.stable_space h.mask))

lemma contrast_outF {m : Mask V} (h : f.Keeps m.p) (hx : StableF f.m.p x) :
    m.contrast (f.outF false x) + m.contrast (f.outF true x) = 2 * m.contrast x := by
  unfold Mask.contrast
  rw [sub_add_sub_comm, f.pair_mask_outF h hx, f.pair_mask_outF (f.keeps_compl h) hx, mul_sub]

lemma contrast_self (hx : StableF f.m.p x) :
    len (f.outF true x) - len (f.outF false x) = 2 * f.m.contrast x := by
  unfold Mask.contrast
  have k := f.pair_outF hx (StableF.indic (f.m.stable_space (Commute.refl _)))
  have l := f.pair_outF hx
    (StableF.indic (f.mᶜ.stable_space (f.m.commute_compl (Commute.refl _))))
  rw [mul_sub, ← k, ← l]
  have kn : f.hi.copy f.m.space = ⊥ := by
    rw [← f.hi.copy_act, f.m.kills_compl le_rfl, f.hi.copy_bot]
  have dd : f.mᶜ.space ⊓ f.m.space = ⊥ := by rw [inf_comm, f.m.disjoint]
  simp [outF_indic, out, kn, dd, indic]
  rw [ind_top, ind_bot]
  simp

end Pencil.Fork
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
