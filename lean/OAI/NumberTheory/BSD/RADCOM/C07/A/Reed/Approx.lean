module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Reed.Diagonals
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.AxisTest
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap

/-!
# Approximation in AxisDirect
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Reed

open Sheet Single Set Filter Topology

variable {J : Type}
variable {a c t : ℝ} {s : Finset J} {b d : J → ℝ}

/-- To prove the direct bound for a full AxisPack, it suffices on rational
trials inside that pack. -/
private theorem approx (h : AxisPack a c t s b d)
    (ha : 0 < a) (hc : 0 < c)
    {m target : ℝ} (hm : 0 ≤ m)
    (test : ∀ t' b' d', Thin t' → t' ≤ t → (∀ i ∈ s, b' i ≤ b i) →
      (∀ i ∈ s, d' i ≤ d i) → Trial (a-t') c s b' d' →
      m * (t'/a + ∑ i ∈ s, b' i / a * (d' i / c)) ≤ target) :
    m * (t/a + ∑ i ∈ s, b i / a * (d i / c)) ≤ target := by
  let f (r : ℝ) := m * (r*t/a + ∑ i ∈ s, r*b i / a * (r*d i / c))
  suffices f 1 ≤ target by simpa [f] using this
  have cont : Continuous f := by unfold f; fun_prop
  refine le_of_tendsto (cont.continuousWithinAt (s := Iio 1)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  obtain ⟨u,ru,u1⟩ := exists_between hr.2
  have u0 := hr.1.trans ru
  have lower (x : ℝ) (hx : 0 ≤ x) : ∃ y, Thin y ∧ r*x ≤ y ∧ y ≤ u*x ∧ y ≤ x := by
    rcases hx.eq_or_lt with hx0 | hx0
    · subst x; exact ⟨0,.zero,by simp⟩
    obtain ⟨q,hq,qu⟩ := exists_rat_btwn ((mul_lt_mul_iff_of_pos_right hx0).mpr ru)
    exact ⟨q,⟨.cast q,(mul_nonneg hr.1.le hx).trans hq.le⟩,hq.le,qu.le,
      qu.le.trans (mul_le_of_le_one_left hx u1.le)⟩
  obtain ⟨t',ht,tr,-,tt⟩ := lower t h.d_nonneg
  choose! b' hb br bu bb using fun i hi => lower (b i) (h.y_nonneg i hi)
  choose! d' hd dr du dd using fun i hi => lower (d i) (h.z_nonneg i hi)
  have pa := sub_pos.mpr h.d_lt
  have ta := sub_le_sub_left tt a
  have hp := harm_pos pa hc
  have trial : Trial (a-t') c s b' d' := by
    refine ⟨hb,hd,?_,?_⟩
    · obtain ⟨q,hq,qlt⟩ := exists_rat_btwn (mul_lt_of_lt_one_left hp u1)
      refine ⟨q,⟨.cast q,(mul_pos u0 hp).le.trans hq.le⟩,
        qlt.trans_le (harm_mono pa hc ta le_rfl), ?_⟩
      intro i hi
      refine (add_le_add (bu i hi) (du i hi)).trans ?_
      rw [← mul_add]
      exact (mul_le_mul_of_nonneg_left (h.small i hi) u0.le).trans hq.le
    · refine (Finset.sum_le_sum bu).trans_lt ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left h.total u0.le).trans_lt
        ((mul_lt_of_lt_one_left (add_pos pa hc) u1).trans_le (add_le_add ta le_rfl))
  refine le_trans ?_ (test t' b' d' ht tt bb dd trial)
  refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right tr ha.le)
    (Finset.sum_le_sum fun i hi => ?_)) hm
  exact mul_le_mul (div_le_div_of_nonneg_right (br i hi) ha.le)
    (div_le_div_of_nonneg_right (dr i hi) hc.le)
    (div_nonneg (mul_nonneg hr.1.le (h.z_nonneg i hi)) hc.le)
    (div_nonneg (hb i hi).nn ha.le)

variable {C : Sheet} {X : C.Ob} {q : C.Charge} (v : IsValOn ⊥ X.full q)
include v

private lemma meet_le {u : C.Cut} {w : J → C.Cut}
    (hu : u ≤ X.full) (hw : ∀ i ∈ s, w i ≤ X.full) :
    q.codim X (fmeet u s w) ≤ q.codim X u + ∑ i ∈ s, q.codim X (w i) := by
  have g (x : C.Cut) (hx : x ≤ X.full) : rankGap q X.full x = q.codim X x := by
    rw [rankGap, inf_eq_right.mpr hx]
    rfl
  rw [← g _ ((fmeet_le_self ..).trans hu), ← g u hu]
  refine (v.gap_fmeet_right ⟨bot_le,le_rfl⟩ ⟨bot_le,hu⟩
    (fun i hi => ⟨bot_le,hw i hi⟩)).trans ?_
  exact add_le_add le_rfl (Finset.sum_le_sum fun i hi => (g _ (hw i hi)).le)

variable [Infinite J]
  {Y Z : J → ℝ → C.Cut}
  (f : CompatibleFans ⊥ X.full a c Y Z)
include f

theorem codim_rectangle {r t} (i : J) (hr : r ∈ Icc 0 a) (ht : t ∈ Icc 0 c) :
    q.codim X (Y i r ⊔ Z i t) = (q X.full - q ⊥) * (r/a * (t/c)) := by
  calc
    _ = (q X.full - q (Y i r)) * (min (max t 0) c / c) :=
      f.right.rank_sup v (f.stable_left i r) i t
    _ = _ := by
      rw [f.left.rank v i hr, max_eq_left ht.1, min_eq_left ht.2,mul_assoc]

theorem axisDirect (sep : ∀ {u s y z}, Thin u → u < a → Trial (a-u) c s y z →
      ∀ {j}, j ∉ s → Sep X (Y j u) s (fun i => Y i (y i) ⊔ Z i (z i))) :
    AxisDirect ⊥ X.full q a c Y Z := by
  intro t s b d h j hj
  have bound i (hi : i ∈ s) : b i ≤ a ∧ d i ≤ c := by
    have ht := sub_pos.mpr h.d_lt
    exact ⟨le_trans ((le_add_of_nonneg_right (h.z_nonneg i hi)).trans (h.small i hi))
      ((harm_lt_left ht f.right.pos).le.trans (sub_le_self a h.d_nonneg)),
      ((le_add_of_nonneg_left (h.y_nonneg i hi)).trans (h.small i hi)).trans
        (harm_lt_right ht f.right.pos).le⟩
  have le i r u := sup_le (f.left.le_hi i r) (f.right.le_hi i u)
  have fee {u} {y z : J → ℝ} (hu : u ∈ Icc 0 a)
      (hy : ∀ i ∈ s, y i ∈ Icc 0 a) (hz : ∀ i ∈ s, z i ∈ Icc 0 c) :
      (q X.full - q ⊥) * (u/a + ∑ i ∈ s, y i / a * (z i / c)) =
        q.codim X (Y j u) + ∑ i ∈ s, q.codim X (Y i (y i) ⊔ Z i (z i)) := by
    rw [mul_add,Finset.mul_sum]
    exact congrArg₂ (· + ·) (f.left.rank v j hu).symm
      (Finset.sum_congr rfl fun i hi => (codim_rectangle v f i (hy i hi) (hz i hi)).symm)
  apply le_antisymm
  · rw [fee ⟨h.d_nonneg,h.d_lt.le⟩ (fun i hi => ⟨h.y_nonneg i hi,(bound i hi).1⟩)
      (fun i hi => ⟨h.z_nonneg i hi,(bound i hi).2⟩)]
    exact meet_le v (f.left.le_hi ..) (fun i _ => le i _ _)
  have mono {u v'} (h : u ≤ v') (k : v' ≤ X.full) : q u ≤ q v' :=
    v.mono ⟨bot_le,h.trans k⟩ ⟨bot_le,k⟩ h
  refine approx h f.left.pos f.right.pos (sub_nonneg.mpr (mono bot_le le_rfl)) ?_
  intro u y z hu ut yb zd pack
  have lt := ut.trans_lt h.d_lt
  rw [fee ⟨hu.nn,lt.le⟩
    (fun i hi => ⟨(pack.thinX i hi).nn,(yb i hi).trans (bound i hi).1⟩)
    (fun i hi => ⟨(pack.thinY i hi).nn,(zd i hi).trans (bound i hi).2⟩),
    ← (sep hu lt pack hj).codim (f.left.le_hi ..) (fun i _ => le i _ _)]
  exact sub_le_sub le_rfl (mono (fmeet_mono (f.left.anti j ut)
      (fun i hi => sup_le_sup (f.left.anti i (yb i hi)) (f.right.anti i (zd i hi))))
    ((fmeet_le_self ..).trans (f.left.le_hi ..)))

end OAI.NumberTheory.BSD.RADCOM.Cones.Reed
