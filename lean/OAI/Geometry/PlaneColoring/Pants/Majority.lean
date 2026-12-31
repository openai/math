module

public import OAI.Geometry.PlaneColoring.Pants.Hole
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

/-! ### A majority of three disks

Following the majority disk lemma, with an algebraic uniqueness
argument. A direction through a point is balanced when the transverse
coordinates of the samples have minimum the negative of the maximum. At
an exterior point, orient toward the point from each far sample. We'll use
that this orientation points outward also from *any pair midpoint*.
-/

namespace Majority

abbrev Index := Fin 3

structure Samples where
  z : Index → ℂ
  diam : ∀ i j, dist (z i) (z j) ≤ 1.001

variable (s : Samples)

/-- Centroid. -/
def p : ℂ := (s.z 0 + s.z 1 + s.z 2) / 3

lemma dist_p (i) : dist (p s) (s.z i) < 0.72 := by
  have h : ∀ j k, s.z 0 + s.z 1 + s.z 2 = s.z i + s.z j + s.z k →
      dist (p s) (s.z i) < 0.72 := by
    intro j k e
    rw [dist_eq_norm, p, e, show
      (s.z i + s.z j + s.z k) / 3 - s.z i =
      (s.z j - s.z i + (s.z k - s.z i)) / 3 by ring, norm_div]
    norm_num
    have b := norm_add_le (s.z j - s.z i) (s.z k - s.z i)
    rw [← dist_eq_norm (s.z j), ← dist_eq_norm (s.z k)] at b
    linarith [s.diam j i, s.diam k i]
  fin_cases i
  · exact h 1 2 rfl
  · apply h 0 2; change _ = s.z 1 + _ + _; abel
  · apply h 0 1; change _ = s.z 2 + _ + _; abel

abbrev Pair := {w : Index × Index // w.1 ≠ w.2}

def D : Set ℂ :=
  ⋃ w : Pair, ball (s.z w.val.1) 0.72 ∩ ball (s.z w.val.2) 0.72

lemma op : IsOpen (D s) :=
  isOpen_iUnion fun _ => isOpen_ball.inter isOpen_ball

lemma home : p s ∈ D s := mem_iUnion.mpr
  ⟨⟨(0,1), by decide⟩, dist_p s _, dist_p s _⟩

lemma small : D s ⊆ closedBall (p s) 4 := by
  intro x hx
  obtain ⟨w,hx,_⟩ := mem_iUnion.mp hx
  exact mem_closedBall.mpr (calc
    _ ≤ _ := dist_triangle x (s.z w.val.1) (p s)
    _ ≤ 0.72 + 0.72 := add_le_add (mem_ball.mp hx).le
      (by rw [dist_comm]; exact (dist_p s _).le)
    _ ≤ 4 := by norm_num)

lemma conn : IsPreconnected (D s) :=
  isPreconnected_iUnion ⟨p s, mem_iInter.mpr fun _ => ⟨dist_p s _, dist_p s _⟩⟩
    fun _ => ((convex_ball ..).inter (convex_ball ..)).isPreconnected

lemma apart {F : Set ℂ} (h : ∀ x ∈ F, ∀ i j, i ≠ j →
    0.72 < dist x (s.z i) ∨ 0.72 < dist x (s.z j)) :
    Disjoint (closure (D s)) F := by
  rw [D, closure_iUnion_of_finite]
  refine disjoint_left.mpr ?_
  intro x hx hx'
  obtain ⟨w,hx⟩ := mem_iUnion.mp hx
  rcases h x hx' _ _ w.property with h | h
  · exact h.not_ge (closure_ball_subset_closedBall (closure_mono inter_subset_left hx))
  · exact h.not_ge (closure_ball_subset_closedBall (closure_mono inter_subset_right hx))

def Far (x : ℂ) (i : Index) : Prop := 0.72 ≤ dist x (s.z i)

lemma far_pair {x} (hx : x ∉ D s) {i j : Index} (hij : i ≠ j) :
    Far s x i ∨ Far s x j := by
  unfold Far
  by_contra! h
  exact hx (mem_iUnion.mpr ⟨⟨(i,j), hij⟩, h⟩)

lemma common_far {x y} (hx : x ∉ D s) (hy : y ∉ D s) :
    ∃ i, Far s x i ∧ Far s y i := by
  have two : ∃ i j, i ≠ j ∧ Far s x i ∧ Far s x j := by
    rcases far_pair s hx (i:=0) (j:=1) (by decide) with h|h
    · rcases far_pair s hx (i:=1) (j:=2) (by decide) with h'|h'
      · exact ⟨0,1,by decide,h,h'⟩
      · exact ⟨0,2,by decide,h,h'⟩
    · rcases far_pair s hx (i:=0) (j:=2) (by decide) with h'|h'
      · exact ⟨1,0,by decide,h,h'⟩
      · exact ⟨1,2,by decide,h,h'⟩
  obtain ⟨i,j,hij,hi,hj⟩ := two
  rcases far_pair s hy hij with h|h
  · exact ⟨i,hi,h⟩
  · exact ⟨j,hj,h⟩

def opp (u : UnitAddCircle) : UnitAddCircle := u + ((1/2 : ℝ) : UnitAddCircle)

lemma opp_opp (u) : opp (opp u) = u := by
  rw [opp, opp, add_assoc, ← AddCircle.coe_add, add_halves,
    AddCircle.coe_period, add_zero]

lemma unit_opp (u) : unit (opp u) = -unit u := by
  rw [opp, unit_add, unit_coe, show 2 * Real.pi * (1/2) = Real.pi by ring,
    Complex.exp_pi_mul_I, mul_neg, mul_one]

def coord (x : ℂ) (u : UnitAddCircle) (i : Index) : ℂ := (x - s.z i) * conj (unit u)

def top (x : ℂ) (u : UnitAddCircle) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => (coord s x u i).im)

lemma coord_opp (x u i) : coord s x (opp u) i = -coord s x u i := by
  simp [coord, unit_opp]

lemma norm_coord (x u i) : ‖coord s x u i‖ = dist x (s.z i) := by
  simp [coord, dist_eq_norm]

lemma sub_coord (x u i j) :
    ‖coord s x u i - coord s x u j‖ ≤ 1.001 := by
  rw [coord, coord, ← sub_mul, sub_sub_sub_cancel_left]
  simpa [dist_eq_norm] using s.diam j i

lemma atTop (x u) : ∃ i, (coord s x u i).im = top s x u := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => (coord s x u i).im)
  exact ⟨_,e.symm⟩

lemma top_cont {X : Type*} [TopologicalSpace X] {a : X → ℂ} {b : X → UnitAddCircle}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun z => top s (a z) (b z) := by
  exact Continuous.finset_sup'_apply
    (f:=fun i z => (coord s (a z) (b z) i).im) _ (fun _ _ => by unfold coord; fun_prop)

def Balanced (x : ℂ) (u : UnitAddCircle) : Prop := top s x u = top s x (opp u)

lemma exists_balanced (x) : ∃ u, Balanced s x u := by
  let f := fun u => top s x u - top s x (opp u)
  have hc : Continuous f :=
    (top_cont s continuous_const continuous_id).sub
      (top_cont s continuous_const (continuous_id.add continuous_const))
  have e : f (opp 0) = - f 0 := by simp [f,opp_opp]
  obtain ⟨u,v,hu,hv⟩ : ∃ u v, f u ≤ 0 ∧ 0 ≤ f v := by
    rcases le_total (f 0) 0 with h|h
    · exact ⟨0,opp 0,h,by linarith⟩
    · exact ⟨opp 0,0,by linarith,h⟩
  obtain ⟨w,_,ew⟩ := isPreconnected_univ.intermediate_value
    (mem_univ u) (mem_univ v) hc.continuousOn ⟨hu,hv⟩
  exact ⟨w, sub_eq_zero.mp ew⟩

variable {s}

lemma bal_opp {x u} (hb : Balanced s x u) : Balanced s x (opp u) := by
  unfold Balanced; rw [opp_opp]; exact hb.symm

lemma bal_min {x u} (hb : Balanced s x u) :
    ∃ i, (coord s x u i).im = -top s x u := by
  obtain ⟨i,e⟩ := atTop s x (opp u)
  rw [coord_opp, Complex.neg_im, ← hb] at e
  exact ⟨i,by linarith⟩

lemma bal_im {x u} (hb : Balanced s x u) (i) :
    |(coord s x u i).im| ≤ top s x u := by
  have l (v) : (coord s x v i).im ≤ top s x v :=
    Finset.le_sup' (f:=fun j => (coord s x v j).im) (Finset.mem_univ i)
  have r := l (opp u)
  rw [coord_opp, Complex.neg_im, ← hb] at r
  exact abs_le.mpr ⟨by linarith, l u⟩

lemma bal_im' {x u} (hb : Balanced s x u) (i) :
    |(coord s x u i).im| ≤ 0.501 := by
  obtain ⟨j,hj⟩ := atTop s x u
  obtain ⟨k,hk⟩ := bal_min hb
  have h := le_trans (Complex.im_le_norm _) (sub_coord s x u j k)
  rw [Complex.sub_im, hj, hk] at h
  linarith [bal_im hb i]

lemma bal_re {x u} (hb : Balanced s x u) {i} (hi : Far s x i) :
    0.51 < |(coord s x u i).re| := by
  have e : 0.72 ≤ ‖coord s x u i‖ := by rw [norm_coord]; exact hi
  by_contra! h
  nlinarith only [e, show ‖coord s x u i‖^2 = ((coord s x u i).re)^2 + ((coord s x u i).im)^2 by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring,
    sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2,
    sq_le_sq' (abs_le.mp (bal_im' hb i)).1 (abs_le.mp (bal_im' hb i)).2]

structure Out (s : Samples) (x : ℂ) (u : UnitAddCircle) : Prop where
  bal : Balanced s x u
  sums : ∀ i j, i ≠ j → 0.01 ≤ (coord s x u i).re + (coord s x u j).re

lemma exists_out {x} (hx : x ∉ D s) : ∃ u, Out s x u := by
  obtain ⟨k,hk,_⟩ := common_far s hx hx
  obtain ⟨u,hb,hpos⟩ : ∃ u, Balanced s x u ∧ 0.51 < (coord s x u k).re := by
    obtain ⟨u,hb⟩ := exists_balanced s x
    rcases lt_abs.mp (bal_re hb hk) with h|h
    · exact ⟨u,hb,h⟩
    · exact ⟨opp u,bal_opp hb,by rw [coord_opp,Complex.neg_re]; linarith⟩
  have low (i) : -0.491 ≤ (coord s x u i).re := by
    have h := le_trans (Complex.re_le_norm _) (sub_coord s x u k i)
    rw [Complex.sub_re] at h; linarith
  refine ⟨u,hb,?_⟩
  intro i j hij
  have hi := low i
  have hj := low j
  rcases far_pair s hx hij with h | h <;>
    rcases lt_abs.mp (bal_re hb h) with h'|h' <;> linarith

lemma out_far {x u} (h : Out s x u) {i} (hi : Far s x i) :
    0.51 < (coord s x u i).re := by
  obtain ⟨j,hji⟩ := exists_ne i
  have l := le_trans (Complex.re_le_norm _) (sub_coord s x u j i)
  rw [Complex.sub_re] at l
  rcases lt_abs.mp (bal_re h.bal hi) with h'|h' <;> linarith [h.sums j i hji]

def center (s : Samples) (x : ℂ) (u : UnitAddCircle) : ℂ :=
  (x-p s) * conj (unit u)

lemma center_prop {x u} (h : Out s x u) :
    0 < (center s x u).re ∧ |(center s x u).im| ≤ 0.501 := by
  have e : 3 * center s x u = coord s x u 0 + coord s x u 1 + coord s x u 2 := by
    unfold center coord p
    ring
  constructor
  · have l := congrArg Complex.re e
    norm_num at l
    linarith [h.sums 0 1 (by decide), h.sums 1 2 (by decide), h.sums 2 0 (by decide)]
  · have l := congrArg Complex.im e
    norm_num at l
    rw [abs_le]; constructor <;>
      linarith [abs_le.mp (bal_im' h.bal 0), abs_le.mp (bal_im' h.bal 1),
        abs_le.mp (bal_im' h.bal 2)]

private lemma tilt {z t : ℂ} (hz : 0 < z.re) (hy : z.im ≤ 0)
    (hwt : 0 < (z*t).re) (hwy : 0 ≤ (z*t).im) :
    0 ≤ t.im ∧ (t.im = 0 → 0 < t.re) := by
  rw [Complex.mul_re] at hwt
  rw [Complex.mul_im] at hwy
  have l (hi : t.im ≤ 0) : 0 < t.re := by nlinarith
  constructor
  · by_contra! h
    nlinarith [l h.le]
  · exact fun h => l h.le

private lemma coord_turn (s : Samples) (x u v i) :
    coord s x u i * unit (u-v) = coord s x v i := by
  have e : unit u * conj (unit u) = 1 := by simp [Complex.mul_conj']
  rw [coord, coord, unit_sub]
  linear_combination ((x - s.z i) * conj (unit v)) * e

/-- Compare putative directions using the sum at two samples: pick indices
covering a transverse minimizer of one and maximizer of the other. -/
private lemma out_tilt {x u v} (hu : Out s x u) (hv : Out s x v) :
    0 ≤ (unit (u-v)).im ∧ ((unit (u-v)).im = 0 → 0 < (unit (u-v)).re) := by
  obtain ⟨i,hi⟩ := bal_min hu.bal
  obtain ⟨k,hk⟩ := atTop s x v
  obtain ⟨j,hij,hit⟩ : ∃ j, i ≠ j ∧ (i=k ∨ j=k) := by
    by_cases e : i=k
    · obtain ⟨j,h⟩ := exists_ne i; exact ⟨j,h.symm,.inl e⟩
    · exact ⟨k,e,.inr rfl⟩
  apply tilt (z := coord s x u i + coord s x u j)
  · rw [Complex.add_re]; linarith [hu.sums i j hij]
  · rw [Complex.add_im, hi]
    linarith [abs_le.mp (bal_im hu.bal j)]
  · rw [add_mul, coord_turn, coord_turn, Complex.add_re]
    linarith [hv.sums i j hij]
  · rw [add_mul, coord_turn, coord_turn, Complex.add_im]
    rcases hit with e|e <;> subst k <;>
      linarith [abs_le.mp (bal_im hv.bal i), abs_le.mp (bal_im hv.bal j)]

lemma out_unique {x u v} (hu : Out s x u) (hv : Out s x v) : u=v := by
  have l := (out_tilt hv hu).1
  rw [← neg_sub u v, unit_neg, Complex.conj_im] at l
  have r := out_tilt hu hv
  have hi : (unit (u-v)).im = 0 := by linarith [r.1]
  apply sub_eq_zero.mp
  apply unit_inj
  rw [unit_zero]
  apply Complex.ext _ hi
  rw [Complex.one_re]
  have h := Complex.sq_norm (unit (u-v))
  rw [norm_unit, Complex.normSq_apply, hi] at h
  nlinarith [r.2 hi]

lemma out_cont {g : ℂ → UnitAddCircle} (hg : ∀ x ∈ (D s)ᶜ, Out s x (g x)) :
    ContinuousOn g (D s)ᶜ := by
  let G := {p : ℂ × UnitAddCircle | Out s p.1 p.2}
  have e : G = {p | Balanced s p.1 p.2} ∩ ⋂ i, ⋂ j, ⋂ _ : i ≠ j,
      {p | 0.01 ≤ (coord s p.1 p.2 i).re + (coord s p.1 p.2 j).re} := by
    ext p
    simp only [G, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,b⟩
  have hc : IsClosed G := by
    rw [e]
    exact (isClosed_eq (top_cont s continuous_fst continuous_snd)
      (top_cont s continuous_fst (continuous_snd.add continuous_const))).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by unfold coord; fun_prop))
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨_, isClosedMap_fst_of_compactSpace _ (hc.inter (ht.preimage continuous_snd)), ?_⟩
  ext x
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨⟨(x,g x),⟨hg x hx,h⟩,rfl⟩,hx⟩
  · rintro ⟨⟨⟨x,u⟩,⟨h,ht⟩,rfl⟩,hx⟩
    have he := out_unique (hg x hx) (show Out s x u from h)
    exact ⟨show g x ∈ t by rw [he]; exact ht,hx⟩

lemma out_radial {x u} (hu : Out s x u) :
    ∃ a : ℝ, 0 ≤ a ∧ dist (x-p s) (a • unit u) ≤ 4 := by
  obtain ⟨h,l⟩ := center_prop hu
  refine ⟨_,h.le,?_⟩
  let c := center s x u
  have e : ‖c - c.re‖ ≤ 4 := by
    have he : c - c.re = (c.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact l.trans (by norm_num)
  have he : (x - p s - c.re • unit u) * conj (unit u) = c - c.re := by
    rw [sub_mul, smul_mul_assoc, Complex.mul_conj', norm_unit]
    simp [c,center]
  rw [← he, norm_mul, Complex.norm_conj, norm_unit, mul_one] at e
  exact (dist_eq_norm ..).trans_le e

lemma out_diff {g : ℂ → UnitAddCircle} (hg : ∀ x ∈ (D s)ᶜ, Out s x (g x)) :
    RealLift (fun x => g x - polar (p s) x) (D s)ᶜ := by
  apply realLift_of_pos ((out_cont hg).sub (continuousOn_polar (fun h => h (home s))))
  intro x hx
  have hc := (center_prop (hg x hx)).1
  rw [center, ← unit_polar, smul_mul_assoc, ← unit_sub, Complex.smul_re, smul_eq_mul,
    ← neg_sub (g x), unit_neg, Complex.conj_re] at hc
  exact pos_of_mul_pos_right hc dist_nonneg

lemma out_width {g : ℂ → UnitAddCircle} (hg : ∀ x ∈ (D s)ᶜ, Out s x (g x)) :
    ∀ x ∈ (D s)ᶜ, ∀ y ∈ (D s)ᶜ, 1/2 ≤ dist (g x) (g y) → 1 < dist x y := by
  intro x hx y hy hm
  obtain ⟨i,hix,hiy⟩ := common_far s hx hy
  have e : (x-y) * conj (unit (g x)) = coord s x (g x) i + coord s y (g y) i := by
    unfold coord
    rw [unit_eq_neg_of_half hm, map_neg]
    ring
  have h := Complex.re_le_norm ((x-y) * conj (unit (g x)))
  rw [norm_mul, Complex.norm_conj, norm_unit, mul_one, ← dist_eq_norm, e, Complex.add_re] at h
  linarith [out_far (hg _ hx) hix, out_far (hg _ hy) hiy]

theorem hole {F : Set ℂ} (s : Samples) (h : ∀ x ∈ F, ∀ i j, i ≠ j →
    0.72 < dist x (s.z i) ∨ 0.72 < dist x (s.z j)) :
    ∃ H : Hole, (∀ i, dist H.p (s.z i) < 0.72) ∧ Disjoint (closure H.D) F := by
  choose! g hg using (fun x (hx : x ∈ (D s)ᶜ) => exists_out hx)
  exact ⟨⟨p s, D s, g, op s, home s, conn s, small s, out_cont hg, out_diff hg,
    fun x hx => out_radial (hg x hx), out_width hg⟩, dist_p s, apart s h⟩

end Majority
end OAI.Geometry.PlaneColoring.Pants
