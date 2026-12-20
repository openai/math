module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Polar
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Prism
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.IceLimits
import OAI.NumberTheory.EllipticRank.Star.Screen.Margin

/-!
# Cube cost lower bound

For an Ice with a Euclidean flat, there is a contraction (for all widths),
retaining the flat, where every point looks Euclidean w.r.t. that flat.
Here we streamline taking tangents by minimizing for contraction.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits AffineMap Filter Topology
open scoped RealInnerProductSpace Classical

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Ice

variable {S : Type} {p : Ice S ℚ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → S}

def Plane (p : Ice S ℚ) (f : E → S) : Prop :=
  ∀ x y, p.dist (f x) (f y) = dist x y

def Tight (p : Ice S ℚ) (f : E → S) : Prop :=
  p.Plane f ∧ ∀ q : Ice S ℚ, q.Plane f → q.width ≤ p.width → q.width = p.width

omit [InnerProductSpace ℝ E] in
lemma tighten (hf : p.Plane f) : ∃ q : Ice S ℚ, q.width ≤ p.width ∧ q.Tight f := by
  let := Preorder.lift fun q : Ice S ℚ => OrderDual.toDual q.width
  refine (zorn_le_nonempty₀ {q : Ice S ℚ | q.Plane f} ?_ p hf).imp fun q h =>
    ⟨h.1,h.2.1,fun r hr hrq => le_antisymm hrq (h.2.2 hr hrq)⟩
  intro c hc hch y hy
  have : Nonempty c := ⟨⟨y,hy⟩⟩
  have : IsDirectedOrder c := by
    constructor
    intro a b
    obtain ⟨z,hz,h⟩ := hch.directedOn a a.prop b b.prop
    exact ⟨⟨z,hz⟩, h⟩
  let u : Ultrafilter c := Ultrafilter.of atTop
  have below (z) (hz : z ∈ c) : ∀ᶠ i in u.toFilter, i.val.width ≤ z.width :=
    Ultrafilter.of_le _ (eventually_ge_atTop (⟨z,hz⟩ : c))
  obtain ⟨q,hq⟩ := limit u Subtype.val (f 0) (fun x => ⟨y.dist x (f 0),
    (below y hy).mono fun i h => by rw [QPrice.dist_eq,QPrice.dist_eq]; exact h _⟩)
  exact ⟨q,fun x z => tendsto_nhds_unique_of_eventuallyEq (hq.dist ..) tendsto_const_nhds
    (.of_forall fun i => hc i.prop x z), fun z hz t => le_of_tendsto (hq.width t)
      ((below z hz).mono fun _ h => h t)⟩

lemma Tight.reverse (hp : p.Tight f) (x z : E) (y : S) :
    p.dist (f x) y ^ 2 + p.dist (f z) y ^ 2 ≤
      2 * p.dist (f (lineMap z x (1/2 : ℝ))) y ^ 2 + dist z x ^ 2 / 2 := by
  have ht : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨T,q,g,h,W,D,H⟩ := p.fill (fun _ => f z) id _ (fun _ => ht)
  simp only [id_eq] at H
  let r : Ice S ℚ := rescale (q.pull h) zero_le_two
  have rwid : r.width ≤ p.width := by
    intro s
    rw [rescale_width]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [QPrice.width_empty]
    have c := q.joint_width s _ _ h ht H
    rw [W, QPrice.pull_width _ (fun _ => g (f z)), Finset.image_const hs,
      q.width_singleton_na] at c
    linarith only [c]
  let m (x : E) := lineMap z x (1/2 : ℝ)
  have reach (a : E) : q.Between (1/2) (g (f z)) (g (f a)) (g (f (m a))) :=
    q.between_flat (f := g ∘ f) (fun _ _ => (D ..).trans (hp.1 ..)) z a ht
  have zero (a : E) : q.dist (h (f a)) (g (f (m a))) = 0 := by
    have c := q.joint_dist ht (H (f a)) (reach a)
    simpa [dist_self] using le_antisymm c (by simp [dist_self]; exact q.dist_nonneg ..)
  have rf : r.Plane f := by
    intro a b
    rw [rescale_dist, QPrice.pull_dist, q.zero_eq (zero a), q.dist_comm, q.zero_eq (zero b),
      q.dist_comm, D, hp.1]
    unfold m
    rw [lineMap_apply_module,lineMap_apply_module,dist_add_left, dist_smul₀, Real.norm_of_nonneg ht.1]
    ring
  have e : p.dist (f x) y = 2 * q.dist (h y) (g (f (m x))) := by
    have a : p.dist (f x) y = r.dist (f x) y := by
      rw [QPrice.dist_eq,QPrice.dist_eq,hp.2 r rf rwid]
    rw [a, rescale_dist, QPrice.pull_dist, q.zero_eq (zero x), q.dist_comm]
  have c := q.cat ht (H y) (g (f (m x)))
  rw [(reach x).1, D,D,D,hp.1,p.dist_comm y] at c
  rw [e]
  linear_combination 4 * c

variable [FiniteDimensional ℝ E]

lemma Tight.project (hp : p.Tight f) (y : S) :
    ∃ v, ∀ x, p.dist (f x) y ^ 2 = dist x v ^ 2 + p.dist (f v) y ^ 2 := by
  let d (x) := p.dist (f x) y
  have lip : LipschitzWith 1 d := by
    refine LipschitzWith.of_dist_le_mul fun x z => ?_
    simp only [d, NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    constructor
    · rw [← hp.1]; exact sub_le_iff_le_add.mpr (p.dist_triangle ..)
    · rw [dist_comm x, ← hp.1]; exact sub_le_iff_le_add.mpr (p.dist_triangle ..)
  let C := Metric.closedBall (0 : E) (2 * d 0)
  have c0 : 0 ∈ C := Metric.mem_closedBall_self (mul_nonneg zero_le_two (p.dist_nonneg ..))
  obtain ⟨v,-,hv⟩ := (isCompact_closedBall ..).exists_isMinOn ⟨0,c0⟩ lip.continuous.continuousOn
  have low (x) : d v ≤ d x := by
    rcases le_total (d 0) (d x) with a|a
    · exact (hv c0).trans a
    apply hv
    rw [Metric.mem_closedBall, ← hp.1]
    have t := p.dist_triangle (f x) y (f 0)
    rw [p.dist_comm y] at t
    linarith only [a,t]
  have proj (x) : dist x v ^ 2 + d v ^ 2 ≤ d x ^ 2 := by
    suffices d v ^ 2 ≤ d x ^ 2 - dist x v ^ 2 by linarith
    refine bounded_extrapolate (d x ^ 2) fun t ht => ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
    have a := p.cat ht' (p.between_flat hp.1 v x ht') y
    rw [hp.1, dist_comm v] at a
    apply le_of_mul_le_mul_left _ ht.1
    linear_combination a + (pow_le_pow_left₀ (p.dist_nonneg ..) (low (lineMap v x t)) 2)
  refine ⟨v,fun x => le_antisymm ?_ (proj x)⟩
  let z := v+v-x
  have e : lineMap z x (1/2 : ℝ) = v := by rw [lineMap_apply_module]; dsimp [z]; module
  have a := hp.reverse x z y
  rw [e] at a
  have b := proj z
  have xl : dist x v = 1/2 * dist z x := by
    rw [← e, dist_comm x, dist_lineMap_right]; norm_num
  have zl : dist z v = 1/2 * dist z x := by
    rw [← e, dist_comm z, dist_lineMap_left]; norm_num
  rw [xl]
  rw [zl] at b
  linarith only [a,b]

variable [DecidableEq S]

lemma dimin (p : Ice S ℚ) {s t : Finset S} (hs : s.Nonempty) (h : s ⊆ t) (v : S) :
    p.width (insert v t) - p.width t ≤ p.width (insert v s) - p.width s := by
  cases Subsingleton.elim (show DecidableEq S from fun _ _ => Classical.propDecidable _)
    (inferInstance : DecidableEq S)
  simpa only [Finset.union_singleton] using OAI.NumberTheory.EllipticRank.Star.Screen.diminishing p.price hs h {v}

lemma gain (flat : p.Plane f) (y : S) (v : E)
    (proj : ∀ x, p.dist (f x) y ^ 2 = dist x v ^ 2 + p.dist (f v) y ^ 2)
    {s : Finset E} (hs : s.Nonempty) {t : Finset S}
    (h : insert y (s.image f) ⊆ t) :
    2 * (p.width (insert (f v) t) - p.width t) ≤
      p.width (insert (f v) (s.image f)) - p.width (s.image f) := by
  let d := p.dist (f v) y
  by_cases hd : d = 0
  · have g := dimin p (Finset.singleton_nonempty y)
      (Finset.singleton_subset_iff.mpr (h (Finset.mem_insert_self ..))) (f v)
    unfold d at hd
    rw [← QPrice.dist_eq, hd, p.width_singleton_na, sub_zero] at g
    exact (mul_nonpos_of_nonneg_of_nonpos zero_le_two g).trans (sub_nonneg.mpr
      (p.width_mono (Finset.subset_insert ..)))
  let A : Duet E ℝ := .toLp _ (v,d)
  let B : Duet E ℝ := .toLp _ (v,-d)
  have e : low v + low v = A+B := by
    apply WithLp.ofLp_injective
    simp [low,A,B]
  have a (r : Finset E) (hr : r.Nonempty) := prism flat (Y := y) (A := A)
    (fun x => by rw [low_dist_sq,proj]; rfl) hd hr
  have b (r : Finset E) (hr : r.Nonempty) := prism flat (Y := y) (A := B)
    (fun x => by rw [low_dist_sq,proj]; simp [B,d]) (neg_ne_zero.mpr hd) hr
  obtain ⟨w,u⟩ := a _ (Finset.insert_nonempty v s)
  have n := (b _ (Finset.insert_nonempty v s)).2
  rw [Finset.image_insert, Finset.image_insert] at w u n
  have g := width_half (hs.image low) e
  rw [Finset.insert_comm _ A, Finset.insert_comm _ B,
    ← n, ← u, ← w, ← (a _ hs).1, ← (a _ hs).2, ← (b _ hs).2, Finset.insert_comm] at g
  linarith only [g,dimin p (Finset.insert_nonempty ..) h (f v)]

open Tile

/-- Total cost of N shared bits + m-bit wires, in log₂ units. -/
public lemma cube_cost {m : ℕ} (hm : 0 < m) (p : Ice S ℚ) (f : Box m → S)
    (flat : ∀ x y, p.dist (f x) (f y) = dist x y) (y : Sign m → S) :
    (m : ℝ) * Nat.card (Sign m) ≤
      Nat.card (Sign m) * p.width (insert (f 0) (Finset.univ.image y)) +
      m * ∑ i, p.dist (f (dir i)) (y i) := by
  obtain ⟨q,le,hq⟩ := tighten (p := p) (f := f) flat
  choose v hv using fun i => hq.project (y i)
  let t := insert (f 0) (Finset.univ.image y)
  let s (r : Finset (Sign m)) := insert 0 (r.image v)
  have key (r : Finset (Sign m)) :
      2 * q.width (t ∪ (s r).image f) ≤ 2 * q.width t + q.width ((s r).image f) := by
    induction r using Finset.induction_on with
    | empty => simp [s,t, q.width_singleton_na]
    | insert i r _ ih =>
      rw [show s (insert i r) = insert (v i) (s r) by unfold s; rw [Finset.image_insert,Finset.insert_comm],
        Finset.image_insert, Finset.union_insert]
      have sub : insert (y i) ((s r).image f) ⊆ t ∪ (s r).image f :=
        Finset.insert_subset (by simp [t]) Finset.subset_union_right
      linarith only [ih, gain hq.1 _ _ (hv i) (Finset.insert_nonempty ..) sub]
  let a := (s Finset.univ).image f
  have w : q.width a ≤ 2 * p.width t := by
    have w : q.width a ≤ q.width (t ∪ a) := q.width_mono Finset.subset_union_right
    linarith only [w,key Finset.univ, le t]
  have single (i) : 1 - p.dist (f (dir i)) (y i) ≤ ⟪dir i,v i⟫ := by
    rw [sub_le_comm]
    have h := real_inner_le_norm (dir i) (dir i - v i)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_dir hm, ← dist_eq_norm, one_mul, one_pow] at h
    apply h.trans
    apply le_trans (b := q.dist (f (dir i)) (y i))
    · rw [← sq_le_sq₀ dist_nonneg (q.dist_nonneg ..), hv]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [QPrice.dist_eq,QPrice.dist_eq]; exact le _
  have b := cube hm q f hq.1 (s Finset.univ) v (fun i => by simp [s])
  have g := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => single i)
    (show (0:ℝ) ≤ 2*m by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_one,
    ← Nat.card_eq_fintype_card] at g
  linarith only [g.trans (b.trans (mul_le_mul_of_nonneg_left w (by positivity)))]

end OAI.NumberTheory.BSD.RADCOM.TPM.Ice
