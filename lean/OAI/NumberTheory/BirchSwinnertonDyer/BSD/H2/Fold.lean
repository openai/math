module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Midpoint

/-!
## Folding construction for nonpositive curvature

This avoids simultaneous splitting/apartments. Evolve pairs by sorting
and shifting in opposite directions. Such operations

* are nonexpansive on the product;
* allow reaching arbitrarily short distances from any near pair;
* decrease the centered energy at any third point (in Euclidean geometry,
  twice squared distance to midpoint).

Thus such short pairs converge to a common CAT midpoint. In particular
every complete tight loose lattice is CAT(0).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology CAT

variable {X : Type*} [Lattice X] [Shifted X]
variable {x y z w : X} {r s t : ℝ}


/-- Pairs reachable by folding operations. -/
inductive Fold (x y : X) : X → X → Prop
  | start : Fold x y x y
  | sort {a b} : Fold x y a b → Fold x y (a ⊓ b) (a ⊔ b)
  | move {a b} : Fold x y a b → ∀ t, Fold x y (shift t a) (shift (-t) b)

variable [MetricSpace X] [Loose X]
variable {a b c d : X}

namespace Fold

lemma near (h : Fold x y a b) (hn : Near x y) : Near a b := by
  induction h with
  | start => exact hn
  | @sort a b _ ih =>
    exact ((Near.refl a).inf ih).symm.trans ((Near.refl a).sup ih)
  | move _ t ih => exact (ih.symm.shift_right t).symm.shift_right _

lemma transfer (h : Fold x y a b) (z w : X) :
    ∃ c d, Fold z w c d ∧
      dist a c ^ 2 + dist b d ^ 2 ≤ dist x z ^ 2 + dist y w ^ 2 := by
  induction h with
  | start => exact ⟨_,_,.start,le_rfl⟩
  | sort _ ih =>
    obtain ⟨_,_,k,v⟩ := ih
    exact ⟨_,_,k.sort,(dist_sq_sort ..).trans v⟩
  | move _ t ih =>
    obtain ⟨_,_,k,v⟩ := ih
    exact ⟨_,_,k.move t,by simpa⟩

/-- Midpoint energy relative to z. -/
def energy (z x y : X) := dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2 / 2

omit [Loose X] [Shifted X] [Lattice X] in
lemma energy_nonneg (z x y : X) : 0 ≤ energy z x y := by
  have h := dist_triangle x z y
  rw [dist_comm x z] at h
  unfold energy
  linarith only [pow_le_pow_left₀ dist_nonneg h 2, sq_nonneg (dist z x - dist z y)]

lemma energy_le (h : Fold x y a b) (hn : Near x y) (z : X) :
    energy z a b ≤ energy z x y := by
  induction h with
  | start => exact le_rfl
  | @sort a b h ih =>
    refine le_trans ?_ ih
    rw [energy, energy, dist_comm (a ⊓ b), (h.near hn).dist_sup_inf]
    exact sub_le_sub_right (by simpa using dist_sq_sort z z a b) _
  | move _ t ih =>
    refine le_trans (le_of_eq ?_) ih
    rw [energy, energy, dist_sq_shift, vol_shift]
    simp only [dist_sq_shift_right]
    ring

lemma energy_self (h : Fold x y a b) (hn : Near x y) :
    energy a x y ≤ dist a b ^ 2 := by
  have hx := h.energy_le hn x
  have hy := h.energy_le hn y
  have hb := energy_nonneg b x y
  simp only [energy,dist_self] at hx hy hb ⊢
  rw [dist_comm y x] at hy
  rw [dist_comm b x, dist_comm b y] at hb
  rw [dist_comm a x, dist_comm a y]
  linarith only [hx,hy,hb]

lemma dist_le (h : Fold x y a b) (k : Fold x y c d) (hn : Near x y) :
    dist a c ≤ dist a b + dist c d := by
  have he := (k.energy_le hn a).trans (h.energy_self hn)
  unfold energy at he
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [he,sq_nonneg (dist a d),sq_nonneg (dist c d),
    show 0 ≤ dist a b * dist c d by positivity]

omit [Loose X] [MetricSpace X] in
private lemma pinched (ht : 0 ≤ t) (h : Fold x y a b)
    (ha : a ≤ shift t b) (hb : b ≤ shift t a) :
    ∃ c d, Fold x y c d ∧ c ≤ d ∧ d ≤ shift t c := by
  refine ⟨_,_,h.sort,inf_le_left.trans le_sup_left,?_⟩
  rw [shift_inf]
  exact sup_le (le_inf (le_shift_self ht _) ha) (le_inf hb (le_shift_self ht _))

omit [Loose X] [MetricSpace X] in
private lemma halve (ht : 0 ≤ t) (h : Fold x y a b)
    (ha : a ≤ b) (hb : b ≤ shift t a) :
    ∃ c d, Fold x y c d ∧ c ≤ d ∧ d ≤ shift (t/2) c := by
  apply pinched (by positivity) (h.move (t/4))
  · rw [shift_shift, show t/2 + -(t/4) = t/4 by ring]
    exact monotone_shift _ ha
  · rwa [shift_le_iff, shift_shift, shift_shift,
      show - -(t/4) + t/2 + t/4 = t by ring]

lemma short_of_bound (h : Bound x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b, Fold x y a b ∧ dist a b < ε := by
  obtain ⟨R,hR,h₁,h₂⟩ := h
  have aux (n : ℕ) : ∃ a b, Fold x y a b ∧ a ≤ b ∧ b ≤ shift (R/2^n) a := by
    induction n with
    | zero => simpa using pinched hR .start (le_shift_iff.mpr h₁) h₂
    | succ n ih =>
      obtain ⟨_,_,k,l,r⟩ := ih
      rw [pow_succ, show R/(2^n*2)=R/2^n/2 by ring]
      exact halve (by positivity) k l r
  have hl : Tendsto (fun n : ℕ => (R/2^n)*√(mass X)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := R)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).mul_const (√(mass X))
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  obtain ⟨_,_,k,l,r⟩ := aux n
  exact ⟨_,_,k,(dist_le_shift (by positivity) l r).trans_lt hn⟩

lemma short (h : Near x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b, Fold x y a b ∧ dist a b < ε := by
  have ht : 0 < ε/3 := by positivity
  obtain ⟨z,hb,hz⟩ := h.approx ht
  obtain ⟨a,b,k,v⟩ := short_of_bound hb ht
  obtain ⟨c,d,r,u⟩ := k.transfer x y
  rw [dist_self, dist_comm z y] at u
  have hc : dist a c ≤ dist y z := le_of_sq_le_sq (by
    linarith only [u,sq_nonneg (dist b d)]) dist_nonneg
  have hd : dist b d ≤ dist y z := le_of_sq_le_sq (by
    linarith only [u,sq_nonneg (dist a c)]) dist_nonneg
  refine ⟨_,_,r,?_⟩
  linarith only [dist_triangle c a d, dist_triangle a b d, dist_comm c a, hz,hc,hd,v]

lemma short_seq (h : Near x y) :
    ∃ a b : ℕ → X, (∀ n, Fold x y (a n) (b n)) ∧
      Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) := by
  obtain ⟨r,-,hr,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a b k v using fun n => short h (hr n)
  exact ⟨a,b,k,squeeze_zero (fun _ => dist_nonneg) (fun n => (v n).le) hlim⟩

end Fold

open Fold

theorem Near.exists_mid [CompleteSpace X] (h : Near x y) :
    ∃ m, ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2)/2 - dist x y ^ 2 / 4 := by
  obtain ⟨a,b,k,v⟩ := short_seq h
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.mp (v.eventually (gt_mem_nhds (half_pos he)))
    exact ⟨n,fun i hi j hj => ((k i).dist_le (k j) h).trans_lt
      ((add_lt_add (hn i hi) (hn j hj)).trans_eq (add_halves ε))⟩
  obtain ⟨m,ha⟩ := cauchySeq_tendsto_of_complete hc
  have hb := ha.congr_dist v
  refine ⟨m,fun z => ?_⟩
  have hl : Tendsto (fun n => energy z (a n) (b n)) atTop (𝓝 (energy z m m)) :=
    (((tendsto_const_nhds.dist ha).pow 2).add ((tendsto_const_nhds.dist hb).pow 2)).sub
      (((ha.dist hb).pow 2).div_const 2)
  have u := le_of_tendsto' hl (fun n => (k n).energy_le h z)
  unfold energy at u
  rw [dist_self] at u
  linarith only [u]

/-- Curvature criterion via foldings. -/
theorem cat0 [CompleteSpace X] [Tight X] : CAT0 X :=
  CAT0.of_exists_mid fun x y => (near x y).exists_mid

theorem Near.fold_mid (h : Near x y) (hm : IsMix (1/2) x y z) :
    ∃ a b : ℕ → X, (∀ n, Fold x y (a n) (b n)) ∧
      Tendsto a atTop (𝓝 z) ∧ Tendsto b atTop (𝓝 z) := by
  obtain ⟨a,b,k,v⟩ := short_seq h
  have ha : Tendsto a atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) v
    have u := (k n).energy_le h z
    unfold energy at u
    rw [dist_comm z x, hm.left, hm.right, dist_comm z (a n)] at u
    apply le_of_sq_le_sq _ dist_nonneg
    linarith only [u,sq_nonneg (dist z (b n)),sq_nonneg (dist (a n) (b n))]
  exact ⟨a,b,k,ha,ha.congr_dist v⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
