module

public import OAI.NumberTheory.BSD.C14.Collision.StackRow
public import OAI.NumberTheory.ShaFiniteness.Edge.Round

/-!
# Sector estimates and transfer to comparison outputs

We turn combinatorial separation into the thermal estimate **inside
each sector**, using the code with few classes to first cover
representatives, then the endpoints in each class. Row independence
plus the squared displacement and uniform cap bounds suffices for the
small-weight moment estimates, without a limit argument.

The estimate is put in a form stable under comparison, convex
interpolation and limits in the flag space. This will be used as one
of our feasibility tests.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C14.Collision

universe v

variable {σ : Type v} {K : Bank σ} {p : Param} {R : Type} [Fintype R] {m : ℕ}
namespace Problem
open Edge Weights

variable (D : Problem K p R m)

variable (p)

lemma log_vertices :
    Real.log (Nat.card (Vertex p)) ∈ Set.Icc (p.P^95) (p.P^105) := by
  simp only [Vertex, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  money

@[money_unfold] def tiny : ℝ := 1 / p.P^10000

lemma tiny_pos : 0 < tiny p := by money

lemma δ_le : δ p ≤ 1 := by money

lemma warm : δ p ≤ 1 - 5*δ p := by money

lemma noise : 1 / p.P^5000 ≤ δ p := by money

lemma overhead :
    (1-5*δ p) * Real.log (Nat.card p.Γ) + δ p * Real.log (Nat.card (Vertex p))
      ≤ p.P := by
  change _ * p.g + _ ≤ _
  money [log_vertices p]

lemma cold_coefficient {e : ℝ} (he : 0 < e) (hs : e ≤ 1) :
    (1+e) * e^2 / (2*e) ≤ e := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg e)]

lemma warm_coefficient {e : ℝ} (he : 0 < e) (hs : e ≤ 1/100) :
    (1+e) * (1+e)^2 / (2*(1-5*e)) ≤ 1/2 + 10*e := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg e)]

variable {p}

lemma single_cost {x y : K.X} {r d t b : ℝ} (ht : t ≤ tiny p)
    (hx : Bound x (2*(t*p.X))) (hy : Bound y (2*(t*p.X))) (hl : len x = len y)
    (hd : dist x y ≤ d*t)
    (hr : δ p ≤ r)
    (hb : (1+δ p) * d^2 / (2*r) ≤ b) :
    Bnd x y r (b*t^2) := by
  have hr' := (δ_pos p).trans_le hr
  have hs : 2*(t*p.X) + 2*(t*p.X) ≤ δ p*r := by money only [ht,hr]
  refine (Bnd.small K.rate_eq hl hr' (δ_pos p).le (δ_le p)
    (hx.le_shift hy hs) (hy.le_shift hx hs)).weaken ?_
  calc
    _ ≤ (1+δ p) * (d*t)^2 / (2*r) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2)
          (add_nonneg zero_le_one (δ_pos p).le))
        (mul_nonneg (by norm_num) hr'.le)
    _ = (1+δ p) * d^2 / (2*r) * t^2 := by ring
    _ ≤ b * t^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)

/-! ## The tests -/

structure Tests (c : Weights) (y : K.X) : Prop where
  stable (i) :
    dist (D.leaf c (D.stem c y) i) (D.stem c y) ^ 2 ≤ δ p^2 * c.budget
  reach : c.Small (tiny p) →
    Bnd (D.stem c y) (peak (D.leaf c y)) (1-4*δ p)
      ((1/2+11*δ p)*c.budget + p.P)

/-- Estimates **before** taking the peak. -/
structure Individual (r : R) (c : Weights) (y : K.X) : Prop where
  stable (i) :
    dist (D.leaf c (D.stem c y) i) (D.stem c y) ^ 2 ≤ δ p^2 * c.budget
  cost : c.Small (tiny p) → ∀ i,
    Bnd (D.stem c y) (D.leaf c y i) (1-5*δ p)
      ((1/2+10*δ p)*c.budget)
  switch : c.Small (tiny p) → ∀ i j, D.code r i = D.code r j →
    Bnd (D.leaf c y i) (D.leaf c y j) (δ p) (δ p*c.budget)

variable {D} {r : R} {c d : Weights} {y y' : K.X}

lemma Individual.tests (h : D.Individual r c y) : D.Tests c y where
  stable := h.stable
  reach hs := by
    rw [show 1-4*δ p = 1-5*δ p + δ p by ring]
    exact (bnd_classes _ (h.cost hs) (h.switch hs)).weaken (by linear_combination overhead p)

lemma Individual.add {I J : Set ℕ} (h : D.Individual r c y) (k : D.Individual r d y')
    (hd : Disjoint I J) (hc : D.Here I c y) (hd' : D.Here J d y') :
    D.Individual r (c+d) (cadd y y') := by
  have e := hc.sep hd' hd
  have ds := D.patch_disj hd hd
  constructor
  · intro i
    rw [D.stem_add hd hc hd', D.leaf_add hd hc.stem hd'.stem, e.budget, mul_add,
      K.dist_sq_add_over ds (hc.stem.leaf i).over (hd'.stem.leaf i).over
        hc.stem.over hd'.stem.over (D.len_leaf ..)]
    exact add_le_add (h.stable i) (k.stable i)
  · intro hs i
    rw [D.stem_add hd hc hd', D.leaf_add hd hc hd', e.budget, mul_add]
    exact bnd_add ds hc.stem.over hd'.stem.over (hc.leaf i).over (hd'.leaf i).over
      (h.cost (hs.part e.left) i) (k.cost (hs.part e.right) i)
  · intro hs i j q
    rw [D.leaf_add hd hc hd', D.leaf_add hd hc hd', e.budget, mul_add]
    exact bnd_add ds (hc.leaf i).over (hd'.leaf i).over (hc.leaf j).over (hd'.leaf j).over
      (h.switch (hs.part e.left) _ _ q) (k.switch (hs.part e.right) _ _ q)

variable (D)

lemma individual_zero (r y) : D.Individual r 0 y where
  stable i := by simp
  cost _ _ := by
    simpa using Bnd.self K.rate_eq ((δ_pos p).trans_le (warm p)) y
  switch _ _ _ _ := by simpa using Bnd.self K.rate_eq (δ_pos p) y

lemma individual_one (a) {t} (ht : 0 < t) (r) :
    D.Individual r (oneRow a t) (D.signal (oneRow a t) r) := by
  let c := oneRow a t
  let y := D.signal c r
  let z := D.stem c y
  have norm {d : ℝ} (hd : d ≤ 1 / p.P^5000) : (t/D.N)*d ≤ δ p*t := by
    rw [mul_comm (δ p)]
    exact (mul_le_mul_of_nonneg_left (hd.trans (noise p)) (D.div_N ht).le).trans
      (mul_le_mul_of_nonneg_right (D.div_N_le ht) (δ_pos p).le)
  have stab (i) : dist (D.leaf c z i) z ≤ δ p*t := by
    unfold leaf z stem y c
    rw [D.signal_one ht, D.bass_one ht, D.spin_one, ← dil_cadd, K.act_dil,
      dist_dil (D.div_N ht).le]
    exact norm (D.root (D.x_z a a) r i)
  have small (hs : c.Small (tiny p)) : t ≤ tiny p :=
    (wt_oneRow (a := a) ht).symm.trans_le (hs a (Finset.mem_singleton_self _))
  have hy : Bound y (t*p.X) := D.signal_bound ht r
  have cap (i) : Bound (D.leaf c y i) (2*(t*p.X)) := by
    rw [two_mul]
    exact (hy.act _).mono (le_add_of_nonneg_right (mul_nonneg ht.le p.X_pos.le))
  constructor
  · intro i
    rw [budget_oneRow ht, ← mul_pow]
    exact pow_le_pow_left₀ dist_nonneg (stab i) 2
  · intro hs i
    have hz : Bound z (2*(t*p.X)) := by
      rw [two_mul]
      exact hy.cadd (D.bass_bound ht)
    rw [budget_oneRow ht]
    refine single_cost (small hs) hz (cap i) (by simp) ?_ (warm p)
      (warm_coefficient (δ_pos p) (by money))
    rw [add_comm, add_mul, one_mul]
    refine (dist_triangle _ (D.leaf c z i) _).trans (add_le_add
      ((dist_comm ..).trans_le (stab i)) (le_of_sq_le_sq ?_ ht.le))
    exact ((D.radius (D.home_of (D.signal_over c r)) c i).trans (budget_oneRow ht)).le
  · intro hs i j q
    rw [budget_oneRow ht]
    refine single_cost (small hs) (cap i) (cap j) (by simp) ?_ le_rfl
      (cold_coefficient (δ_pos p) (δ_le p))
    unfold leaf
    rw [D.signal_one ht, D.spin_one, D.spin_one, K.act_dil, K.act_dil, dist_dil (D.div_N ht).le]
    exact norm (D.diam (D.x_z a a) r i j q)

lemma individual_signal (c r) : D.Individual r c (D.signal c r) := by
  induction c with
  | zero => exact D.individual_zero ..
  | one a t ht => exact D.individual_one _ ht _
  | add c d h ih jh =>
    rw [D.signal_add]
    exact ih.add jh (Finset.disjoint_coe.mpr h) (D.here_signal c r) (D.here_signal d r)

lemma tests_signal (h : d.Part c) (r) : D.Tests d (D.signal c r) := by
  obtain ⟨e,s,rfl⟩ := h.exists_sep_add
  rw [D.signal_add]
  simpa using ((D.individual_signal d r).add (D.individual_zero ..)
    (Finset.disjoint_coe.mpr s) (D.here_signal d r) (D.here_signal e r).clear).tests

lemma tests_comparison [Nonempty R] {n}
    (M : Comparison K D.twins (D.win c.rows c.rows) n) (h : d.Part c) :
    D.Tests d (M.lam (D.signal c)) := by
  have huv := D.win_mono (subset_refl c.rows) (Finset.empty_subset c.rows)
  have vb := D.win_mono (Finset.empty_subset c.rows) h.rows
  have s := (D.signal_inputs c).mono huv
  have st : Inputs K D.twins (D.win c.rows c.rows) (fun r => D.stem d (D.signal c r)) :=
    s.cadd ((Inputs.const (D.bass_step d)).mono vb)
  have st_eq :
      D.stem d (M.lam (D.signal c)) = M.lam (fun r => D.stem d (D.signal c r)) :=
    (D.bass_comparison M huv vb (D.win_disj (by simp) (by simp)) (D.signal_inputs c)).symm
  have g (i) := (D.spin_on d i).mono (D.win_mono h.rows h.rows)
  constructor
  · intro i
    rw [st_eq,leaf,← M.act st (g i)]
    exact M.dist_sq_le (st.act (g i)) st fun r => (D.tests_signal h r).stable i
  · intro hs
    rw [st_eq, show D.leaf d (M.lam (D.signal c)) =
        fun i => M.lam (fun r => D.leaf d (D.signal c r) i)
      from funext fun i => (M.act s (g i)).symm]
    exact M.peak_transfer st (fun i => s.act (g i)) fun r => (D.tests_signal h r).reach hs

lemma tests_comparison_scaled [Nonempty R] {n}
    (M : Comparison K D.twins (D.win c.rows c.rows) n) (h : d.Part c)
    {t} (ht : 0 < t) :
    D.Tests (d.scale t) (dil t (M.lam (D.signal c))) := by
  rw [← M.scale_lam ht, ← D.signal_scale ht]
  exact D.tests_comparison (c := c.scale t) (M.scale ht) (h.scale t)

/-! ## Stability of the tests -/

variable {D}

lemma Tests.move (h : D.Tests c y) (π : Equiv.Perm ℕ) :
    D.Tests (c.move π) (K.move (D.rowPerm π) y) where
  stable i := by
    rw [D.stem_move,D.leaf_move,K.dist_move,budget_move]
    exact h.stable i
  reach hs := by
    have hs' : c.Small (tiny p) := by simpa using hs.move π.symm
    rw [D.stem_move,
      show D.leaf (c.move π) (K.move (D.rowPerm π) y) =
        fun i => K.move (D.rowPerm π) (D.leaf c y i) from funext (D.leaf_move c π y),
      ← peak_map _ (K.move_sup _), budget_move]
    exact bnd_move (h.reach hs') _

private lemma on_chord {a b f g : K.X} {r : ℝ}
    (h : dist a f ^ 2 ≤ r) (k : dist b g ^ 2 ≤ r) (u) :
    dist (chord a b u) (chord f g u) ^ 2 ≤ r := by
  refine (pow_le_pow_left₀ dist_nonneg (dist_chord_le ..) 2).trans ?_
  have l := sub_nonneg.mpr u.prop.2
  have n := u.prop.1
  linear_combination (1-(u : ℝ))*h + (u : ℝ)*k +
    mul_nonneg (mul_nonneg l n) (sq_nonneg (dist a f - dist b g))

lemma Tests.along (h : D.Tests c y) (k : D.Tests c y')
    (hy : D.Home y) (hy' : D.Home y') (u) : D.Tests c (chord y y' u) where
  stable i := by
    rw [D.stem_chord hy hy', D.leaf_chord]
    exact on_chord (h.stable i) (k.stable i) _
  reach hs := by
    rw [D.stem_chord hy hy']
    refine ((h.reach hs).on_chord (k.reach hs) u).mono_right (peak_le fun i => ?_)
    rw [D.leaf_chord]
    exact chord_mono (le_peak _ i) (le_peak _ i) u

open Filter Topology

lemma Tests.limit {z : ℕ → K.X} (h : ∀ n, D.Tests c (z n))
    (lim : Tendsto z atTop (𝓝 y)) : D.Tests c y := by
  have a := ((D.cont_stem c).tendsto y).comp lim
  constructor
  · intro i
    exact le_of_tendsto' (((((D.cont_leaf c i).tendsto _).comp a).dist a).pow 2)
      (fun n => (h n).stable i)
  · intro hs
    exact Bnd.limit (fun n => (h n).reach hs) a
      (tendsto_peak fun i => ((D.cont_leaf c i).tendsto y).comp lim)

end Problem
end OAI.NumberTheory.BSD.C14.Collision
