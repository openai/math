module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfCaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import Mathlib.Data.Set.Card

/-!
# Admissible histories and clustering

SB Rf5.4 group cover for open propagation. This file works with ordinary estimates.

* `Admissible`: a real H^.505-bounded history, Lipschitz one order lower.
  It can be stopped at any time T.
* `Cluster`: histories close at scale 1/d in H^.5025. This gives a convenient
  unified inequality realizing both the low-net gain and the high tail gain.
* `clusters`: a finite cover, log-cardinality ≤ C R d^2802. Direct proof
  by discretizing coefficients at a time grid; no time-compactness argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

noncomputable section

open Micro Set

variable {I : Type} {N R T d : ℝ}

@[expose] public section

/-! ## Frequency sets (also used beyond the clustering argument) -/

section
variable [Fintype I]

theorem fball_subset (r : ℝ) :
    fball (I := I) r ⊆ ↑(freqBall 3 r ×ˢ Finset.univ : Finset (Λ 3 × I)) :=
  fun _ hk => Finset.mem_product.mpr
    ⟨mem_freqBall.mpr ((norm_le_brk _).trans hk), Finset.mem_univ _⟩

theorem finite_fball (r : ℝ) : (fball (I := I) r).Finite :=
  (Finset.finite_toSet _).subset (fball_subset r)

theorem finite_ann (M p : ℝ) : (ann (I := I) M p).Finite :=
  (finite_fball _).subset (ann_subset_fball ..)

theorem finite_cap (N : ℝ) : (cap (I := I) N).Finite := finite_fball _

theorem card_fball_le {r : ℝ} (hr : 1 ≤ r) :
    ((fball (I := I) r).ncard : ℝ) ≤ (Fintype.card I : ℝ) * (2*r)^3 := by
  have h := Set.ncard_le_ncard (fball_subset (I := I) r) (Finset.finite_toSet _)
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Nat.cast_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (card_freqBall_le' hr) (Nat.cast_nonneg _)

end

/-! ## Histories -/

structure Admissible (N R T : ℝ) (r : ℝ → FSeq 3 I) : Prop where
  time : T ∈ Icc 0 1
  real : ∀ t ∈ Icc 0 T, vflipConj (r t) = r t
  ball : ∀ t ∈ Icc 0 T, Ball (vsob 0.505) (r t) (R / N)
  lip : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
    Ball (vsob (-0.495)) (r t - r s) ((R^2 / N) * |t - s|)

structure Cluster (N R T d : ℝ) (S : Set (ℝ → FSeq 3 I)) : Prop where
  admissible : ∀ r ∈ S, Admissible N R T r
  near : ∀ r ∈ S, ∀ s ∈ S, ∀ t ∈ Icc 0 T,
    Ball (vsob 0.5025) (r t - s t) ((R / N) / d)

namespace Admissible

variable {r r' : ℝ → FSeq 3 I}

theorem restrict (hr : Admissible N R T r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Admissible N R t r :=
  let h : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  ⟨⟨ht.1, ht.2.trans hr.time.2⟩, fun _ g => hr.real _ (h g), fun _ g => hr.ball _ (h g),
    fun _ g _ g' => hr.lip _ (h g) _ (h g')⟩

theorem congr (hr : Admissible N R T r) (h : EqOn r r' (Icc 0 T)) : Admissible N R T r' where
  time := hr.time
  real t g := h g ▸ hr.real t g
  ball t g := h g ▸ hr.ball t g
  lip t g s g' := by rw [← h g, ← h g']; exact hr.lip t g s g'

theorem zero (hN : 0 ≤ N) (hR : 0 ≤ R) (hT : T ∈ Icc 0 1) :
    Admissible N R T (0 : ℝ → FSeq 3 I) where
  time := hT
  real _ _ := map_zero _
  ball _ _ := Ball.zero_of_nonneg (div_nonneg hR hN)
  lip _ _ _ _ := by
    rw [Pi.zero_apply, Pi.zero_apply, sub_self]
    exact Ball.zero_of_nonneg (by positivity)

theorem continuousOn (hr : Admissible N R T r) : ContinuousOn r (Icc 0 T) := by
  rw [continuousOn_pi]
  intro i
  let w : Wt (Λ 3 × I) := vsob (-0.495)
  suffices LipschitzOnWith ⟨|R^2 / N / w i|, abs_nonneg _⟩ (fun t => r t i) (Icc 0 T) from
    this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  rw [dist_eq_norm, Real.dist_eq]
  refine (Ball.coord_le (hr.lip t ht s hs) i).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)

end Admissible

theorem Cluster.subset {S S' : Set (ℝ → FSeq 3 I)} (h : Cluster N R T d S) (g : S' ⊆ S) :
    Cluster N R T d S' :=
  ⟨fun _ m => h.admissible _ (g m), fun _ m _ n => h.near _ (g m) _ (g n)⟩

end

/-! ## Elementary grid -/

namespace ClusterGrid

/-- One integer grid serves both the time discretization and value discretization.
Accuracy 1/X on [0, 1]. -/
def bucket (X t : ℝ) : Fin (⌈X⌉₊ + 1) :=
  ⟨min ⌈X⌉₊ ⌊X * t⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

def sample (X : ℝ) (i : Fin (⌈X⌉₊ + 1)) : ℝ := i.val / X

theorem sample_nonneg {X : ℝ} (hX : 0 ≤ X) (i) : 0 ≤ sample X i :=
  div_nonneg (Nat.cast_nonneg _) hX

theorem sample_error {X t : ℝ} (hX : 0 < X) (ht : t ∈ Icc 0 1) :
    t - sample X (bucket X t) ∈ Icc 0 (1 / X) := by
  have l := Nat.floor_le (mul_nonneg hX.le ht.1)
  have : ⌊X*t⌋₊ ≤ ⌈X⌉₊ := Nat.cast_le (α := ℝ) |>.mp
    (l.trans ((mul_le_of_le_one_right hX.le ht.2).trans (Nat.le_ceil X)))
  change t - ((min _ _ : ℕ) : ℝ) / X ∈ _
  rw [min_eq_right this, sub_div' hX.ne']
  constructor
  · exact div_nonneg (sub_nonneg.mpr <| by rwa [mul_comm t]) hX.le
  · apply div_le_div_of_nonneg_right _ hX.le
    rw [mul_comm t, sub_le_iff_le_add']
    exact (Nat.lt_floor_add_one _).le

def bin (X : ℝ) (z : ℂ) :=
  (bucket X ((z.re+1)/2), bucket X ((z.im+1)/2))

theorem bin_error {X : ℝ} {z w : ℂ} (hX : 0 < X) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (eq : bin X z = bin X w) : ‖z - w‖ ≤ 4 / X := by
  have inc {a : ℝ} (ha : |a| ≤ 1) : (a+1)/2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith only [(abs_le.mp ha).1], by linarith only [(abs_le.mp ha).2]⟩
  have proj {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
      (e : bucket X ((a+1)/2) = bucket X ((b+1)/2)) : |a-b| ≤ 2 / X := by
    obtain ⟨l, u⟩ := sample_error hX (inc ha)
    obtain ⟨l', u'⟩ := sample_error hX (inc hb)
    rw [e] at l u
    rw [show (2:ℝ)/X = 2 * (1/X) by ring]
    exact abs_le.mpr ⟨by linarith only [l, u'], by linarith only [u, l']⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, show (4:ℝ)=2+2 by norm_num, add_div]
  exact add_le_add
    (proj ((Complex.abs_re_le_norm z).trans hz) ((Complex.abs_re_le_norm w).trans hw)
      (congrArg Prod.fst eq))
    (proj ((Complex.abs_im_le_norm z).trans hz) ((Complex.abs_im_le_norm w).trans hw)
      (congrArg Prod.snd eq))

/-! ## Coding a finite-dimensional projection at one time -/

theorem project {v w : Wt I} (A : Set I) {x : Arr I} {S q : ℝ}
    (h : Ball v x S) (hq : 0 ≤ q) (hw : ∀ i ∈ A, w i ≤ q * v i) :
    Ball w (projOp A x) (q * S) := by
  classical
  apply h.dom_mul hq
  intro i
  rw [projOp_apply]
  split
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw i ‹_›) (norm_nonneg _)
  · rw [norm_zero, mul_zero]
    exact mul_nonneg hq (mul_nonneg (v.nonneg i) (norm_nonneg _))

def spot (w : Wt I) (S : ℝ) (x : Arr I) (i : I) : ℂ := (w i / S) • x i

variable {w : Wt I} {x y : Arr I} {S X : ℝ}

theorem spot_norm (hS : 0 < S) (x : Arr I) (i) :
    ‖spot w S x i‖ = w i * ‖x i‖ / S := by
  rw [spot, norm_smul, Real.norm_of_nonneg (div_nonneg (w.nonneg _) hS.le),
    div_mul_eq_mul_div]

theorem spot_le (hS : 0 < S) (hx : Ball w x S) (i) : ‖spot w S x i‖ ≤ 1 :=
  (spot_norm hS x i).le.trans ((div_le_one hS).mpr (hx.coord i))

theorem spot_error (hX : 0 < X) (hS : 0 < S) (A : Finset I) (hx : Ball w x S) (hy : Ball w y S)
    (he : ∀ i ∈ A, bin X (spot w S x i) = bin X (spot w S y i)) :
    Ball w (projOp A (x-y)) (A.card * ((4/X) * S)) := by
  rw [← sum_unit]
  have one (i : I) (hi : i ∈ A) :
      Ball w ((x-y) i • unit i) ((4/X) * S) := by
    apply ((ball_unit w i).smul _).mono
    rw [mul_comm _ (w i), ← div_le_iff₀ hS, ← spot_norm hS, spot, Pi.sub_apply, smul_sub]
    exact bin_error hX (spot_le hS hx _) (spot_le hS hy _) (he i hi)
  simpa only [Finset.sum_const, nsmul_eq_mul] using Ball.sum one

/-! ## Coding paths

A projection A such that the target weight

* on A costs K times the weak weight;
* off A costs 1/D times the strong weight,

will work with time accuracy `1/(DRK)` and cost proportional to D on value grid resolution.
-/

def clock (D R K : ℝ) := D * R * K
def resolution (D : ℝ) (A : Finset I) := D * (A.card + 1)

abbrev Code (D R K : ℝ) (A : Finset I) :=
  Fin (⌈clock D R K⌉₊ + 1) → A →
    Fin (⌈resolution D A⌉₊ + 1) × Fin (⌈resolution D A⌉₊ + 1)

def encode (w : Wt I) (S D R K : ℝ) (A : Finset I) (r : ℝ → Arr I) :
    Code D R K A :=
  fun j i => bin _ (spot w S (r (sample _ j)) i)

structure Window (strong weak w : Wt I) (D K : ℝ) (A : Finset I) : Prop where
  dom : w ≤ strong
  lo : ∀ i ∈ A, w i ≤ K * weak i
  hi : ∀ i ∉ A, w i ≤ D⁻¹ * strong i

variable {strong weak : Wt I} {D K : ℝ} {A : Finset I}

theorem encode_error
    (hS : 0 < S) (hD : 0 < D) (hR : 0 < R) (hK : 0 < K)
    (h : Window strong weak w D K A) {r s : ℝ → Arr I}
    {t : ℝ} (ht : t ∈ Icc 0 1)
    (br : ∀ u ∈ Icc 0 t, Ball strong (r u) S)
    (bs : ∀ u ∈ Icc 0 t, Ball strong (s u) S)
    (lr : ∀ u ∈ Icc 0 t, Ball weak (r t - r u) (R * S * |t - u|))
    (ls : ∀ u ∈ Icc 0 t, Ball weak (s t - s u) (R * S * |t - u|))
    (he : encode w S D R K A r = encode w S D R K A s) :
    Ball w (r t - s t) (8 * (S / D)) := by
  let j := bucket (clock D R K) t
  let u := sample (clock D R K) j
  have hc : 0 < clock D R K := by unfold clock; positivity
  have hu : t - u ∈ Icc 0 (1 / clock D R K) := sample_error hc ht
  have hu' : u ∈ Icc 0 t := ⟨sample_nonneg hc.le _, sub_nonneg.mp hu.1⟩
  have hi := project (A : Set I)ᶜ ((br _ (right_mem_Icc.mpr ht.1)).sub
    (bs _ (right_mem_Icc.mpr ht.1))) (inv_nonneg.mpr hD.le) h.hi
  have rate : K * (R*S*|t-u|) ≤ S / D := by
    rw [abs_of_nonneg hu.1]
    calc
      _ ≤ K * (R*S*(1 / clock D R K)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hu.2 (by positivity)) hK.le
      _ = _ := by unfold clock; field_simp
  have dr := (project A (lr u hu') hK.le h.lo).mono rate
  have ds := (project A (ls u hu') hK.le h.lo).mono rate
  have mid : Ball w (projOp A (r u - s u)) (4 * (S / D)) := by
    have hp : 0 < resolution D A := by unfold resolution; positivity
    refine (spot_error hp hS A ((br u hu').wmono h.dom) ((bs u hu').wmono h.dom)
      (fun i hi => congrFun (congrFun he j) ⟨i, hi⟩)).mono ?_
    calc
      _ ≤ (A.card + 1) * ((4 / resolution D A) * S) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = _ := by unfold resolution; field_simp
  have lo := (dr.sub ds).add mid
  rw [← map_sub, ← map_add, show r t - r u - (s t - s u) + (r u - s u) = r t - s t by abel] at lo
  rw [← projOp_add_compl A (r t - s t)]
  exact (lo.add hi).mono (le_of_eq <| by ring)

/-! ## Counting -/

theorem ceil_le {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) + 1 ≤ 3 * x := by
  linarith only [hx, Nat.ceil_lt_add_one (zero_le_one.trans hx)]

open scoped Classical

theorem entropy [DecidableEq I] (A : Finset I) (hD : 1 ≤ D) (hR : 1 ≤ R) (hK : 1 ≤ K) :
    (Fintype.card (Code D R K A) : ℝ) ≤
      Real.exp (18 * R * K * D^2 * (A.card + 1)^2) := by
  let C := clock D R K
  let X := resolution D A
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hD hR) hK
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hD
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  simp only [Code, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_coe, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [← pow_two, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow]
  push_cast
  calc
    _ ≤ (⌈C⌉₊ + 1) * (A.card * (2 * (3 * X))) := by
      have := (Real.log_le_self (by positivity : (0:ℝ) ≤ ⌈X⌉₊ + 1)).trans (ceil_le hX)
      gcongr
    _ ≤ (3 * C) * ((A.card + 1) * (2 * (3 * X))) := by
      have := ceil_le hC
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = _ := by dsimp only [C, X, clock, resolution]; ring

/-! ## Window selection

Take D = 8d, K = D^400. Then K dominates the low-to-mid loss and
above K we gain at least 1/D.
-/

def amp (d : ℝ) : ℝ := 8*d

def cutoff (d : ℝ) : ℝ := amp d ^ (400 : ℕ)

theorem amp_ge_one (hd : 1 ≤ d) : 1 ≤ amp d :=
  one_le_mul_of_one_le_of_one_le (by norm_num) hd

theorem cutoff_ge_one (hd : 1 ≤ d) : 1 ≤ cutoff d :=
  one_le_pow₀ (amp_ge_one hd)

variable [Fintype I]

def region (K : ℝ) : Finset (Λ 3 × I) := (finite_fball K).toFinset

theorem region_mem (i : Λ 3 × I) :
    i ∈ region K ↔ brk (freq i.1) ≤ K :=
  (finite_fball K).mem_toFinset.trans mem_fball

theorem region_card (hK : 1 ≤ K) :
    ((region (I := I) K).card : ℝ) + 1 ≤ (8 * Fintype.card I + 1) * K^3 := by
  rw [region, ← Set.ncard_eq_toFinset_card _ (finite_fball K)]
  exact (add_le_add (card_fball_le hK) (one_le_pow₀ (n := 3) hK)).trans (le_of_eq <| by ring)

theorem window (hd : 1 ≤ d) :
    Window (vsob 0.505) (vsob (-0.495)) (vsob 0.5025)
      (amp d) (cutoff d) (region (I := I) (cutoff d)) where
  dom i := Real.rpow_le_rpow_of_exponent_le (one_le_brk (freq i.1)) (by norm_num)
  lo i hi := by
    let w := brk (freq i.1)
    have hw : 1 ≤ w := one_le_brk _
    change w ^ (0.5025 : ℝ) ≤ cutoff d * w ^ (-0.495 : ℝ)
    rw [← div_le_iff₀ (by positivity), ← Real.rpow_sub (by positivity)]
    exact (Real.rpow_le_self_of_one_le hw (by norm_num)).trans ((region_mem i).mp hi)
  hi i hi := by
    let w := brk (freq i.1)
    have hw : 1 ≤ w := one_le_brk _
    have hd' := amp_ge_one hd
    change w ^ (0.5025 : ℝ) ≤ (amp d)⁻¹ * w ^ (0.505 : ℝ)
    rw [le_inv_mul_iff₀ (by positivity), ← le_div_iff₀ (by positivity),
      ← Real.rpow_sub (by positivity)]
    have h : cutoff d ≤ w := le_of_not_ge (mt (region_mem i).mpr hi)
    refine le_trans ?_ (Real.rpow_le_rpow (zero_le_one.trans (cutoff_ge_one hd))
      h (by norm_num))
    rw [cutoff, ← Real.rpow_natCast_mul (by positivity)]
    norm_num

abbrev Record (I : Type) [Fintype I] (R d : ℝ) :=
  Code (amp d) R (cutoff d) (region (I := I) (cutoff d))

def record (N R d : ℝ) : (ℝ → FSeq 3 I) → Record I R d :=
  encode (vsob 0.5025) (R/N) (amp d) R (cutoff d) (region (cutoff d))

def cell (N R T d : ℝ) (c : Record I R d) : Set (ℝ → FSeq 3 I) :=
  {r | Admissible N R T r ∧ record N R d r = c}

theorem cell_cluster (hN : 0 < N) (hR : 1 ≤ R) (hd : 1 ≤ d)
    (c : Record I R d) : Cluster N R T d (cell N R T d c) where
  admissible _ h := h.1
  near := by
    rintro r ⟨hr, er⟩ s ⟨hs, es⟩ t ht
    rw [show R / N / d = 8 * ((R/N) / amp d) by rw [amp]; ring]
    have ht' := (hr.restrict ht).time
    apply encode_error (R := R) (by positivity) (by have := amp_ge_one hd; positivity)
      (by positivity) (show 0 < cutoff d by have := cutoff_ge_one hd; positivity)
      (window hd) ht' (hr.restrict ht).ball (hs.restrict ht).ball ?_ ?_ (er.trans es.symm)
    · rw [← mul_div_assoc, ← pow_two]
      exact (hr.restrict ht).lip t (right_mem_Icc.mpr ht.1)
    · rw [← mul_div_assoc, ← pow_two]
      exact (hs.restrict ht).lip t (right_mem_Icc.mpr ht.1)

end ClusterGrid

/-! ## The cluster cover -/

variable [Fintype I]

open ClusterGrid
open scoped Classical

public section

def clusters (N R T d : ℝ) : Finset (Set (ℝ → FSeq 3 I)) :=
  Finset.univ.image (cell N R T d)

theorem cluster_of_mem (hN : 0 < N) (hR : 1 ≤ R) (hd : 1 ≤ d)
    {S : Set (ℝ → FSeq 3 I)} (h : S ∈ clusters N R T d) : Cluster N R T d S := by
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
  exact cell_cluster hN hR hd c

theorem Admissible.cover {r : ℝ → FSeq 3 I} (hr : Admissible N R T r) (d : ℝ) :
    ∃ S ∈ clusters N R T d, r ∈ S :=
  ⟨cell N R T d (record N R d r), Finset.mem_image_of_mem _ (Finset.mem_univ _), hr, rfl⟩

theorem clusters_card (N R T d : ℝ) (hR : 1 ≤ R) (hd : 1 ≤ d) :
    ((clusters (I := I) N R T d).card : ℝ) ≤ Real.exp
      ((18 * (8 * Fintype.card I + 1)^2) * R * (8*d)^(2802:ℕ)) := by
  have le : (clusters (I := I) N R T d).card ≤ Fintype.card (Record I R d) :=
    Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  have hD := amp_ge_one hd
  have hK := cutoff_ge_one hd
  refine (Nat.cast_le.mpr le).trans ((entropy _ hD hR hK).trans (Real.exp_le_exp.mpr ?_))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (region_card hK) 2)
    (by positivity)).trans ?_
  rw [cutoff, ← show amp d = 8 * d from rfl]
  exact le_of_eq (by ring)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
