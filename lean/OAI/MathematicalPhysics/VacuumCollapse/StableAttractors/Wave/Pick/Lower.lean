module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick.Contraction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick.Nemy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice

/-!
# Boxes and lower-order term in the quasilinear iteration

At target level `m+1`, constants must be uniform over a class of
problems. We set this up here. The nonlinear estimates need to apply
on a tube in **level m**, to allow for loss in the contraction argument.

Here and in the remaining iteration files:

* `Regime` gives assumptions on basic numerical parameters `m, M, r`.
* `Box` adds particular coefficients (of `Q`), center path `c` (of level
  `m`), and time slab. We have coefficient bounds on a vertical tube
  of radius `r` around the jets of `c`.
* Estimates are typically for `Admissible` paths in a box (bounded,
  remain in the tube, kinematically compatible or constant). They have
  the form `∃ C > 0, ∀ {B : Box ι m M r}, ...`, given `Regime m M r`.
* `k` will be a level, `m ≤ k ≤ m+1`.

Here we estimate the semilinear term `N` at level `k`, and cut it off so
it will be globally Lipschitz at level `m`. See `Principal` for the
principal coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick

set_option autoImplicit false

open Filter Set Torus
open scoped Topology
open scoped Accelerate FastAdditive

variable {ι : Type} [Fintype ι]

/-- A level-k path with uniform bound. -/
structure YBound (k : ℕ) (I : Set ℝ) (y : ℝ → Y ι) (H : ℝ) : Prop where
  path : YPath k I y
  le : ∀ t ∈ I, ynorm k (y t) ≤ H

namespace YBound

variable {k : ℕ} {I : Set ℝ} {y z : ℝ → Y ι} {H G : ℝ}

lemma diff_self : YBound k I (y-y) 0 := by
  rw [sub_self]
  exact ⟨.zero, fun _ _ => by simp⟩

lemma congr (h : YBound k I y H) (eq : EqOn z y I) : YBound k I z H :=
  ⟨h.path.congr eq, fun t ht => eq ht ▸ h.le t ht⟩

lemma lower (h : YBound k I y H) {j} (le : j ≤ k) : YBound j I y H :=
  ⟨h.path.lower le, fun t ht => ((h.path.has t ht).ynorm_lower le).trans (h.le t ht)⟩

lemma mono (h : YBound k I y H) (le : H ≤ G) : YBound k I y G :=
  ⟨h.path, fun t ht => (h.le t ht).trans le⟩

lemma sub (h : YBound k I y H) (g : YBound k I z G) : YBound k I (y-z) (H+G) :=
  ⟨h.path.sub g.path, fun t ht => ((h.path.has t ht).ynorm_sub_le (g.path.has t ht)).trans
    (add_le_add (h.le t ht) (g.le t ht))⟩

end YBound

def lift (v : X 3 → ι → ℝ) : Y ι := (0, v)

lemma ynorm_lift {k} {v : X 3 → ι → ℝ} :
    ynorm k (lift v) = hnorm ↑(k-1 : ℕ) v := by
  simp [ynorm, lift, hnorm_nonneg]

omit [Fintype ι] in
lemma lift_sub {u v : X 3 → ι → ℝ} : lift (u-v) = lift u - lift v :=
  Prod.ext (sub_self _).symm rfl

lemma lift_path {k I} {u : ℝ → X 3 → ι → ℝ} (h : HPath (k-1) I u) :
    YPath k I (fun t => lift (u t)) := .mk' .zero h

lemma triangle {k} {y z : Y ι} (hy : YHas k y) (hz : YHas k z) :
    ynorm k y ≤ ynorm k (y-z) + ynorm k z := by
  simpa using (hy.sub hz).ynorm_add_le hz

/-! ## Boxes -/

def Moves (I : Win) (y : ℝ → Y ι) : Prop :=
  Kin I y ∨ ∃ d, y = fun _ => d

structure Regime (m : ℕ) (M r : ℝ) : Prop where
  level : 9 ≤ m
  pos : 0 < M
  width : 0 < r

/-- Problem setting. Target level m+1; center c measured at m. -/
structure Box (ι : Type) [Fintype ι] (m : ℕ) (M r : ℝ) where
  I : Win
  len : I.len ≤ M
  Q : QEq ι
  c : ℝ → Y ι
  center : YBound m I.set c M
  moves : Moves I c
  per : QPer I.set Q
  tube : QTube (m+1) I.set Q c r M

variable {m k : ℕ} {M r : ℝ} (B : Box ι m M r)

structure Box.Inside (t : ℝ) (y : Y ι) : Prop where
  time : t ∈ B.I.set
  has : YHas m y
  bound : ynorm m y ≤ M + 1
  near : ∀ x, ‖y.jet x - (B.c t).jet x‖ ≤ r

structure Box.Admissible (y : ℝ → Y ι) : Prop where
  path : YPath m B.I.set y
  inside : ∀ t ∈ B.I.set, B.Inside t (y t)
  moves : Moves B.I y

lemma center_ok (h : Regime m M r) : B.Admissible B.c :=
  ⟨B.center.path, fun t ht => ⟨ht, B.center.path.has t ht,
    (B.center.le t ht).trans (le_add_of_nonneg_right zero_le_one),
    fun _ => by simpa using h.width.le⟩, B.moves⟩

variable (ι) in
private lemma jet_bound (hk : 3 ≤ k) :
    ∃ J > 0, ∀ {y : Y ι} {H}, YHas k y → ynorm k y ≤ H →
      Bd ↑(k-1 : ℕ) y.jet (J * H) := by
  let J := ‖YFld.jet (E := ι → ℝ) hk‖
  refine ⟨max J 1, by positivity, fun hy h => (hy.jet_bd hk).mono ?_⟩
  exact mul_le_mul (le_max_left ..) h (ynorm_nonneg ..) (by positivity)

/-- Ball supporting our cutoff (plus some room). -/
structure Radius (ι) [Fintype ι] (m : ℕ) (M r δ : ℝ) : Prop where
  pos : 0 < δ
  safe (B : Box ι m M r) {t y} (ht : t ∈ B.I.set) (hy : YHas m y)
    (h : ynorm m (y - B.c t) ≤ 3*δ) : B.Inside t y

variable (ι) in
lemma radius (h : Regime m M r) : ∃ δ, Radius ι m M r δ := by
  have hr := h.width
  have hm : 3 ≤ m := (by decide : 3 ≤ 9).trans h.level
  obtain ⟨J, hJ, j⟩ := jet_bound ι hm
  let C := embedCost 3 0 ↑(m-1 : ℕ) * J
  have c : 0 ≤ C := mul_nonneg (embedCost_nonneg ..) hJ.le
  refine ⟨min 1 (r/(C+1)) / 3, by positivity, ?_⟩
  intro B t y ht hy hd
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), le_min_iff] at hd
  have hz := B.center.path.has t ht
  refine ⟨ht, hy, (triangle hy hz).trans ?_, fun x => ?_⟩
  · rw [add_comm M]
    exact add_le_add hd.1 (B.center.le t ht)
  rw [← Pi.sub_apply, ← hy.jet_sub hz hm]
  refine ((j (hy.sub hz) le_rfl).eval
    (lt_of_lt_of_le (by norm_num : _ < ((2 : ℕ) : ℝ)) (Nat.cast_le.mpr (by omega))) x).trans ?_
  rw [← mul_assoc, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (ynorm_nonneg ..)).trans
    ((le_div_iff₀ (by positivity : 0 < C+1)).mp hd.2)

variable {B} {t : ℝ} {y z : Y ι}

lemma Box.Inside.segment (hy : B.Inside t y) (hz : B.Inside t z) (x) (u)
    (hu : u ∈ segment ℝ (y.jet x) (z.jet x)) : QBound (m+1) B.Q (X.cons t x) u M :=
  B.tube t hy.time x u (by
    simp_rw [← dist_eq_norm]
    change u ∈ Metric.closedBall _ _
    exact (convex_closedBall ..).segment_subset
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy.near x)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.near x) hu)

lemma Box.Inside.q (hy : B.Inside t y) (x) : QBound (m+1) B.Q (X.cons t x) (y.jet x) M :=
  B.tube t hy.time x _ (hy.near x)

/-! ## Semilinear term -/

variable (B) in
def Box.N (t : ℝ) (y : Y ι) : Y ι := lift (post B.Q.low t y.jet)

variable (B) in
def Box.low (p : ℝ → Y ι) := fun t => B.N t (p t)

section
variable (h : Regime m M r) (hk : m ≤ k) (hk' : k ≤ m+1)
include h hk hk'

lemma low_path {S : Set ℝ} (hS : S ⊆ B.I.set)
    {p} (hp : YPath k S p) (hi : ∀ t ∈ S, B.Inside t (p t)) :
    YPath k S (B.low p) := by
  have hm := h.level
  exact lift_path (path_post (by omega)
    (fun t ht => B.per.low t (hS ht)) (hp.jet (by omega)) h.pos.le
    (fun t ht x => ((hi t ht).q x).low.lower (by omega)))

variable (ι) in
lemma growth :
    ∃ C > 0, ∀ {B : Box ι m M r} {t y}, B.Inside t y → YHas k y →
      YHas k (B.N t y) ∧ ynorm k (B.N t y) ≤ C * (1 + ynorm k y) := by
  have hm := h.level
  obtain ⟨J, hJ, j⟩ := jet_bound ι (show 3 ≤ m by omega)
  obtain ⟨K, hK, j'⟩ := jet_bound ι (show 3 ≤ k by omega)
  have := h.pos
  obtain ⟨C, hC, u⟩ := tame (Option (Fin 4) → ι → ℝ) (ι → ℝ) (show 3 ≤ k-1 by omega) h.pos.le
    (by positivity : 0 ≤ J * (M+1))
  refine ⟨C * (1 + K), by positivity, ?_⟩
  intro B t y i hy
  have e := u (B.per.low t i.time) (j' hy le_rfl)
    ((j i.has i.bound).lower (Nat.cast_le.mpr (by omega)))
    (fun x => (i.q x).low.lower (by omega))
  refine ⟨⟨has_zero _, e.has⟩, ?_⟩
  rw [Box.N, ynorm_lift, mul_assoc]
  refine e.le.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  linarith only [ynorm_nonneg k y, hK]

variable (ι) in
/-- Asymmetric Lipschitz estimate (only need a high bound for the second argument). -/
lemma low_lip {H : ℝ} (hH : 0 ≤ H) :
    ∃ L > 0, ∀ {B : Box ι m M r} {t y z}, B.Inside t y → B.Inside t z →
      YHas k y → YHas k z → ynorm k z ≤ H →
      ynorm k (B.N t y - B.N t z) ≤ L * ynorm k (y-z) := by
  have hm := h.level
  have hk3 : 3 ≤ k := by omega
  obtain ⟨K, hK, cost⟩ := jet_bound ι hk3
  obtain ⟨L, hL, u⟩ := lip (Option (Fin 4) → ι → ℝ) (ι → ℝ)
    (show 3 ≤ k-1 by omega) h.pos.le (by positivity : 0 ≤ K * (1+H))
  obtain ⟨C, hC, g⟩ := growth ι h hk hk'
  refine ⟨max (L * K) (C*(3+2*H)), by positivity, ?_⟩
  intro B t y z i j hy hz hb
  rcases le_total (ynorm k (y-z)) 1 with h1 | h1
  · -- Nearby, both bounded
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (ynorm_nonneg ..))
    rw [Box.N, Box.N, ← lift_sub, ynorm_lift, mul_assoc]
    have dy := (triangle hy hz).trans (add_le_add h1 hb)
    have dz := hb.trans (le_add_of_nonneg_left zero_le_one)
    refine (u (B.per.low t i.time) (cost hy dy) (cost hz dz)
      ?_ (fun x w hw => (i.segment j x w hw).low.lower (by omega))).le
    rw [← hy.jet_sub hz hk3]
    exact cost (hy.sub hz) le_rfl
  · -- Far: use linear growth
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (ynorm_nonneg ..))
    obtain ⟨a, b⟩ := g i hy
    obtain ⟨c, d⟩ := g j hz
    refine ((a.ynorm_sub_le c).trans (add_le_add b d)).trans ?_
    rw [← mul_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    linarith only [triangle hy hz, hb, h1, mul_le_mul_of_nonneg_left h1 hH]

end

/-! ## Cutoff

Scalar cutoff acting on the *output*. This avoids needing level m+1
for c, important for the propagation of regularity argument.
-/

variable {δ : ℝ}

/-- Cutoff profile in the m-norm. -/
def Box.chi (B : Box ι m M r) (δ : ℝ) (t) (y : Y ι) :=
  min 1 (max 0 ((2 * δ - ynorm m (y-B.c t))/δ))

def Box.Ncut (B : Box ι m M r) (δ : ℝ) (t) (y : Y ι) :=
  B.chi δ t y • B.N t y

def Box.cut (B : Box ι m M r) (δ : ℝ) (p : ℝ → Y ι) := fun t => B.Ncut δ t (p t)

lemma cut_eq (hδ : 0 < δ) (hd : ynorm m (y-B.c t) ≤ δ) : B.Ncut δ t y = B.N t y := by
  rw [Box.Ncut, Box.chi, min_eq_left, one_smul]
  exact le_max_of_le_right ((le_div_iff₀ hδ).mpr (by linarith only [hd]))

private lemma chi_zero (hδ : 0 < δ) (hd : 2*δ ≤ ynorm m (y-B.c t)) :
    B.chi δ t y = 0 := by
  rw [Box.chi, max_eq_left, min_eq_right zero_le_one]
  exact (div_le_iff₀ hδ).mpr (by linarith only [hd])

private lemma chi_bd : ‖B.chi δ t y‖ ≤ 1 := by
  unfold Box.chi
  rw [Real.norm_of_nonneg (by positivity)]
  exact min_le_left ..

private lemma chi_lip (ht : t ∈ B.I.set) (hy : YHas m y) (hz : YHas m z) (hδ : 0 < δ) :
    ‖B.chi δ t y - B.chi δ t z‖ ≤ ynorm m (y-z)/δ := by
  have nn := div_nonneg (ynorm_nonneg m (y-z)) hδ.le
  rw [Real.norm_eq_abs, Box.chi, Box.chi]
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simpa using nn) ?_)
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simpa using nn) ?_)
  rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hδ]
  have hc := B.center.path.has _ ht
  have a := triangle (hy.sub hc) (hz.sub hc)
  have b := triangle (hz.sub hc) (hy.sub hc)
  rw [sub_sub_sub_cancel_right] at a b
  rw [← neg_sub y, (hy.sub hz).ynorm_neg] at b
  exact div_le_div_of_nonneg_right
    (abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr b, sub_le_iff_le_add.mpr a⟩) hδ.le

private lemma chi_active (d : Radius ι m M r δ) (ht : t ∈ B.I.set) (hy : YHas m y)
    (h : B.chi δ t y ≠ 0) : B.Inside t y := by
  refine d.safe _ ht hy ?_
  by_contra! e
  exact h (chi_zero d.pos (by linarith only [e, d.pos]))

variable (h : Regime m M r) (d : Radius ι m M r δ) (hk : m ≤ k) (hk' : k ≤ m+1)
include h d hk hk'

lemma cut_growth :
    ∃ C > 0, ∀ (B : Box ι m M r) {t y}, t ∈ B.I.set → YHas k y →
      ynorm k (B.Ncut δ t y) ≤ C * (1 + ynorm k y) := by
  obtain ⟨C, hC, g⟩ := growth ι h hk hk'
  refine ⟨C, hC, fun B t y ht hy => ?_⟩
  rw [Box.Ncut]
  by_cases hc : B.chi δ t y = 0
  · rw [hc, zero_smul, ynorm_zero]
    exact mul_nonneg hC.le (add_nonneg zero_le_one (ynorm_nonneg ..))
  obtain ⟨a, b⟩ := g (chi_active d ht (hy.lower hk) hc) hy
  rw [a.ynorm_smul]
  exact (mul_le_of_le_one_left (ynorm_nonneg ..) chi_bd).trans b

/-- Lipschitz estimate for the cutoff. The extra norm bounds are automatic
at k=m: a global Lipschitz estimate there. -/
lemma cut_lip {H : ℝ} (hH : 0 ≤ H) :
    ∃ L > 0, ∀ (B : Box ι m M r) {t y z}, t ∈ B.I.set → YHas k y → YHas k z →
      (B.Inside t y → ynorm k y ≤ H) → (B.Inside t z → ynorm k z ≤ H) →
      ynorm k (B.Ncut δ t y - B.Ncut δ t z) ≤ L * ynorm k (y-z) := by
  obtain ⟨L, hL, l⟩ := low_lip ι h hk hk' hH
  obtain ⟨C, hC, g⟩ := growth ι h hk hk'
  have hδ := d.pos
  let D := C * (1+H)
  refine ⟨L + D/δ, by positivity, ?_⟩
  intro B t y z ht hy hz by' bz
  rw [Box.Ncut, Box.Ncut, add_mul, show D/δ * ynorm k (y-z) = ynorm k (y-z)/δ * D by ring]
  have nn := ynorm_nonneg k (y-z)

  -- Cost of the difference of cutoffs times either uncut N.
  have cost {w} (i : B.Inside t w) (hw : YHas k w) (b : ynorm k w ≤ H) :
      ynorm k ((B.chi δ t y - B.chi δ t z) • B.N t w) ≤ ynorm k (y-z)/δ * D := by
    obtain ⟨a, c⟩ := g i hw
    rw [a.ynorm_smul]
    refine mul_le_mul ((chi_lip ht (hy.lower hk) (hz.lower hk) hδ).trans
      (div_le_div_of_nonneg_right ((hy.sub hz).ynorm_lower hk) hδ.le))
      (c.trans ?_) (ynorm_nonneg ..) (by positivity)
    unfold D
    gcongr

  -- If at most one term is active, there's no other cost.
  by_cases e : B.chi δ t y = 0
  · rw [e, zero_smul]
    by_cases f : B.chi δ t z = 0
    · rw [f, zero_smul, sub_self, ynorm_zero]
      positivity
    have j := chi_active d ht (hz.lower hk) f
    exact le_add_of_nonneg_of_le (by positivity) (by simpa [e] using cost j hz (bz j))
  have i := chi_active d ht (hy.lower hk) e
  by_cases f : B.chi δ t z = 0
  · exact le_add_of_nonneg_of_le (by positivity) (by simpa [f] using cost i hy (by' i))

  -- Both active: also pay the usual Lipschitz cost.
  have j := chi_active d ht (hz.lower hk) f
  rw [show _ - _ = B.chi δ t y • (B.N t y - B.N t z) +
    (B.chi δ t y - B.chi δ t z) • B.N t z by rw [smul_sub, sub_smul, sub_add_sub_cancel]]
  have a := (g j hz).1
  have s := (g i hy).1.sub a
  refine ((s.smul _).ynorm_add_le (a.smul _)).trans (add_le_add ?_ (cost j hz (bz j)))
  rw [s.ynorm_smul]
  exact (mul_le_of_le_one_left (ynorm_nonneg ..) chi_bd).trans (l i j hy hz (bz j))

lemma cut_path {p} (hp : YPath k B.I.set p) : YPath k B.I.set (B.cut δ p) := by
  let a t := ynorm m (p t - B.c t)
  have ca : ContinuousOn a B.I.set := ((hp.lower hk).sub B.center.path).ynorm
  have loc t (ht : t ∈ B.I.set) :
      ∃ S ∈ 𝓝[B.I.set] t, YPath k S (B.cut δ p) := by
    by_cases h3 : a t < 3*δ
    · let S := B.I.set ∩ {t | a t ≤ 3*δ}
      refine ⟨S, inter_mem self_mem_nhdsWithin ((ca t ht).eventually (ge_mem_nhds h3)), ?_⟩
      have chi : ContinuousOn (fun s => B.chi δ s (p s)) S :=
        fun s hs => tendsto_const_nhds.min (tendsto_const_nhds.max
          (((ca.mono inter_subset_left s hs).tendsto.const_sub _).div_const _))
      exact (low_path h hk hk' inter_subset_left (hp.mono inter_subset_left) (fun s hs =>
        d.safe B hs.1 ((hp.lower hk).has _ hs.1) hs.2)).smul chi
    · refine ⟨{s | 2*δ ≤ a s},
        (ca t ht).eventually (le_mem_nhds (by linarith only [h3, d.pos])),
        YPath.zero.congr (fun s hs => ?_)⟩
      rw [Box.cut, Box.Ncut, chi_zero d.pos hs, zero_smul]; rfl
  constructor
  · intro t ht
    obtain ⟨_, hs, q⟩ := loc t ht
    exact q.has t (mem_of_mem_nhdsWithin ht hs)
  · intro t ht
    obtain ⟨_, hs, q⟩ := loc t ht
    exact (q.tends t (mem_of_mem_nhdsWithin ht hs)).mono_left (nhdsWithin_le_of_mem hs)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick
