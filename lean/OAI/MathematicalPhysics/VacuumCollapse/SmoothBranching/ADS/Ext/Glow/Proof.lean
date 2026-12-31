module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Glow.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Two-sided normal Green operator: proof

This is a continuous-time version of the exponential-kernel argument
(paragraph "Normal derivatives" of ADS roptic).
We are operating in the field at one zoom. Times `T` have price zero;
this contains very long tails (longer than any constant multiple of
the log scale), but e.g. fixed polynomial costs in t would still have
price zero. This makes it possible for coefficients, sources and
their parameter variations along the **whole** time set to obey
good price bounds. The price of the source passes through the
solution operator unchanged.

* `Scalar`: invert a stable scalar ODE, not necessarily linear,
  whose field has slope ≤ -0.01. Peano plus comparison gives solutions
  on any closed interval of T with zero data on the left. Lifts,
  included as part of the notion of solution, are essential: they
  allow mean value arguments despite disconnectedness.

  How to solve globally? The solutions stop depending on the initial
  data after time L (squared log size), by a weighted comparison:
  `exp (-0.01*L) = 0`. Thus solve on a sliding interval ending at
  the time of interest; uniqueness among **all** solutions globally
  follows. Lifts of the solution in time and parameters follow from
  forward uniqueness and the Euler renderer on the sliding interval.

* `Frame`, `Inverse`: constant change (u, v) = (U y, V y) almost diagonalizes:
  `u' = a u + b v + U f`, `v' = c u + d v + V f`, a negative and d
  positive. We find the unstable line as a graph u=k v via the
  scalar Riccati equation for k. (We use a clip in the quadratic
  term for global slope bounds; it's inactive at the solution.)
  Now w=u-k v gives exact triangularization. Solve first for w
  (from the past), then v (from the future).

* Analyticity along parameter arcs x ∈ delta replaces differentiated
  recurrence estimates. `arcConstant`: for x-independent matrix,
  linear price continuity suffices (interpolate the source in x).
  `Approx`: Picard iterate
  `y ↦ sol(A₀, fₓ + (A₀-Aₓ) y)` to approximate variable-matrix
  solutions by analytic families; each iteration gains the price of x.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Glow

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Ultra Set
open scoped Matrix

section
open scoped KArith
variable [Zoom]

lemma zeroT : (0 : K) ∈ T := by
  simp only [T, Set.mem_ofPred_eq] at *; exact Price.zero
lemma oneT : (1 : K) ∈ T := by
  simp only [T, Set.mem_ofPred_eq] at *; exact Price.one

lemma addT {t u} (ht : t ∈ T) (hu : u ∈ T) : t + u ∈ T := by
  simp only [T, Set.mem_ofPred_eq] at *; exact Price.add ht hu
lemma subT {t u} (ht : t ∈ T) (hu : u ∈ T) : t - u ∈ T := by
  simp only [T, Set.mem_ofPred_eq] at *; exact Price.sub ht hu
lemma negT {t} (ht : t ∈ T) : -t ∈ T := by
  simp only [T, Set.mem_ofPred_eq] at *; exact Price.neg ht

lemma ocT : T.OrdConnected := by
  constructor
  rintro a ha b hb t ⟨hat, htb⟩
  rcases le_total 0 t with h | h
  · exact Price.of_le hb h htb
  · rw [← neg_neg t]
    exact negT (Price.of_le (negT ha) (neg_nonneg.mpr h) (neg_le_neg hat))

lemma nearT {t} (ht : t ∈ T) : NearZ t T :=
  ⟨0, fun u hu => by simpa using addT (High.price hu) ht⟩

namespace Scalar

def L : K := K.logSize * K.logSize

lemma pos : 0 < L := mul_pos K.logSize_pos K.logSize_pos

lemma long : L ∈ T := by
  simpa [L, T] using ExactPrice.logSize.price.mul ExactPrice.logSize.price

def wt (t s : K) : K := K.exp (0.01 * (s - t))

variable {a b : K}

lemma ok (ab : a ≤ b) : ExpOK (0.01 * (a - b)) := .of_le .zero (by karith [ab])
lemma wt_nn (ab : a ≤ b) : 0 ≤ wt b a := K.exp_nonneg (ok ab)

lemma vanishes (ab : a ≤ b - L) : wt b a = 0 := by
  have h : a ≤ b := ab.trans (sub_le_self _ pos.le)
  refine le_antisymm (le_of_not_gt fun he => ?_) (wt_nn h)
  obtain ⟨p, hp⟩ := expOK_iff.mp ((K.exp_pos_iff (ok h)).mp he)
  rw [K.log_mon] at hp
  have q := K.real_lt_logSize (-p * 100)
  simp [map_ofNat] at q
  unfold L at ab
  karith [ab, hp, mul_lt_mul_of_pos_right q K.logSize_pos]

section
variable [ElemTheory] [SolveTheory] [IntegrationTheory]

@[elab_without_expected_type]
lemma cmp {d d' : K → K} (ab : a ≤ b) (hl : LiftsOn d (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDifZ d s 1 (d' s))
    (h : ∀ s ∈ Ioo a b, 0 ≤ d s → d' s + 0.01 * d s ≤ 0)
    (ini : wt b a * d a ≤ 0) :
    d b ≤ 0 := by
  by_contra! hb
  obtain ⟨c, ⟨ac, cb⟩, ini', hc⟩ : ∃ c ∈ Icc a b, wt b c * d c ≤ 0 ∧ ∀ s ∈ Icc c b, 0 ≤ d s := by
    by_cases all : ∀ s ∈ Icc a b, 0 ≤ d s
    · exact ⟨a, ⟨le_rfl, ab⟩, ini, all⟩
    push Not at all
    obtain ⟨x, ⟨ax, xb⟩, hx⟩ := all
    have lf : LiftsOn d (uIcc b x) := by
      rw [uIcc_of_ge xb]
      exact hl.mono (Icc_subset_Icc ax le_rfl)
    obtain ⟨c, hc, e, last⟩ := lf.neg.first_exit (neg_nonpos.mpr hb.le) (neg_nonneg.mpr hx.le)
    rw [uIcc_of_ge xb] at hc
    rw [uIcc_of_ge hc.2] at last
    exact ⟨c, ⟨ax.trans hc.1, hc.2⟩, by simp [neg_eq_zero.mp e],
      fun s hs => neg_nonpos.mp (last s hs)⟩
  have fin : 0 < wt b b * d b := by simpa [wt] using hb
  obtain rfl|lt := cb.eq_or_lt
  · exact fin.not_ge ini'
  let df s := wt b s * (d' s + 0.01 * d s)
  have lw : LiftsOn (wt b) (Icc c b) :=
    .exp (.mul (.const _) (.sub .id (.const _))) fun _ hs => ok hs.2
  have dw s (hs : s ∈ Ioo c b) : HasDifZ (fun s => wt b s * d s) s 1 (df s) := by
    have dd := hd s ⟨ac.trans_lt hs.1, hs.2⟩
    refine .congr_value (.mul (.comp_k (g := fun t => 0.01 * (t - b)) (f := K.exp)
      (hasDifZ_exp (ok hs.2.le) 1)
      (.mul (.const _) (.sub .id (.const _)))) dd) ?_
    simp [smul_eq_mul, df, wt]
    karith
  obtain ⟨s, hs, e⟩ := mean_valueZ lt (lw.mul (hl.mono (Icc_subset_Icc ac le_rfl))) dw
  have neg : df s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (wt_nn hs.2.le)
    (h s ⟨ac.trans_lt hs.1, hs.2⟩ (hc s ⟨hs.1.le, hs.2.le⟩))
  exact (sub_pos.mpr (ini'.trans_lt fin)).not_ge
    (e.trans_le (mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.mpr cb)))

end

lemma near {t} (ht : t ∈ Ioo a b) : NearZ t (Icc a b) := by
  let d := min (t - a) (b - t)
  have dp : 0 < d := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  obtain ⟨p, hp⟩ := exists_low dp.ne'
  refine ⟨p, fun s hs => ?_⟩
  have h := High.abs_lt hs hp
  rw [abs_of_pos dp, abs_lt] at h
  constructor
  · karith [h, show d ≤ t - a from min_le_left ..]
  · karith [h, show d ≤ b - t from min_le_right ..]

structure Falling (F : K → K → K) : Prop where
  lifts : LiftsOn (Function.uncurry F) (T ×ˢ univ)
  slope (s : K) : s ∈ T → ∀ x y, x ≤ y → F s y - F s x + 0.01 * (y - x) ≤ 0

variable {F : K → K → K} {y z : K → K}

def slab (t : K) : Set K := Icc (t - L) t

lemma st (t : K) : t - L ≤ t := sub_le_self _ pos.le
lemma ssT {t} (ht : t ∈ T) : slab t ⊆ T := ocT.out (subT ht long) ht

open Classical in
def steady (F : K → K → K) (t : K) : K :=
  if hy : ∃ y, SolvesZ F y (slab t) ∧ y (t - L) = 0 then hy.choose t else 0

variable [ElemTheory] [SolveTheory] [IntegrationTheory]

namespace Falling

variable (h : Falling F)
include h

lemma cmp (ab : a ≤ b) (hT : Icc a b ⊆ T)
    (hy : SolvesZ F y (Icc a b)) (hz : SolvesZ F z (Icc a b))
    (ini : wt b a * (y a - z a) ≤ 0) : y b ≤ z b :=
  sub_nonpos.mp (Scalar.cmp ab (hy.lifts.sub hz.lifts)
    (fun _ hs => (hy.hasDifZ (near hs)).sub (hz.hasDifZ (near hs)))
    (fun s hs d => h.slope s (hT (Ioo_subset_Icc_self hs)) _ _ (sub_nonneg.mp d)) ini)

lemma fence (ab : a ≤ b) (hT : Icc a b ⊆ T)
    (hy : SolvesZ F y (Icc a b)) (ini : y a = 0) {C : K} (hc : 0 ≤ C)
    (barrier : ∀ s ∈ Icc a b, 0 ≤ F s (-C) ∧ F s C ≤ 0) :
    |y b| ≤ C := by
  rw [abs_le]
  constructor
  · refine sub_nonpos.mp (Scalar.cmp ab (.sub (.const (-C)) hy.lifts)
      (fun _ hs => (HasDifZ.const _).sub (hy.hasDifZ (near hs))) ?_ ?_)
    · intro s hs d
      have hs' := Ioo_subset_Icc_self hs
      karith [h.slope s (hT hs') _ _ (sub_nonneg.mp d), (barrier s hs').1]
    · exact mul_nonpos_of_nonneg_of_nonpos (wt_nn ab) (by rw [ini]; karith [hc])
  · refine sub_nonpos.mp (Scalar.cmp ab (hy.lifts.sub (.const C))
      (fun _ hs => (hy.hasDifZ (near hs)).sub (.const _)) ?_ ?_)
    · intro s hs d
      have hs' := Ioo_subset_Icc_self hs
      karith [h.slope s (hT hs') _ _ (sub_nonneg.mp d), (barrier s hs').2]
    · exact mul_nonpos_of_nonneg_of_nonpos (wt_nn ab) (by rw [ini]; karith [hc])

variable [GenericTheory]

omit [ElemTheory] [SolveTheory] in
lemma barrier (ab : a ≤ b) (hT : Icc a b ⊆ T) :
    ∃ t ∈ Icc a b, let C := 100 * |F t 0|; 0 ≤ C ∧ ∀ s ∈ Icc a b, 0 ≤ F s (-C) ∧ F s C ≤ 0 := by
  have k : CompactZ (Icc a b) := by
    simpa [boxZ_set_k, uIcc_of_le ab] using (boxZ a b).compact_set
  have l : LiftsOn (fun t => F t 0) (Icc a b) :=
    h.lifts.comp (LiftsOn.id.pair (.const 0)) (fun _ hs => ⟨hT hs, trivial⟩)
  obtain ⟨t, ht, hm⟩ := k.exists_isMaxOn ⟨a, le_rfl, ab⟩ l.abs
  refine ⟨t, ht, ?_⟩
  have nn : 0 ≤ 100 * |F t 0| := by positivity
  refine ⟨nn, fun s hs => ?_⟩
  have := abs_le.mp (show |F s 0| ≤ |F t 0| from hm hs)
  constructor
  · karith [this, h.slope s (hT hs) _ _ (neg_nonpos.mpr nn)]
  · karith [this, h.slope s (hT hs) _ _ nn]

lemma segment (ab : a ≤ b) (hT : Icc a b ⊆ T) :
    ∃ y, SolvesZ F y (Icc a b) ∧ y a = 0 := by
  obtain ⟨s, _, hc, hb⟩ := h.barrier ab hT
  let r := 100 * |F s 0| + 1
  have rp : 0 < r := add_pos_of_nonneg_of_pos hc zero_lt_one
  obtain ⟨y, hy, yi, -⟩ := exists_solvesZ (F := F) (a := a) (b := b) (x := 0)
    (.const 0) (.const r) (fun _ _ => rp)
    (h.lifts.mono (fun _ hz => ⟨hT (by simpa [uIcc_of_le ab] using hz.1), trivial⟩))
    (by simpa [Cart.size_k] using rp)
    (fun t ht y hy hi _ => by
      rw [uIcc_of_le ab] at ht
      rw [uIcc_of_le ht.1] at hy
      have ss := Icc_subset_Icc (le_refl a) ht.2
      have := h.fence ht.1 (ss.trans hT) hy hi hc fun _ hx => hb _ (ss hx)
      simpa [Cart.size_k, r] using this.trans_lt (lt_add_one _))
  rw [uIcc_of_le ab] at hy
  exact ⟨y, hy, yi⟩

lemma window {t} (ht : t ∈ T) :
    ∃ y, SolvesZ F y (slab t) ∧ y (t - L) = 0 ∧ y t = steady F t := by
  have hy := h.segment (st t) (ssT ht)
  unfold steady slab
  rw [dite_eq_left hy]
  exact ⟨_, hy.choose_spec.1, hy.choose_spec.2, rfl⟩

lemma agree {t} (ht : t ∈ T) (hy : SolvesZ F y (slab t)) :
    y t = steady F t := by
  obtain ⟨z, hz, _, e⟩ := h.window ht
  rw [← e]
  exact le_antisymm
    (h.cmp (st _) (ssT ht) hy hz (by rw [vanishes le_rfl, zero_mul]))
    (h.cmp (st _) (ssT ht) hz hy (by rw [vanishes le_rfl, zero_mul]))

lemma has {t} (ht : t ∈ T) :
    HasDifZ (steady F) t 1 (F t (steady F t)) := by
  have sub := ocT.out (subT (subT ht oneT) long) (addT ht oneT)
  obtain ⟨y, hy, _⟩ := h.segment (by karith [pos]) sub
  have ev := mem_nhdsZ.mpr (near (show t ∈ Ioo (t - 1) (t + 1) from ⟨by karith, by karith⟩))
  have eq s (hs : s ∈ Icc (t - 1) (t + 1)) : y s = steady F s :=
    h.agree (ocT.out (subT ht oneT) (addT ht oneT) hs)
      (hy.mono (Icc_subset_Icc (sub_le_sub_right hs.1 L) hs.2))
  rw [← eq t ⟨by karith, by karith⟩]
  exact (hy.hasDifZ (near ⟨by karith [pos], by karith⟩)).congr
    (by filter_upwards [ev] using eq)

lemma bound {C} (hc : 0 ≤ C) (hb : ∀ s ∈ T, 0 ≤ F s (-C) ∧ F s C ≤ 0)
    {t} (ht : t ∈ T) : |steady F t| ≤ C := by
  obtain ⟨y, hy, i, e⟩ := h.window ht
  rw [← e]
  exact h.fence (st _) (ssT ht) hy i hc fun _ hs => hb _ (ssT ht hs)

lemma render {t} (ht : t ∈ T) {g : Hy (ℝ → ℝ → ℝ)}
    (hm : ModelsOn (Function.uncurry F) (Function.uncurry g) (T ×ˢ univ))
    {x r : Hy ℝ} (hx : Reads t x) (hr : Reads L r) :
    Reads (steady F t) (Render.flow g (x - r) 0 x) := by
  obtain ⟨y, hy, i, e⟩ := h.window ht
  rw [← e]
  rw [slab, ← uIcc_of_le (st t)] at hy
  refine hy.reads_of_unique (D := fun _ => univ) ?_ (hm.mono ?_)
    ⟨1, zero_lt_one, fun _ _ _ _ => trivial⟩ (hx.sub hr) (by rw [i]; exact Reads.zeroK) hx
  · intro c hc z hz ini
    rw [uIcc_of_le (st t)] at hy hc
    rw [uIcc_of_le hc.1] at hz
    have sub := Icc_subset_Icc (le_refl (t - L)) hc.2
    have hcT := sub.trans (ssT ht)
    exact le_antisymm
      (h.cmp hc.1 hcT hz (hy.mono sub) (by simp [ini]))
      (h.cmp hc.1 hcT (hy.mono sub) hz (by simp [ini]))
  · rw [uIcc_of_le (st t)]
    exact fun _ hq => ⟨ssT ht hq.1, trivial⟩

lemma unique (ly : LiftsOn y T) (dy : ∀ s ∈ T, HasDifZ y s 1 (F s (y s))) :
    EqOn y (steady F) T := by
  have sol : SolvesZ F y T := .of_hasDifZ ly
    (h.lifts.comp (.pair .id ly) fun _ hs => ⟨hs, trivial⟩) fun _ hs => dy _ hs.mem
  exact fun _ ht => h.agree ht (sol.mono (ssT ht))

lemma steadyL : LiftsOn (steady F) T := by
  refine ⟨fun x => Render.flow (fun t y => h.lifts.model (t, y)) (x - rep L) 0 x, ?_⟩
  exact fun _ ht _ hx =>
    h.render (g := fun t y => h.lifts.model (t, y)) ht h.lifts.models hx (.rep _)

end Falling

lemma family [GenericTheory] {D R : Type} [Reps D R] {S : Set D} {G : D → K → K → K}
    (l : LiftsOn (fun q : (D × K) × K => G q.1.1 q.1.2 q.2) ((S ×ˢ T) ×ˢ univ))
    (h : ∀ x ∈ S, Falling (G x)) :
    LiftsOn (fun q => steady (G q.1) q.2) (S ×ˢ T) := by
  refine ⟨fun q => Render.flow (fun t y => l.model ((q.1, t), y)) (q.2 - rep L) 0 q.2, ?_⟩
  intro p hp q hq
  exact (h p.1 hp.1).render (g := fun t y => l.model ((q.1, t), y)) hp.2
    (fun _ hu _ hr => l.models ⟨⟨hp.1, hu.1⟩, trivial⟩ ((hq.fst.pair hr.fst).pair hr.snd))
    hq.snd (.rep _)

end Scalar

/-! ## Triangularization -/

open Scalar

namespace Frame

def U (f : Vec) := 3 * f 0 + f 1
def V (f : Vec) := 3 * f 0 - f 1

def decode (x y : K) : Vec := ![6⁻¹ * (x + y), 2⁻¹ * (x - y)]

lemma decode_eq (f : Vec) : decode (U f) (V f) = f := by
  ext i
  fin_cases i <;> simp [decode, U, V] <;> karith

def a (M : Mat) := - U (M *ᵥ decode 1 0)
def b (M : Mat) := - U (M *ᵥ decode 0 1)
def c (M : Mat) := - V (M *ᵥ decode 1 0)
def d (M : Mat) := - V (M *ᵥ decode 0 1)

variable {M : Mat} {f : Vec}

lemma rhsU (M : Mat) (f y : Vec) :
    U (f - M *ᵥ y) = U f + a M * U y + b M * V y := by
  simp [a, b, U, V, Matrix.mulVec, dotProduct, Fin.sum_univ_two, decode]
  karith

lemma rhsV (M : Mat) (f y : Vec) :
    V (f - M *ᵥ y) = V f + c M * U y + d M * V y := by
  simp [c, d, U, V, Matrix.mulVec, dotProduct, Fin.sum_univ_two, decode]
  karith

def clip (x : K) := min 0.1 (max (-0.1) x)
def ric (M : Mat) (x : K) := b M + (a M - d M) * x - c M * clip x ^ 2
def stable (M : Mat) (f : Vec) (k x : K) := U f - k * V f + (a M - c M * k) * x
def unstable (M : Mat) (f : Vec) (k w x : K) := V f + c M * w + (d M + c M * k) * x

lemma clip_eq {x} (hx : |x| ≤ 0.1) : clip x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [clip, max_eq_right h1, min_eq_right h2]

lemma clipLip {x y} (h : x ≤ y) : |clip y ^ 2 - clip x ^ 2| ≤ 0.2 * (y - x) := by
  rw [sq_sub_sq, abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by karith)
  · have this (z) : |clip z| ≤ 0.1 := abs_le.mpr
      ⟨le_min (by karith) (le_max_left ..), min_le_left ..⟩
    karith [this x, this y, abs_add_le (clip y) (clip x)]
  · unfold clip
    conv_rhs => rw [← abs_of_nonneg (sub_nonneg.mpr h)]
    exact (abs_min_sub_min_le_max ..).trans (max_le (by simp) ((abs_max_sub_max_le_max ..).trans
      (max_le (by simp) le_rfl)))

lemma caps (h : Near M) :
    a M ≤ -0.048 ∧ 0.048 ≤ d M ∧ |b M| ≤ 0.04 * (d M - a M) ∧ |c M| ≤ 0.11 := by
  obtain ⟨s, ⟨s1, s2⟩, g1, g2, g3, g4⟩ := h
  simp only [abs_le] at *
  simp [a, b, c, d, U, V, Matrix.mulVec, dotProduct, Fin.sum_univ_two, decode]
  constructor
  · karith [g1, g2, g3, g4, s1, s2]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> karith [g1, g2, g3, g4, s1, s2]

lemma priced {x : K} {n : ℕ} (hx : |x| ≤ (n:K)) : Price 0 x :=
  Price.of_abs_le (by simpa using Price.real n : Price 0 (n:K)) (hx.trans (le_abs_self _))

lemma priceM (h : Near M) : Price 0 M := by
  obtain ⟨s, ⟨s1, s2⟩, g1, g2, g3, g4⟩ := h
  simp only [abs_le] at *
  intro i j
  refine priced (n := 20) (abs_le.mpr ?_)
  norm_num
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] <;>
    constructor <;> karith [g1, g2, g3, g4, s1, s2]

lemma ricSlope (h : Near M) (x y : K) (hx : x ≤ y) :
    ric M y - ric M x + 0.01 * (y - x) ≤ 0 := by
  obtain ⟨a1, d1, _, c1⟩ := caps h
  have abs : |c M * (clip y ^ 2 - clip x ^ 2)| ≤ 0.11 * (0.2 * (y - x)) := by
    rw [abs_mul]
    exact mul_le_mul c1 (clipLip hx) (abs_nonneg _) (by karith)
  have m := mul_le_mul_of_nonneg_right (sub_le_sub a1 d1) (sub_nonneg.mpr hx)
  unfold ric
  karith [m, hx, abs_le.mp abs]

lemma ricFence (h : Near M) : 0 ≤ ric M (-0.1) ∧ ric M 0.1 ≤ 0 := by
  obtain ⟨a1, d1, b1, c1⟩ := caps h
  rw [abs_le] at b1 c1
  norm_num [ric, clip]
  constructor <;> karith [a1, d1, b1, c1]

lemma rates (h : Near M) {k} (hk : |k| ≤ 0.1) :
    a M - c M * k ≤ -0.037 ∧ 0.037 ≤ d M + c M * k := by
  obtain ⟨a1, d1, _, c1⟩ := caps h
  have abs : |c M * k| ≤ 0.11 * 0.1 := by
    rw [abs_mul]
    exact mul_le_mul c1 hk (abs_nonneg _) (by karith)
  rw [abs_le] at abs
  constructor <;> karith [a1, d1, abs]

variable {C k w : K}

lemma boundUV (hf : ∀ i, |f i| ≤ C) : |U f| ≤ 4 * C ∧ |V f| ≤ 4 * C := by
  simp only [U, V, abs_le]
  constructor <;> constructor <;> karith [abs_le.mp (hf 0), abs_le.mp (hf 1)]

lemma fenceS (h : Near M) (hc : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) (hk : |k| ≤ 0.1) :
    0 ≤ stable M f k (-(120 * C)) ∧ stable M f k (120 * C) ≤ 0 := by
  have u := abs_le.mp (boundUV hf).1
  have v : |k * V f| ≤ 0.1 * (4 * C) := by
    rw [abs_mul]
    exact mul_le_mul hk (boundUV hf).2 (abs_nonneg _) (by karith)
  have loss := mul_le_mul_of_nonneg_right (rates h hk).1 hc
  unfold stable
  constructor <;> karith [u, loss, hc, abs_le.mp v]

lemma fenceU (h : Near M) (hc : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) (hk : |k| ≤ 0.1)
    (hw : |w| ≤ 120 * C) :
    0 ≤ -unstable M f k w (-(500 * C)) ∧ -unstable M f k w (500 * C) ≤ 0 := by
  have v := abs_le.mp (boundUV hf).2
  have j : |c M * w| ≤ 0.11 * (120 * C) := by
    rw [abs_mul]
    exact mul_le_mul (caps h).2.2.2 hw (abs_nonneg _) (by karith)
  have loss := mul_le_mul_of_nonneg_right (rates h hk).2 hc
  unfold unstable
  constructor <;> karith [v, loss, hc, abs_le.mp j]

variable {D R : Type} [Reps D R] {S : Set D}
variable {m : D → Mat} {g : D → Vec} {x y z : D → K}

lemma liftU (l : LiftsOn g S) : LiftsOn (fun t => U (g t)) S :=
  .add (.mul (.const _) (l.apply _)) (l.apply _)
lemma liftV (l : LiftsOn g S) : LiftsOn (fun t => V (g t)) S :=
  .sub (.mul (.const _) (l.apply _)) (l.apply _)

lemma liftA (l : LiftsOn m S) : LiftsOn (fun t => a (m t)) S :=
  (liftU (l.mulVec (.const _))).neg
lemma liftB (l : LiftsOn m S) : LiftsOn (fun t => b (m t)) S :=
  (liftU (l.mulVec (.const _))).neg
lemma liftC (l : LiftsOn m S) : LiftsOn (fun t => c (m t)) S :=
  (liftV (l.mulVec (.const _))).neg
lemma liftD (l : LiftsOn m S) : LiftsOn (fun t => d (m t)) S :=
  (liftV (l.mulVec (.const _))).neg

lemma liftRic (l : LiftsOn m S) (lx : LiftsOn x S) :
    LiftsOn (fun t => ric (m t) (x t)) S :=
  .sub ((liftB l).add (((liftA l).sub (liftD l)).mul lx))
    ((liftC l).mul (.pow (.min (.const _) (.max (.const _) lx)) 2))

lemma liftStable (l : LiftsOn m S) (lg : LiftsOn g S) (lx : LiftsOn x S) (ly : LiftsOn y S) :
    LiftsOn (fun t => stable (m t) (g t) (x t) (y t)) S :=
  .add ((liftU lg).sub (lx.mul (liftV lg))) (((liftA l).sub ((liftC l).mul lx)).mul ly)

lemma liftUnstable (l : LiftsOn m S) (lg : LiftsOn g S) (lx : LiftsOn x S) (ly : LiftsOn y S)
    (lz : LiftsOn z S) :
    LiftsOn (fun t => unstable (m t) (g t) (x t) (y t) (z t)) S :=
  .add ((liftV lg).add ((liftC l).mul ly)) (((liftD l).add ((liftC l).mul lx)).mul lz)

lemma liftDecode (lx : LiftsOn x S) (ly : LiftsOn y S) :
    LiftsOn (fun t => decode (x t) (y t)) S := by
  refine .pi fun i => ?_
  fin_cases i
  · exact .mul (.const _) (lx.add ly)
  · exact .mul (.const _) (lx.sub ly)

end Frame

open Glow.Frame Ultra.Frame

namespace Inverse

section
variable (A : K → Mat) (f : K → Vec)
def Ric (t : K) := ric (A t)
def k := steady (Ric A)
def S (t : K) := stable (A t) (f t) (k A t)
def w := steady (S A f)
def P (t : K) := unstable (A t) (f t) (k A t) (w A f t)
def Z (t x : K) := -P A f (-t) x
def v (t : K) := steady (Z A f) (-t)
def u (t : K) := w A f t + k A t * v A f t
def sol (t : K) := decode (u A f t) (v A f t)
end

end Inverse

open Inverse

lemma leftL {D R B Q : Type} [Reps D R] [Reps B Q] {g : D → B} {W : Set D}
    (h : LiftsOn g W) :
    LiftsOn (fun q : D × K => g q.1) (W ×ˢ univ) :=
  h.comp LiftsOn.id.fst (fun _ hq => hq.1)

lemma revL {D R : Type} [Reps D R] {g : K → D} (h : LiftsOn g T) :
    LiftsOn (fun t => g (-t)) T :=
  h.comp LiftsOn.id.neg (fun _ ht => negT ht)

lemma revD {y : K → K} {t d : K} (dy : HasDifZ y (-t) 1 d) :
    HasDifZ (fun s => y (-s)) t 1 (-d) :=
  (.congr_value (dy.comp_k (g := fun s => -s) HasDifZ.id.neg) (by simp))

lemma decodeD {x y : K → K} {t} {d : Vec} (dx : HasDifZ x t 1 (U d))
    (dy : HasDifZ y t 1 (V d)) :
    HasDifZ (fun s => decode (x s) (y s)) t 1 d := by
  rw [← decode_eq d]
  refine hasDifZ_pi_iff.mpr fun i => ?_
  fin_cases i <;> simp only [decode, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact .congr_value (.mul (.const _) (dx.add dy)) (by simp)
  · exact .congr_value (.mul (.const _) (dx.sub dy)) (by simp)

lemma uD {y : K → Vec} {t d} (dy : HasDifZ y t 1 d) :
    HasDifZ (fun s => U (y s)) t 1 (U d) := by
  unfold U
  exact .congr_value (.add (.mul (.const _) (dy.apply _)) (dy.apply _)) (by simp)
lemma vD {y : K → Vec} {t d} (dy : HasDifZ y t 1 d) :
    HasDifZ (fun s => V (y s)) t 1 (V d) := by
  unfold V
  exact .congr_value (.sub (.mul (.const _) (dy.apply _)) (dy.apply _)) (by simp)

lemma u_decode (x y : K) : U (decode x y) = x := by simp [U, decode]; karith
lemma v_decode (x y : K) : V (decode x y) = y := by simp [V, decode]; karith

namespace Ready

variable {A : K → Mat} {f : K → Vec} (h : Ready A f)
include h

lemma slopeRic : Falling (Ric A) :=
  ⟨liftRic (leftL h.liftsA) LiftsOn.id.snd, fun t ht => ricSlope (h.near t ht)⟩

variable [ElemTheory] [SolveTheory] [IntegrationTheory] [GenericTheory]

lemma slopeK {t} (ht : t ∈ T) : |k A t| ≤ 0.1 :=
  h.slopeRic.bound (by karith) (fun s hs => ricFence (h.near s hs)) ht

lemma dk {t} (ht : t ∈ T) :
    HasDifZ (k A) t 1 (b (A t) + (a (A t) - d (A t)) * k A t - c (A t) * k A t ^ 2) := by
  have : HasDifZ (k A) t 1 (ric (A t) (k A t)) := h.slopeRic.has ht
  rwa [ric, clip_eq (h.slopeK ht)] at this

lemma liftK : LiftsOn (k A) T := h.slopeRic.steadyL

lemma slopeS : Falling (S A f) := by
  refine ⟨liftStable (leftL h.liftsA) (leftL h.liftsF) (leftL h.liftK) LiftsOn.id.snd, ?_⟩
  intro t ht x y hxy
  have r := (rates (h.near t ht) (h.slopeK ht)).1
  unfold S stable
  karith [hxy, mul_le_mul_of_nonneg_right r (sub_nonneg.mpr hxy)]

lemma liftW : LiftsOn (w A f) T := h.slopeS.steadyL

lemma slopeZ : Falling (Z A f) := by
  refine ⟨(liftUnstable (leftL (revL h.liftsA)) (leftL (revL h.liftsF))
    (leftL (revL h.liftK)) (leftL (revL h.liftW)) LiftsOn.id.snd).neg, ?_⟩
  intro t ht x y hxy
  have r := (rates (h.near _ (negT ht)) (h.slopeK (negT ht))).2
  unfold Z P unstable
  karith [hxy, mul_le_mul_of_nonneg_right r (sub_nonneg.mpr hxy)]

lemma liftV' : LiftsOn (v A f) T := revL h.slopeZ.steadyL

lemma dv {t} (ht : t ∈ T) : HasDifZ (v A f) t 1 (P A f t (v A f t)) := by
  have : HasDifZ (v A f) t 1 (-Z A f (-t) (v A f t)) := revD (h.slopeZ.has (negT ht))
  simpa only [Z, neg_neg] using this

lemma good : hold A f (sol A f) := by
  refine ⟨liftDecode (h.liftW.add (h.liftK.mul h.liftV')) h.liftV', fun t ht => ?_⟩
  unfold sol
  refine decodeD ?_ ?_
  · rw [rhsU, u_decode, v_decode]
    have dw : HasDifZ (w A f) t 1 (S A f t (w A f t)) := h.slopeS.has ht
    refine (dw.add ((h.dk ht).mul (h.dv ht))).congr_value ?_
    unfold u S P stable unstable
    karith
  · rw [rhsV, u_decode, v_decode]
    refine (h.dv ht).congr_value ?_
    unfold P unstable u
    karith

lemma only {y} (hy : hold A f y) : EqOn y (sol A f) T := by
  have hw : EqOn (fun t => U (y t) - k A t * V (y t)) (w A f) T := by
    refine h.slopeS.unique (.sub (liftU hy.1) (h.liftK.mul (liftV hy.1))) fun t ht => ?_
    refine ((uD (hy.2 t ht)).sub ((h.dk ht).mul (vD (hy.2 t ht)))).congr_value ?_
    rw [rhsU, rhsV]
    unfold S stable
    karith
  have dy t (ht : t ∈ T) : HasDifZ (fun s => V (y s)) t 1 (P A f t (V (y t))) := by
    refine (vD (hy.2 t ht)).congr_value ?_
    unfold P unstable
    rw [rhsV, ← hw ht]
    karith
  have hv : EqOn (fun t => V (y (-t))) (steady (Z A f)) T :=
    h.slopeZ.unique (revL (g := fun t => V (y t)) (liftV hy.1)) fun _ ht =>
      revD (y := fun t => V (y t)) (dy _ (negT ht))
  intro t ht
  have hv' : V (y t) = v A f t := by simpa [v] using hv (negT ht)
  rw [sol, u, ← hv', ← hw ht, sub_add_cancel, decode_eq]

lemma center : green A f = sol A f 0 := by
  have hy : ∃ y, hold A f y := ⟨_, h.good⟩
  rw [green, dite_eq_left hy]
  exact h.only hy.choose_spec zeroT

lemma center_eq {y} (hy : hold A f y) : green A f = y 0 :=
  h.center.trans (h.only hy zeroT).symm

lemma bound {C} (hf : ∀ t ∈ T, ∀ i, |f t i| ≤ C)
    {s} (hs : s ∈ T) : ∀ i, |sol A f s i| ≤ 1000 * C := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hf _ zeroT 0)
  have bw {t} (ht : t ∈ T) : |w A f t| ≤ 120 * C :=
    h.slopeS.bound (by positivity)
      (fun s hs => fenceS (h.near s hs) hc (hf s hs) (h.slopeK hs)) ht
  have bv : |v A f s| ≤ 500 * C :=
    h.slopeZ.bound (by positivity)
      (fun _ hs => fenceU (h.near _ (negT hs)) hc (hf _ (negT hs))
        (h.slopeK (negT hs)) (bw (negT hs))) (negT hs)
  have bk : |k A s * v A f s| ≤ 0.1 * (500 * C) := by
    rw [abs_mul]
    exact mul_le_mul (h.slopeK hs) bv (abs_nonneg _) (by karith)
  intro i
  rw [abs_le]
  fin_cases i <;> simp [sol, u, decode] <;>
    constructor <;> karith [abs_le.mp bv, abs_le.mp (bw hs), abs_le.mp bk]

lemma price {p} (hf : ∀ t ∈ T, Price p (f t))
    {s} (hs : s ∈ T) : Price p (sol A f s) := by
  intro i
  refine Price.close ?_
  intro q hq
  have bound t (ht : t ∈ T) j : |f t j| ≤ mon q :=
    (price_mon_all_iff.mp (hf t ht j) q hq).le
  refine Price.of_abs_le ?_ ((h.bound bound hs i).trans (le_abs_self _))
  simpa [map_ofNat] using (Price.real 1000).mul (Price.mon q)

end Ready

section
variable {D R : Type} [Reps D R] {W : Set D}

lemma flipL {B Q : Type} [Reps B Q] {g : D × K → B} (h : LiftsOn g (W ×ˢ T)) :
    LiftsOn (fun q => g (q.1, -q.2)) (W ×ˢ T) :=
  h.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.neg) (fun _ hq => ⟨hq.1, negT hq.2⟩)

variable [ElemTheory] [SolveTheory] [IntegrationTheory] [GenericTheory]

lemma liftGreen {A : D → K → Mat} {f : D → K → Vec}
    (la : LiftsOn (Function.uncurry A) (W ×ˢ T))
    (lf : LiftsOn (Function.uncurry f) (W ×ˢ T))
    (hn : ∀ x ∈ W, ∀ t ∈ T, Near (A x t)) :
    LiftsOn (fun x => green (A x) (f x)) W := by
  have r x (hx : x ∈ W) : Ready (A x) (f x) :=
    ⟨la.comp (.pair (.const x) .id) (fun _ ht => ⟨hx, ht⟩),
     lf.comp (.pair (.const x) .id) (fun _ ht => ⟨hx, ht⟩), hn x hx⟩
  have lk : LiftsOn (fun q => k (A q.1) q.2) (W ×ˢ T) :=
    family (G := fun x => Ric (A x)) (liftRic (leftL la) LiftsOn.id.snd)
      fun _ hx => (r _ hx).slopeRic
  have lw : LiftsOn (fun q => w (A q.1) (f q.1) q.2) (W ×ˢ T) :=
    family (G := fun x => S (A x) (f x))
      (liftStable (leftL la) (leftL lf) (leftL lk) LiftsOn.id.snd) fun _ hx => (r _ hx).slopeS
  have lz := family (G := fun x => Z (A x) (f x))
    ((liftUnstable (leftL (flipL la)) (leftL (flipL lf)) (leftL (flipL lk)) (leftL (flipL lw))
      LiftsOn.id.snd).neg) fun _ hx => (r _ hx).slopeZ
  have lv := flipL lz
  have ls : LiftsOn (fun q => sol (A q.1) (f q.1) q.2) (W ×ˢ T) :=
    liftDecode (lw.add (lk.mul lv)) lv
  exact (ls.comp (LiftsOn.id.pair (.const 0)) (fun _ hx => ⟨hx, zeroT⟩)).congr
    fun x hx => (r x hx).center.symm

end

section

variable {A : K → Mat} {f g y z : K → Vec}

lemma Ready.swap (h : Ready A f) (lg : LiftsOn g T) : Ready A g :=
  ⟨h.liftsA, lg, h.near⟩

/-! ## Linearity and parameter dependence -/

lemma hold.add (h : hold A f y) (h' : hold A g z) :
    hold A (fun t => f t + g t) (fun t => y t + z t) :=
  ⟨h.1.add h'.1, fun t ht => ((h.2 t ht).add (h'.2 t ht)).congr_value (by
    rw [Matrix.mulVec_add]
    exact sub_add_sub_comm ..)⟩

lemma hold.sub (h : hold A f y) (h' : hold A g z) :
    hold A (fun t => f t - g t) (fun t => y t - z t) :=
  ⟨h.1.sub h'.1, fun t ht => ((h.2 t ht).sub (h'.2 t ht)).congr_value (by
    rw [Matrix.mulVec_sub]
    exact sub_sub_sub_comm ..)⟩

lemma hold.smul (h : hold A f y) (c : K) :
    hold A (fun t => c • f t) (fun t => c • y t) :=
  ⟨.smul (.const _) h.1, fun t ht => ((h.2 t ht).const_smul c).congr_value (by
    rw [Matrix.mulVec_smul, smul_sub])⟩

lemma hold.sum {ι : Type} (s : Finset ι) {F Y : ι → K → Vec} (h : ∀ i, hold A (F i) (Y i)) :
    hold A (fun t => ∑ i ∈ s, F i t) (fun t => ∑ i ∈ s, Y i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.const _, fun _ _ => (HasDifZ.const _).congr_value (by simp)⟩
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable [ElemTheory] [SolveTheory] [IntegrationTheory] [GenericTheory]

lemma Ready.priceAny (h : Ready A f) (hy : hold A f y)
    {p} (hp : ∀ t ∈ T, Price p (f t)) {s} (hs : s ∈ T) : Price p (y s) := by
  rw [h.only hy hs]
  exact h.price hp hs

variable [ArcTheory]

lemma arcConstant {F : K → K → Vec} (p : ℝ)
    (h : ∀ x ∈ delta, Ready A (F x))
    (ha : ∀ t ∈ T, Arc (fun x => F x t))
    (hp : ∀ x ∈ delta, ∀ t ∈ T, Price p (F x t))
    {s} (hs : s ∈ T) : Arc (fun x => sol A (F x) s) := by
  refine arc_of_linear (f := fun i : T => fun x => F x i) (fun i => ha _ i.property)
    (fun x hx => ⟨p, fun i => hp x hx _ i.property⟩) (fun q => ⟨q, ?_⟩)
  intro n x u c hx hu _ hb
  have l : LiftsOn (fun t => F x t - ∑ j, c j • F (u j) t) T :=
    (h x hx).liftsF.sub (.sum fun j _ => .smul (.const _) (h _ (hu j)).liftsF)
  have hy := (h x hx).good.sub
    (hold.sum Finset.univ (fun j => (h _ (hu j)).good.smul (c j)))
  exact ((h x hx).swap l).priceAny hy (fun t ht => hb ⟨t, ht⟩) hs

end

lemma act {a : K → Mat} {y : K → Vec} (ha : Arc a) (hy : Arc y) :
    Arc (fun x => a x *ᵥ y x) :=
  fun i => .sum (s := Finset.univ) fun j _ => (ha.entry i j).mul (hy j)

namespace Approx

variable [ElemTheory] [SolveTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]
variable {A : K → K → Mat} {f : K → K → Vec} (p : ℝ)
    (h : ∀ x ∈ delta, Ready (A x) (f x))
    (hp : ∀ x ∈ delta, ∀ t ∈ T, Price p (f x t))
    (ha : ∀ t ∈ T, Arc (fun x => A x t))
    (hf : ∀ t ∈ T, Arc (fun x => f x t))

include h hp ha hf

lemma approx {r} (hr : 0 < r) (n : ℕ) :
    ∃ y : K → K → Vec, (∀ t ∈ T, Arc (fun x => y x t)) ∧
      (∀ x ∈ delta, LiftsOn (y x) T ∧ ∀ t ∈ T, Price p (y x t)) ∧
      ∀ x, Price r x → ∀ t ∈ T, Price (p + n * r) (sol (A x) (f x) t - y x t) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => .const _, fun _ _ => ⟨.const _, fun _ _ => Price.zero⟩,
      fun x hx t ht => ?_⟩
    have hxd : x ∈ delta := hx.high hr
    simpa using (h x hxd).price (hp x hxd) ht
  | succ n ih =>
    obtain ⟨y, ya, yg, ye⟩ := ih
    let D (x t : K) := A 0 t - A x t
    let g (x : K) (z : K → Vec) t := f x t + D x t *ᵥ z t
    have h0 := h 0 zero_mem_delta
    have rg x (hx : x ∈ delta) z (lz : LiftsOn z T) : Ready (A 0) (g x z) :=
      h0.swap ((h x hx).liftsF.add ((h0.liftsA.sub (h x hx).liftsA).mulVec lz))
    let F x := g x (y x)
    have hF x hx : Ready (A 0) (F x) := rg x hx _ (yg x hx).1
    have aF t (ht : t ∈ T) : Arc (fun x => F x t) :=
      (hf t ht).add (act ((Arc.const _).sub (ha t ht)) (ya t ht))
    have pa t (ht : t ∈ T) x (hx : x ∈ delta) := priceM ((h x hx).near t ht)
    have pF x (hx : x ∈ delta) t (ht : t ∈ T) : Price p (F x t) := by
      have pd : Price 0 (D x t) := (pa t ht 0 zero_mem_delta).sub (pa t ht x hx)
      exact (hp x hx t ht).add (by simpa using pd.mulVec ((yg x hx).2 t ht))
    refine ⟨fun x => sol (A 0) (F x), fun _ ht => arcConstant p hF aF pF ht,
      fun x hx => ⟨(hF x hx).good.1, fun _ ht => (hF x hx).price (pF x hx) ht⟩, ?_⟩
    intro x hx s hs
    have hxd : x ∈ delta := hx.high hr
    let z := sol (A x) (f x)
    have hz : hold (A x) (f x) z := (h x hxd).good
    have hz' : hold (A 0) (g x z) z := by
      refine ⟨hz.1, fun t ht => (hz.2 t ht).congr_value ?_⟩
      unfold g D
      rw [Matrix.sub_mulVec]
      rw [add_sub_assoc, sub_right_comm, sub_self, zero_sub, ← sub_eq_add_neg]
    have rd := h0.swap ((rg x hxd z hz.1).liftsF.sub (hF x hxd).liftsF)
    refine rd.priceAny (hz'.sub (hF x hxd).good) ?_ hs
    intro t ht
    have pd : Price r (D x t) := by
      have he : Price r (0 - x) := by simpa using hx.neg
      simpa [D] using (ha t ht).price_sub (pa t ht) zero_mem_delta hxd he
    unfold F g
    rw [add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
    exact (pd.mulVec (ye x hx t ht)).mono (by push_cast; linarith)

lemma arc : Arc (fun x => green (A x) (f x)) := by
  apply arc_of_approx
  intro r hr q
  obtain ⟨n, hn⟩ := exists_nat_gt ((q - p)/r)
  obtain ⟨y, ya, _, ye⟩ := approx p h hp ha hf hr n
  refine ⟨_, ya _ zeroT, fun x hx => ?_⟩
  rw [(h x (hx.high hr)).center]
  exact (ye x hx 0 zeroT).mono (by linarith [(div_lt_iff₀ hr).mp hn])

end Approx

namespace Ready

variable [ElemTheory] [SolveTheory] [IntegrationTheory] [GenericTheory]
variable {A A' : K → Mat} {f g : K → Vec}

lemma congr (h : Ready A f) (ha : EqOn A A' T) (hf : EqOn f g T) :
    green A f = green A' g := by
  have h' : Ready A' g := ⟨h.liftsA.congr ha, h.liftsF.congr hf,
    fun _ ht => by rw [← ha ht]; exact h.near _ ht⟩
  have hy : hold A' g (sol A f) := ⟨h.good.1,
    fun _ ht => by rw [← hf ht, ← ha ht]; exact h.good.2 _ ht⟩
  rw [h.center, h'.center_eq hy]

lemma shift (h : Ready A f) {y} (hy : hold A f y) {t} (ht : t ∈ T) :
    green (fun u => A (u + t)) (fun u => f (u + t)) = y t := by
  have m : MapsTo (fun u => u + t) T T := fun _ hu => addT hu ht
  have l : LiftsOn (fun u => u + t) T := .add .id (.const t)
  have h' : Ready (fun u => A (u + t)) (fun u => f (u + t)) :=
    ⟨h.liftsA.comp l m, h.liftsF.comp l m, fun _ hu => h.near _ (m hu)⟩
  have hy' : hold (fun u => A (u + t)) (fun u => f (u + t)) (fun u => y (u + t)) := by
    refine ⟨hy.1.comp l m, fun _ hu => ?_⟩
    exact ((hy.2 _ (m hu)).comp_k (g := fun u => u + t)
      (HasDifZ.id.add (.const t))).congr_value (by simp)
  simpa using h'.center_eq hy'

end Ready

namespace ReadyOn
variable {D R : Type} [Reps D R] {X : K → D → D} {A : D → Mat} {f : D → Vec} {W : Set D} {x : D}
variable (h : ReadyOn X A f W)
include h

lemma traj (hx : x ∈ W) : Ready (fun t => A (X t x)) (fun t => f (X t x)) := by
  have m : MapsTo (fun t => X t x) T W := fun _ ht => h.mapsTo _ ht hx
  have l : LiftsOn (fun t => X t x) T :=
    h.liftsX.comp (.pair .id (.const x)) fun _ ht => ⟨ht, hx⟩
  exact ⟨h.liftsA.comp l m, h.liftsF.comp l m, fun _ ht => h.near _ (m ht)⟩

variable [ElemTheory] [SolveTheory] [IntegrationTheory] [GenericTheory]

lemma has (hx : x ∈ W) :
    HasDifZ (fun t => glow X A f (X t x)) 0 1 (f x - A x *ᵥ glow X A f x) := by
  let y := sol (fun t => A (X t x)) (fun t => f (X t x))
  have r := h.traj hx
  have hy : hold (fun t => A (X t x)) (fun t => f (X t x)) y := r.good
  have e : EqOn y (fun t => glow X A f (X t x)) T := by
    intro t ht
    rw [← r.shift hy ht]
    exact ((h.traj (h.mapsTo _ ht hx)).congr
      (fun _ hu => congrArg A (h.add _ hu _ ht _ hx).symm)
      (fun _ hu => congrArg f (h.add _ hu _ ht _ hx).symm)).symm
  refine ((hy.2 0 zeroT).congr ?_).congr_value ?_
  · filter_upwards [mem_nhdsZ.mpr (nearT zeroT)] using e
  · simp only [e zeroT, h.zero x hx]

lemma lift : LiftsOn (glow X A f) W := by
  have m : MapsTo (fun q => X q.2 q.1) (W ×ˢ T) W := fun _ hq => h.mapsTo _ hq.2 hq.1
  have l : LiftsOn (fun q => X q.2 q.1) (W ×ˢ T) :=
    h.liftsX.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) fun _ hq => ⟨hq.2, hq.1⟩
  unfold glow
  exact liftGreen (A := fun x t => A (X t x)) (f := fun x t => f (X t x))
    (h.liftsA.comp l m) (h.liftsF.comp l m) fun _ hx => (h.traj hx).near

lemma arc [ArcTheory] {α : K → D} (p : ℝ) (hm : MapsTo α delta W)
    (hp : ∀ x ∈ W, Price p (f x))
    (ha : ∀ t ∈ T, Arc (fun x => A (X t (α x))))
    (hf : ∀ t ∈ T, Arc (fun x => f (X t (α x)))) :
    Arc (fun x => glow X A f (α x)) :=
  Approx.arc (A := fun x t => A (X t (α x))) (f := fun x t => f (X t (α x)))
    p (fun _ hx => h.traj (hm hx)) (fun _ hx _ ht => hp _ (h.mapsTo _ ht (hm hx))) ha hf

end ReadyOn
end

public theorem build [ElemTheory] [SolveTheory] [IntegrationTheory] [GenericTheory] [ArcTheory] :
    Theory where
  exists_hold h := ⟨_, h.good⟩
  eq_green h hy := (h.center_eq hy).symm
  price_green h hp := h.center.symm ▸ h.price hp zeroT
  bound_green h hc := h.center.symm ▸ h.bound hc zeroT
  lifts_green := liftGreen
  arc_green := Approx.arc
  green_congr ha hf h := h.congr ha hf
  green_shift h hy _ ht := h.shift hy ht
  green_add h h' := by
    rw [h.center, h'.center]
    exact (h.swap (h.liftsF.add h'.liftsF)).center_eq (h.good.add h'.good)
  green_smul h c := by
    rw [h.center]
    exact (h.swap (.smul (.const _) h.liftsF)).center_eq (h.good.smul c)
  ready_trajectory h hx := h.traj hx
  hasDifZ_glow h hx := h.has hx
  lifts_glow h := h.lift
  arc_glow p h hm hp ha hf := h.arc p hm hp ha hf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Glow.build

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Glow
