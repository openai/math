module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.PoseChart.OFocusChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Glimmer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Boosted estimates along the ruling

Proof for `PoseChart.Theory`. We work on a larger cell; to get drift
estimates from axis to panel points, it suffices to show
holomorphicity and bounds on the larger cell.

We use `Tuning` for all metric estimates affected by boost. The
determinant **cancels** the boost exactly, so its reciprocal can be
handled in terms of the original geometry.

This corresponds to using Penrose-boosted charts and Rosen calculation
in ADS bchirp; here with leaf geometry for the patch setup of breact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.PoseChart

set_option autoImplicit false

noncomputable section
open scoped Ultra.Auction

@[expose] public section

/-!
## Tuning a Rosen metric

Algebra for the boosted metric. If `H` is in Rosen form (ruling-row
conditions only), a boost followed by metric normalization can be
written very simply (`tune`). What remains are positive powers of the
boost multiplying some entries. This also works as a definition at
boost parameter zero and gives the Rosen model.

In particular this operation doesn't change the determinant, even at
zero. This follows by looking at which permutations can contribute.
-/

namespace Tuning
open ZoomCalc Wing Stave
open scoped Matrix

variable [Zoom]

/-! ## Boost diagonal -/

variable {β : K}

theorem transpose_boost (β) : (boost β)ᵀ = boost β :=
  Matrix.diagonal_transpose _

theorem det_boost (β) : (boost β).det = β ^ 4 := by
  rw [boost, Matrix.det_diagonal, Fin.prod_univ_four]
  change β ^ 2 * β * β * 1 = _
  ring

theorem boost_inv (hβ : β ≠ 0) : (boost β)⁻¹ = boost β⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [boost, boost, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change weights β i * weights β⁻¹ i = 1
  unfold weights
  split
  · rw [← mul_pow, mul_inv_cancel₀ hβ, one_pow]
  · split
    · rw [mul_one]
    · exact mul_inv_cancel₀ hβ

theorem boost_price' {h} (hβ : Price h β) {s} (hs : s ≤ 0) (hh : s ≤ 2 * h) :
    Price s (boost β) := by
  intro i j
  rw [boost, Matrix.diagonal_apply]
  split
  · rw [weights]
    split
    · zprice [hβ, hh]
    · split
      · exact Price.one.mono hs
      · exact hβ.mono (by aprice [hs, hh])
  · exact .zero

theorem boost_price (hβ : Price 0 β) : Price 0 (boost β) :=
  boost_price' hβ le_rfl (by simp)

theorem boost_inv_price {h} (hβ : Low h β) (hh : 0 ≤ h) :
    Price (-2 * h) (boost β)⁻¹ := by
  rw [boost_inv hβ.ne_zero]
  exact boost_price' hβ.inv (by aprice [hh]) (by aprice [])

/-! ## The normalized metric -/

def part (β : K) (i j : Fin 4) : K :=
  if i = 0 ∧ j ≠ 3 then β else 1

/-- The metric, boosted and renormalized. -/
def tune (β : K) (H : M4) : M4 :=
  Matrix.of fun i j => part β i j * part β j i * H i j

structure Rosen (H : M4) : Prop where
  row (i) : H 3 i = if i = 0 then -1 else 0
  col (i) : H i 3 = if i = 0 then -1 else 0

variable {H : M4}

theorem tune_row (β) (H) (i) : tune β H 3 i = H 3 i := by
  simp [tune, part]

theorem tune_col (β) (H) (i) : tune β H i 3 = H i 3 := by
  simp [tune, part]

theorem weights_row {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    weights β i = β * part β i j := by
  by_cases hiz : i = 0 <;> simp [weights, part, hiz, hi, hj, sq]

namespace Rosen

variable (h : Rosen H)
include h

theorem tune_is (β : K) : Rosen (tune β H) where
  row i := (tune_row _ _ _).trans (h.row i)
  col i := (tune_col _ _ _).trans (h.col i)

/-- Tune is the normalized boost. -/
theorem mul_eq (β : K) :
    boost β * H * boost β = (β ^ 2) • tune β H := by
  ext i j
  rw [boost, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i = 3
  · rw [hi, tune_row, h.row]
    split
    · subst j
      change 1 * _ * β ^ 2 = _
      ring
    · rw [mul_zero, zero_mul, mul_zero]
  by_cases hj : j = 3
  · rw [hj, tune_col, h.col]
    split
    · subst i
      exact mul_one _
    · rw [mul_zero, zero_mul, mul_zero]
  rw [tune, Matrix.of_apply, weights_row hi hj, weights_row hj hi]
  ring

theorem tune_eq (hβ : β ≠ 0) :
    (β ^ 2)⁻¹ • (boost β * H * boost β) = tune β H := by
  rw [h.mul_eq, inv_smul_smul₀ (pow_ne_zero _ hβ)]

theorem pull_frame {m F : M4} (he : H = Fᵀ * m * F) (hβ : β ≠ 0) :
    (β ^ 2)⁻¹ • ((F * boost β)ᵀ * m * (F * boost β)) = tune β H := by
  rw [Matrix.transpose_mul, transpose_boost, ← h.tune_eq hβ, he]
  simp only [mul_assoc]

theorem tune_det (β : K) : (tune β H).det = H.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl (fun σ _ => congrArg _ ?_)
  by_cases h0 : σ 3 = 0
  · by_cases h3 : σ 0 = 3
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hi : i = 3
      · rw [hi, tune_col]
      by_cases hj : σ i = 3
      · rw [hj, tune_row]
      have hsi : σ i ≠ 0 := fun he => hi (σ.injective (he.trans h0.symm))
      have hii : i ≠ 0 := by rintro rfl; exact hj h3
      simp [tune, part, hsi, hii]
    · obtain ⟨i, hi⟩ := σ.surjective 3
      have hi0 : i ≠ 0 := by rintro rfl; exact h3 hi
      trans 0
      · apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [hi, tune_row, h.row, ite_eq_right hi0]
      · symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [hi, h.row, ite_eq_right hi0]
  · trans 0
    · apply Finset.prod_eq_zero (Finset.mem_univ 3)
      rw [tune_col, h.col, ite_eq_right h0]
    · symm
      apply Finset.prod_eq_zero (Finset.mem_univ 3)
      rw [h.col, ite_eq_right h0]

end Rosen

theorem model_eq (c : PoseChart) (g : K4 → M4) (y) :
    c.model g y = tune 0 (c.metric g y) := by
  ext i j
  rw [tune, Matrix.of_apply, part, part, model, Matrix.of_apply]
  by_cases hi : i = 0 ∧ j ≠ 3
  · rw [ite_eq_left hi, ite_eq_left (Or.inl hi), zero_mul, zero_mul]
  rw [ite_eq_right hi, one_mul]
  split
  next h => rw [ite_eq_left (h.resolve_left hi).symm, zero_mul]
  next h => rw [ite_eq_right (fun e => h (Or.inr e.symm)), one_mul]

/-- The tuning as a linear map. -/
def tuneLin (β : K) : M4 →ₗ[K] M4 where
  toFun := tune β
  map_add' _ _ := Matrix.ext fun _ _ => mul_add ..
  map_smul' c X := by
    simp only [RingHom.id_apply]
    ext i j
    exact mul_left_comm ..

theorem part_price (hβ : Price 0 β) (i j) : Price 0 (part β i j) := by
  unfold part
  split
  · exact hβ
  · exact Price.one

theorem tune_price {p} (hβ : Price 0 β) (h : Price p H) :
    Price p (tune β H) := by
  intro i j
  rw [tune, Matrix.of_apply]
  zprice [part_price hβ i j, part_price hβ j i, h.entry i j]

theorem near {p s} (hs : 0 ≤ s) (hβ : Price s β) (h : Price p H) :
    Price (s + p) (tune β H - tune 0 H) := by
  intro i j
  rw [Matrix.sub_apply, tune, Matrix.of_apply, tune, Matrix.of_apply, ← sub_mul]
  refine Price.mul ?_ (h.entry i j)
  have diff (i j) : Price s (part β i j - part 0 i j) := by
    unfold part
    split
    · rwa [sub_zero]
    · rw [sub_self]; exact Price.zero
  rw [← sub_add_sub_cancel _ (part β i j * part 0 j i), ← mul_sub, ← sub_mul]
  zprice [diff i j, diff j i, part_price (hβ.mono hs) i j, part_price Price.zero j i]

/-! ## With prices on geometric data -/

/-- Frame situation for tuning the metric. `m` is the metric at the point,
`F` is a Rosen frame, `H` the metric in the frame. -/
structure Here (b : ℝ) (m F H : M4) : Prop extends Rosen H where
  nonneg : 0 ≤ b
  pm : Price (-b) m
  det : Low b m.det
  pF : Price (-(3 * b)) F
  detF : Low (2 * b) F.det
  eqn : H = Fᵀ * m * F

namespace Here

variable {b : ℝ} {m F : M4} (d : Here b m F H)
include d

theorem price : Price (-(7 * b)) H := by
  rw [d.eqn]
  zprice [d.pF, d.pm]

theorem low : Low (5 * b) H.det := by
  rw [d.eqn, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  zprice [d.detF, d.det]

theorem low_tune (β : K) : Low (5 * b) (tune β H).det :=
  (d.toRosen.tune_det β).symm ▸ d.low

theorem price_tune (hβ : Price 0 β) : Price (-(7 * b)) (tune β H) :=
  tune_price hβ d.price

theorem inv_tune (hβ : Price 0 β) : Price (-(26 * b)) (tune β H)⁻¹ := by
  have hh := (d.price_tune hβ).matrix_invZ (d.low_tune β)
  rw [Fintype.card_fin] at hh
  exact hh.mono (by aprice [])

theorem inv_det_tune (β : K) :
    (tune β H).det⁻¹ = F⁻¹.det * m⁻¹.det * F⁻¹.det := by
  rw [d.toRosen.tune_det, d.eqn, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_inv]

end Here

theorem of_pose {f : Wing K} {g : K4 → M4} {r : Gear}
    {z a} (r0 : 0 ≤ r.b) (hg : Nominal r g) (p : f.Posed r g z a) :
    Here r.b (g (f.hit z a)) (f.frame 0 z a) (f.metric g 0 z a) where
  nonneg := r0
  pm := hg.price _
  det := hg.det_low _
  pF := p.frame
  detF := p.frame_low
  eqn := rfl
  row := p.rosen
  col i := by
    have hs : (f.metric g 0 z a).IsSymm := by
      dsimp only [Wing.metric, Matrix.IsSymm]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (hg.symm _).eq, mul_assoc]
    rw [hs.apply 3 i, p.rosen]

end Tuning

end

/-!
## Rising to pose coordinates

Solve for transverse launch using unboosted Rosen coordinates on the
same leaf. In particular, this identifies the Jacobian in terms of the
given frame.

We use a bigger panel for estimates. It can go quite far into negative
prices: for price `h` of the boost, we can afford coordinates of price
`-5h/8`, as the boost reduces any transverse displacement by at least one
power. A benefit for checking drift conditions will be that they follow
from ordinary bounds and holomorphicity on the bigger panel.
-/

section
namespace Mechanics
open DSL Wing Stave ZoomCalc
open scoped Matrix

variable [Zoom]

@[expose] public section

/-! ## Rose differential -/

/-- Identify vector with launch and ruling components. -/
def pack : K4 →ₗ[K] Coord K where
  toFun v := (trans v, v 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pack_single (i) : pack (Pi.single i 1) = unit i := by
  ext j
  · exact Pi.single_apply ..
  · exact Pi.single_apply ..

section Rose

variable {r : Gear} {f : Wing K} {e : Bool} {clk : K} {l : Launch K}
variable (rose : f.Rose r e clk l)

/-- Position in Rosen coordinates. -/
def pos (a : Coord K) : K4 :=
  f.hit (f.leaf e clk (rose.read a.1)) (rose.read a.1, a.2)

theorem pos_holAt {a : Coord K} (ha : a.1 ∈ disc (20 * r.pitch) (f.rise e clk l)) :
    HolAt (pos rose) a :=
  (rose.pos_hol a.2).atZ (.prod ⟨_, disc_subset ha⟩ ⟨_, disc_subset mem_disc_self⟩)

/-- Matrix of a linear map by columns. -/
theorem matrix_columns (L : K4 →ₗ[K] K4) (M : M4)
    (h : ∀ i j, L (Pi.single j 1) i = M i j) (v : K4) :
    L v = M *ᵥ v := by
  have hv : ∑ j, v j • (Pi.single j 1 : K4) = v := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  funext i
  conv_lhs => rw [← hv, map_sum, Finset.sum_apply]
  change _ = ∑ j, M i j * v j
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, h, smul_eq_mul, mul_comm]

theorem dif_pos [ArcTheory] {a : Coord K}
    (ha : a.1 ∈ disc (20 * r.pitch) (f.rise e clk l)) (v : K4) :
    difZ (pos rose) a (pack v) =
      f.frame 0 (f.leaf e clk (rose.read a.1)) (rose.read a.1, a.2) *ᵥ v :=
  matrix_columns ((pos_holAt rose ha).difZLinear.comp pack) _ (fun i j => by
    rw [LinearMap.comp_apply, pack_single]
    exact rose.frame ha i j) v

end Rose

end

/-! ## Setup -/

structure Ready (c : PoseChart) (g : K4 → M4) (r : Gear) (h : ℝ) : Prop where
  rich : c.f.Rich r g
  band : c.z ∈ r.band (-9 / 10) (9 / 10)
  light : ∃ t, c.Lit t
  boost : ExactPrice h c.β
  sep : 10 ^ 6 * r.pitch ≤ h

/-- Use the bigger panel to control drift by Schwarz. -/
def wide (h : ℝ) := 5 * h / 2

theorem panel_disc (h : ℝ) : panel h = disc (-h / 4) 0 :=
  Set.ext fun _ => by simp only [mem_disc, sub_zero]; rfl

variable {c : PoseChart} {g : K4 → M4} {r : Gear} {h : ℝ}

namespace Ready
variable (b : Ready c g r h)
include b

theorem valid : r.Valid := b.rich.valid

theorem zero_le : 0 ≤ r.b := Glimmer.nonneg b.valid

theorem pitch_pos : 0 < r.pitch := by aprice [b.zero_le, b.valid.lt_pitch]

theorem positive : 0 < h := by aprice [b.pitch_pos, b.sep]

theorem widen : panel h ⊆ panel (wide h) := by
  rw [panel_disc, panel_disc]
  exact disc_anti (by unfold wide; aprice [b.positive])

theorem clearance :
    disc r.offset c.z ⊆ r.window :=
  Glimmer.band_disc b.valid b.band
    ⟨1 / 20, by norm_num, by rw [map_div₀, map_one, map_ofNat]; norm_num⟩
    ⟨1 / 20, by norm_num, by rw [map_div₀, map_one, map_ofNat]; norm_num⟩

end Ready

/-! ## Target coordinates -/

section
variable (c)

/-- Clock giving the desired leaf. -/
def clk : K := c.z - c.f.theta c.l

def origin : Launch K := c.f.rise false (clk c) c.l

def target (ζ : Launch K) : Launch K :=
  fun i => origin c i + weights c.β i.castSucc * ζ i

theorem wing_leaf (l) : c.f.leaf false (clk c) l = c.leaf l := by
  rw [Wing.leaf, clk, sign, PoseChart.leaf]
  ring

theorem leaf_center : c.f.leaf false (clk c) c.l = c.z :=
  (wing_leaf c _).trans c.leaf_self

theorem root_iff (ζ l) : c.Root ζ l ↔ c.f.rise false (clk c) l = target c ζ := by
  have head : c.f.rise false (clk c) l 0 = target c ζ 0 ↔
      c.f.u (c.leaf l) l = c.f.u c.z c.l + c.β ^ 2 * ζ 0 := by
    simp only [rise, target, origin, ↓reduceIte]
    rw [leaf_center, wing_leaf]; rfl
  have tail (i : Fin 2) : c.f.rise false (clk c) l i.succ = target c ζ i.succ ↔
      l i.succ = c.l i.succ + c.β * ζ i.succ := by fin_cases i <;> rfl
  exact ⟨fun hl => funext (Fin.cases (head.mpr hl.1) (fun i => (tail i).mpr (hl.2 i))),
    fun e => ⟨head.mp (congrFun e 0), fun i => (tail i).mp (congrFun e i.succ)⟩⟩

/-- Coordinates in unboosted rose. -/
def point (y : K4) : Coord K := (target c (trans y), y 3)

theorem point_def :
    point c = fun y => (origin c, 0) + pack (boost c.β *ᵥ y) := by
  funext y
  apply Prod.ext
  · funext i
    change origin c i + _ = origin c i + (boost c.β *ᵥ y) i.castSucc
    rw [boost, Matrix.mulVec_diagonal]; rfl
  · change y 3 = 0 + (boost c.β *ᵥ y) 3
    rw [boost, Matrix.mulVec_diagonal, zero_add]
    exact (one_mul _).symm

theorem point_dif (y v) :
    HasDifZ (point c) y v (pack (boost c.β *ᵥ v)) := by
  rw [point_def]
  have hd := ((HasDifZ.id (x := y) (v := v)).linear (boost c.β).mulVecLin).linear pack
  have hd' := (HasDifZ.const (origin c, (0 : K))).add hd
  rw [zero_add] at hd'
  exact hd'

theorem target_arc {ζ : K → Launch K} (hζ : Arc ζ) :
    Arc (fun t => target c (ζ t)) :=
  fun i => Arc.add (.const _) (Arc.mul (.const _) (hζ.apply i))

end

/-! ## Solving -/

namespace Ready
variable (b : Ready c g r h)
include b

def rose (b : Ready c g r h) : c.f.Rose r false (clk c) c.l :=
  Classical.choice (b.rich.rose b.light.choose_spec
    (by rw [leaf_center]; exact b.clearance mem_disc_self))

theorem weight (i : Fin 3) : Price h (weights c.β i.castSucc) := by
  have sq : Price h (c.β ^ 2) := by zprice [b.boost.price, b.positive]
  fin_cases i
  · exact sq
  · exact b.boost.price
  · exact b.boost.price

variable {ζ : Launch K}

theorem target_price {p} (hp : Price p ζ) :
    Price (h + p) (target c ζ - origin c) := fun i => by
  rw [Pi.sub_apply, target, add_sub_cancel_left]
  exact (b.weight i).mul (hp.apply i)

theorem target_mem (hζ : ζ ∈ panel (wide h)) :
    target c ζ ∈ disc (20 * r.pitch) (origin c) :=
  (b.target_price (High.price hζ)).high
    (by unfold wide; aprice [b.pitch_pos, b.sep])

theorem read_price {p} (hζ : ζ ∈ panel (wide h)) (hp : Price p ζ) :
    Price (h + p - 2 * r.b) (b.rose.read (target c ζ) - c.l) := by
  have hp' := b.rose.lip (b.target_mem hζ) mem_disc_self (b.target_price hp)
  rwa [b.rose.center] at hp'

theorem L_read (hζ : ζ ∈ panel (wide h)) :
    c.Root ζ (c.L ζ) ∧ c.L ζ = b.rose.read (target c ζ) := by
  let p := h + (-wide h / 4) - 2 * r.b
  have hp : Price p (b.rose.read (target c ζ) - c.l) :=
    b.read_price hζ (High.price hζ)
  have hp' : 21 * r.pitch < p := by
    unfold p wide
    aprice [b.zero_le, b.valid.lt_pitch, b.sep]
  have uniq {l} (hr : c.Root ζ l) (hl : Price p (l - c.l)) :
      l = b.rose.read (target c ζ) := by
    rw [← (root_iff c _ _).mp hr]
    exact (b.rose.read_rise (hl.high hp')).symm
  have hr : c.Root ζ (b.rose.read (target c ζ)) :=
    (root_iff c _ _).mpr (b.rose.rise_read (b.target_mem hζ))
  have hb : c.Best ζ (c.L ζ) := by
    apply c.best_L
    refine ⟨_, hr, fun l hl q hq => ?_⟩
    rcases le_total p q with hi | hi
    · rwa [← uniq hl (hq.mono hi)]
    · exact hp.mono hi
  exact ⟨hb.1, uniq hb.1 (hb.2 _ hr p hp)⟩

theorem root (hζ : ζ ∈ panel (wide h)) : c.Root ζ (c.L ζ) := (b.L_read hζ).1

theorem L_hol : Hol c.L (panel (wide h)) := by
  have hr : Hol (fun ζ => b.rose.read (target c ζ)) (panel (wide h)) :=
    fun _ hζ hm => b.rose.hol (target_arc c hζ) (fun _ ht => b.target_mem (hm ht))
  exact hr.congr (fun _ hζ => (b.L_read hζ).2.symm)

theorem L_lifts [ArcTheory] : LiftsOn c.L (panel (wide h)) := by
  have hol := b.L_hol
  rw [panel_disc] at hol ⊢
  exact hol.lifts_disc

theorem L_price {p} (hζ : ζ ∈ panel (wide h)) (hp : Price p ζ) :
    Price (h + p - 2 * r.b) (c.L ζ - c.l) := by
  rw [(b.L_read hζ).2]
  exact b.read_price hζ hp

theorem L_quarter (hζ : ζ ∈ panel (wide h)) : Price (h / 4) (c.L ζ - c.l) :=
  (b.L_price hζ (High.price hζ)).mono
    (by unfold wide; aprice [b.zero_le, b.valid.lt_pitch, b.sep])

theorem L_near (hζ : ζ ∈ panel h) : Price (h / 2) (c.L ζ - c.l) :=
  (b.L_price (b.widen hζ) (High.price hζ)).mono
    (by aprice [b.zero_le, b.valid.lt_pitch, b.sep])

theorem L_disc (hζ : ζ ∈ panel (wide h)) : c.L ζ ∈ disc r.b c.l :=
  (b.L_quarter hζ).high (by aprice [b.zero_le, b.valid.lt_pitch, b.sep])

theorem offset_hol : Hol c.offset (panel (wide h)) :=
  Hol.add (.const _) (((b.rich.smooth.theta.hol _).comp b.L_hol
    (fun _ => b.L_disc)).sub (.const _))

theorem offset_lifts [ArcTheory] : LiftsOn c.offset (panel (wide h)) := by
  have hol := b.offset_hol
  rw [panel_disc] at hol ⊢
  exact hol.lifts_disc

theorem drift {p} (hζ : ζ ∈ panel (wide h)) (hp : Price p ζ) :
    Motion r c.f (c.l, b.light.choose) c.f (c.L ζ, b.light.choose) (h + p - 2 * r.b) := by
  apply b.rich.motion b.light.choose_spec
  · rw [disc_prod]
    exact ⟨b.L_disc hζ, mem_disc_self⟩
  · rw [Prod.mk_sub_mk, sub_self]
    exact (b.L_price hζ hp).pair .zero

theorem offset_price {p} (hζ : ζ ∈ panel (wide h)) (hp : Price p ζ) :
    Price (h + p - 2 * r.b - r.pitch - r.b) (c.offset ζ - c.z) := by
  rw [offset, PoseChart.leaf, add_sub_cancel_left]
  exact (b.drift hζ hp).theta

theorem offset_disc (hζ : ζ ∈ panel (wide h)) : c.offset ζ ∈ disc r.offset c.z :=
  (b.offset_price hζ (High.price hζ)).high (by
    unfold wide; aprice [b.valid.offset_le, b.zero_le, b.valid.lt_pitch, b.sep])

theorem offset_near (hζ : ζ ∈ panel h) : Price (h / 2) (c.offset ζ - c.z) :=
  (b.offset_price (b.widen hζ) (High.price hζ)).mono
    (by aprice [b.zero_le, b.valid.lt_pitch, b.sep])

theorem offset_window (hζ : ζ ∈ panel (wide h)) : c.offset ζ ∈ r.window :=
  b.clearance (b.offset_disc hζ)

theorem mask_eq (ratio) (hζ : ζ ∈ panel (wide h)) :
    c.mask ratio ζ = ratio * (c.f.u c.z c.l + c.β ^ 2 * ζ 0) + c.f.fine (c.L ζ) := by
  rw [PoseChart.mask, Wing.mask, offset, (b.root hζ).1]

theorem mask_hol (ratio) : Hol (c.mask ratio) (panel (wide h)) :=
  (Hol.add (.mul (.const _) (.add (.const _) (.mul (.const _) (Hol.id.apply _))))
    ((b.rich.smooth.fine.hol _).comp b.L_hol (fun _ => b.L_disc))).congr
    (fun _ hζ => (b.mask_eq ratio hζ).symm)

theorem mask_shift (ratio) (hζ : ζ ∈ panel h) : Price (h / 2)
    (c.mask ratio ζ - c.mask ratio 0 - ratio * c.β ^ 2 * ζ 0) := by
  rw [b.mask_eq ratio (b.widen hζ), PoseChart.mask, Wing.mask, offset_zero, L_zero]
  convert (b.drift (b.widen hζ) (High.price hζ)).fine.mono
    (show h / 2 ≤ _ by aprice [b.zero_le, b.valid.lt_pitch, b.sep]) using 1
  ring

/-! ## Jacobian -/

variable {y : K4}

theorem hit_eq (hy : trans y ∈ panel (wide h)) : c.hit y = pos b.rose (point c y) := by
  rw [pos, wing_leaf]
  change c.f.hit (c.leaf (c.L _)) (c.L _, _) = _
  rw [(b.L_read hy).2]; rfl

theorem frame_eq (hy : trans y ∈ panel (wide h)) :
    c.frame y =
      c.f.frame 0
        (c.f.leaf false (clk c) (b.rose.read (point c y).1))
        (b.rose.read (point c y).1, (point c y).2) := by
  rw [wing_leaf]
  change c.f.frame 0 (c.leaf (c.L _)) (c.L _, _) = _
  rw [(b.L_read hy).2]; rfl

omit b in
theorem panel_eventually {p} (hy : trans y ∈ panel p) :
    ∀ᶠ x in nhdsZ y, trans x ∈ panel p := by
  rw [panel_disc] at hy ⊢
  filter_upwards [disc_mem_nhdsZ (-p / 4)] with x hx
  obtain ⟨q, hq, hd⟩ := mem_disc.mp hx
  exact disc_subset hy ⟨q, hq, fun i => hd.apply i.castSucc⟩

theorem dif_hit [ArcTheory] (hy : trans y ∈ panel (wide h)) (v) :
    difZ c.hit y v = c.jac y *ᵥ v := by
  have hp : (point c y).1 ∈ disc (20 * r.pitch) (origin c) := b.target_mem hy
  have hd := (point_dif c y v).comp (pos_holAt b.rose hp)
  have eq : (fun x => pos b.rose (point c x)) =ᶠ[nhdsZ y] c.hit :=
    (panel_eventually hy).mono (fun _ hx => (b.hit_eq hx).symm)
  rw [(hd.congr eq).difZ, dif_pos b.rose hp, Matrix.mulVec_mulVec, jac, b.frame_eq hy]

/-! ## On bigger strips -/

theorem fee_le : fee r ≤ h / 16 := by
  unfold fee; aprice [b.zero_le, b.valid.lt_pitch, b.sep]

theorem strip_sub {s t} (ht : c.Lit t) : strip r s t ⊆ c.cell s := by
  intro y hy
  refine ⟨hy.1, b.rich.lit_disc ht ?_⟩
  rw [disc_prod]
  exact ⟨mem_disc_self, disc_anti (by unfold fee; aprice [b.zero_le]) hy.2⟩

theorem cell_sub : c.cell h ⊆ c.cell (wide h) :=
  fun _ hy => ⟨b.widen hy.1, hy.2⟩

theorem a_mem {t} (hy : y ∈ strip r (wide h) t) :
    c.a y ∈ disc (200 * r.b) (c.l, t) := by
  rw [disc_prod]
  exact ⟨(b.L_quarter hy.1).high (by aprice [b.zero_le, b.valid.lt_pitch, b.sep]),
    disc_anti (by unfold fee; aprice [b.zero_le]) hy.2⟩

theorem bright (hy : y ∈ c.cell (wide h)) : c.f.Lit (c.a y) := by
  apply b.rich.lit_disc hy.2
  rw [disc_prod]
  exact ⟨b.L_disc hy.1, mem_disc_self⟩

theorem posed (hy : y ∈ c.cell (wide h)) : c.f.Posed r g (c.Z y) (c.a y) :=
  b.rich.posed (Glimmer.window_sub b.valid (b.offset_window hy.1)) (b.bright hy)

theorem hit_mem {t} (ht : c.Lit t) (hy : y ∈ strip r (wide h) t) :
    c.hit y ∈ disc (100 * r.b) (c.f.chart.pos (c.l, t)) := by
  have hpos : High (100 * r.b) (c.f.chart.pos (c.a y) - c.f.chart.pos (c.l, t)) := by
    have hd := mem_disc.mp (b.a_mem hy)
    have hd' := hd.mono (show r.b ≤ _ by aprice [b.zero_le])
    obtain ⟨p, hp, hp'⟩ := hd
    exact (b.rich.motion ht hd' hp').pos.high (by aprice [b.zero_le, hp])
  have hs : High (100 * r.b) (c.hit y - c.f.chart.pos (c.a y)) :=
    (b.posed (b.strip_sub ht hy)).hit_small.high (by aprice [b.zero_le, b.valid.lt_pitch])
  exact hs.sub_trans hpos

section
variable [ArcTheory]

theorem shot : c.Smooth r (wide h) (fun y => (c.Z y, c.a y)) where
  lifts := by
    have hl : LiftsOn trans (c.cell (wide h)) :=
      .pi fun i => LiftsOn.id.apply i.castSucc
    exact (b.offset_lifts.comp hl (fun _ hy => hy.1)).pair
      ((b.L_lifts.comp hl (fun _ hy => hy.1)).pair (LiftsOn.id.apply 3))
  hol {t} _ := by
    have hh : Hol trans (strip r (wide h) t) :=
      fun _ hu _ i => hu.apply i.castSucc
    exact (b.offset_hol.comp hh (fun _ hy => hy.1)).pair
      ((b.L_hol.comp hh (fun _ hy => hy.1)).pair (Hol.id.apply 3))

end

theorem strip_smooth [ArcTheory] {A R : Type} [Arcs A] [Reps A R]
    {f : K × Coord K → A} (hf : Strip r f) :
    c.Smooth r (wide h) (fun y => f (c.Z y, c.a y)) where
  lifts := b.shot.lifts.post hf.lifts
  hol {t} ht :=
    (hf.hol c.z (c.l, t)).comp (b.shot.hol ht)
      (fun _ hy => ⟨b.offset_disc hy.1,
        disc_anti (by aprice [b.zero_le]) (b.a_mem hy)⟩)

theorem hit [ArcTheory] : c.Smooth r (wide h) c.hit :=
  b.strip_smooth b.rich.smooth.hit

theorem narrow {A R : Type} [Arcs A] [Reps A R]
    {f : K4 → A} (hf : c.Smooth r (wide h) f) :
    c.Smooth r h f where
  lifts := hf.lifts.mono b.cell_sub
  hol ht := (hf.hol ht).mono (fun _ hy => ⟨b.widen hy.1, hy.2⟩)

/-! ## Schwarz estimate for drift -/

omit b in
theorem line_mem (hy : trans y ∈ panel h) {s : K}
    (hs : s ∈ disc (-3 * h / 8) 0) :
    axis (y 3) + s • (y - axis (y 3)) ∈ strip r (wide h) (y 3) := by
  have e : trans (axis (y 3) + s • (y - axis (y 3))) =
      trans (axis (y 3)) + s • (trans y - trans (axis (y 3))) := rfl
  constructor
  · rw [e, trans_axis, zero_add, sub_zero]
    rw [mem_disc, sub_zero] at hs
    exact (hs.smul hy).mono (by unfold wide; aprice [])
  · simp [axis_end]

variable [ArcTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem schwarz {f : K4 → A} (hy : trans y ∈ panel h)
    (hf : Hol f (strip r (wide h) (y 3)))
    (hp : ∀ x ∈ strip r (wide h) (y 3), Price (-fee r) (f x)) :
    Price (h / 4) (f y - f (axis (y 3))) := by
  let F := fun s : K => f (axis (y 3) + s • (y - axis (y 3)))
  have hh : Hol F (disc (-3 * h / 8) 0) :=
    hf.comp (.add (.const _) (Hol.id.smul (.const _))) (fun _ => line_mem hy)
  have p : Price 0 ((1 : K) - 0) := by rw [sub_zero]; exact Price.one
  have hm : (1 : K) ∈ disc (-3 * h / 8) 0 := p.high (by aprice [b.positive])
  have ha := hh.price_sub_disc (fun _ hs => hp _ (line_mem hy hs)) hm mem_disc_self p
  simp only [F, one_smul, zero_smul, add_sub_cancel, add_zero] at ha
  exact ha.mono (by aprice [b.fee_le, b.positive])

theorem light_of {R : Type} [Reps A R]
    {f : K4 → A}
    (hf : c.Smooth r (wide h) f)
    (hp : ∀ x ∈ c.cell (wide h), Price (-fee r) (f x)) :
    c.Light r h f where
  toSmooth := b.narrow hf
  price hy := hp _ (b.cell_sub hy)
  drift hy := b.schwarz hy.1 (hf.hol hy.2) (fun _ hx => hp _ (b.strip_sub hy.2 hx))

theorem hit_near (hy : y ∈ c.cell h) :
    Price (h / 4) (c.hit y - c.hit (axis (y 3))) := by
  rw [← sub_sub_sub_cancel_right _ _ (c.f.chart.pos (c.l, y 3))]
  exact b.schwarz hy.1 ((b.hit.hol hy.2).sub (.const _)) (fun _ hx =>
    (mem_disc.mp (b.hit_mem hy.2 hx)).price.mono (by unfold fee; aprice [b.zero_le]))

end Ready
end Mechanics
end

section
namespace Mechanics.Ready
open DSL Wing Stave ZoomCalc Tuning
open scoped Matrix

variable [Zoom]
variable {c : PoseChart} {g : K4 → M4} {r : Gear} {h : ℝ}

theorem jac_det (c : PoseChart) (y) :
    (c.jac y).det = c.β ^ 4 * (c.frame y).det := by
  rw [jac, Matrix.det_mul, det_boost, mul_comm]

variable (b : Ready c g r h)
include b

theorem boost_price : Price 0 c.β := b.boost.price.mono b.positive.le

theorem ne : c.β ≠ 0 := b.boost.low.ne_zero

theorem here {y} (hy : y ∈ c.cell (wide h)) :
    Here r.b (g (c.hit y)) (c.frame y) (c.metric g y) :=
  Tuning.of_pose b.zero_le b.rich.nominal (b.posed hy)

theorem pulled_eq {y} (hy : y ∈ c.cell (wide h)) :
    c.pulled g y = tune c.β (c.metric g y) :=
  (b.here hy).toRosen.pull_frame (b.here hy).eqn b.ne

theorem rosen {y} (hy : y ∈ c.cell (wide h)) : Rosen (c.pulled g y) := by
  rw [b.pulled_eq hy]
  exact (b.here hy).toRosen.tune_is _

theorem near {y} (hy : y ∈ c.cell (wide h)) :
    Price (h / 2) (c.pulled g y - c.model g y) := by
  rw [b.pulled_eq hy, model_eq]
  exact (Tuning.near b.positive.le b.boost.price (b.here hy).price).mono
    (by aprice [b.zero_le, b.valid.lt_pitch, b.sep])

theorem density_eq (y) :
    c.density g y = (c.frame y).det * volume (g (c.hit y)) := by
  rw [density, jac_det, inv_mul_cancel_left₀ (pow_ne_zero _ b.ne)]

theorem vol_low (x) : Low (r.b / 2) (volume (g x)) :=
  (b.rich.nominal.det_low _).neg.sqrt (neg_nonneg.mpr (b.rich.nominal.det_neg x).le)

theorem density_low {y} (hy : y ∈ c.cell (wide h)) : Low (fee r) (c.density g y) := by
  rw [b.density_eq y]
  exact ((b.here hy).detF.mul (b.vol_low _)).mono (by unfold fee; aprice [b.zero_le])

theorem density_price {y} (hy : y ∈ c.cell (wide h)) : Price (-fee r) (c.density g y) := by
  rw [b.density_eq y]
  exact ((b.here hy).pF.detZ.mul (b.here hy).pm.detZ.neg.sqrt).mono
    (by rw [Fintype.card_fin]; unfold fee; aprice [b.zero_le])

theorem anchor {t y} (hy : y ∈ strip r (wide h) t) :
    (c.Z y, c.a y) ∈ disc r.offset c.z ×ˢ disc (100 * r.b) (c.l, t) :=
  ⟨b.offset_disc hy.1, disc_anti (by aprice [b.zero_le]) (b.a_mem hy)⟩

theorem jac_inv_price {y} (hy : y ∈ c.cell (wide h)) :
    Price (-2 * h - fee r) (c.jac y)⁻¹ := by
  rw [jac, Matrix.mul_inv_rev]
  exact ((boost_inv_price b.boost.low b.positive.le).matMul (b.posed hy).frame_inv).mono
    (by unfold fee; aprice [b.zero_le])

variable [ArcTheory]

/-! ## Unboosted data on the larger cell -/

theorem pose_hol {t} (ht : c.Lit t) :
    PoseHol (fun _ => c.f) (fun _ => g) c.Z c.a (strip r (wide h) t) := by
  have p := b.rich.posed_hol (b.clearance mem_disc_self) ht
  have h := b.shot.hol ht
  have m := fun ⦃y⦄ => b.anchor (t := t) (y := y)
  exact {
    jac_inv := (p.jac_inv.comp h m : _)
    adapt_inv := (p.adapt_inv.comp h m : _)
    frame := (p.frame.comp h m : _)
    frame_inv := (p.frame_inv.comp h m : _)
    metric := (p.metric.comp h m : _)
    screen := (p.screen.comp h m : _)
    screen_inv := (p.screen_inv.comp h m : _)
    area := (p.area.comp h m : _)
    area_inv := (p.area_inv.comp h m : _)
  }

theorem frame_smooth : c.Smooth r (wide h) c.frame where
  lifts :=
    (Glimmer.lifts_frame (F := fun _ => c.f) (G := fun _ => g) (Z := c.Z) (Y := c.a)
      (fun _ => b.posed) (b.strip_smooth b.rich.smooth.jac).lifts
      (b.strip_smooth b.rich.smooth.adapt).lifts : _)
  hol ht := (b.pose_hol ht).frame

theorem frame_inv_smooth : c.Smooth r (wide h) (fun y => (c.frame y)⁻¹) where
  lifts := Glimmer.lifts_inv b.frame_smooth.lifts (fun _ hy => (b.here hy).detF.ne_zero)
  hol ht := (b.pose_hol ht).frame_inv

theorem pull_smooth {A R : Type} [Reps A R] [Arcs A] {f : K4 → A}
    (hf : ∀ x, Hol f (disc (100 * r.b) x)) (hl : Lifts f) :
    c.Smooth r (wide h) (fun y => f (c.hit y)) where
  lifts := b.hit.lifts.post hl
  hol ht := (hf _).comp (b.hit.hol ht) (fun _ => b.hit_mem ht)

theorem metric_smooth : c.Smooth r (wide h) (c.metric g) where
  lifts := by
    have hF : LiftsOn (fun y => (c.frame y)ᵀ) (c.cell (wide h)) :=
      .matrix fun i j => b.frame_smooth.lifts.entry j i
    exact ((hF.matMul (b.hit.lifts.post b.rich.metric_reg.lifts)).matMul b.frame_smooth.lifts : _)
  hol ht := (b.pose_hol ht).metric

theorem screen_smooth : c.Smooth r (wide h) (c.screen g) where
  lifts := .matrix fun i j => b.metric_smooth.lifts.entry (ys i) (ys j)
  hol ht := (b.pose_hol ht).screen

theorem screen_inv_smooth : c.Smooth r (wide h) (fun y => (c.screen g y)⁻¹) where
  lifts := Glimmer.lifts_inv b.screen_smooth.lifts
    (fun _ hy => (b.posed hy).det_screen_pos.ne')
  hol ht := (b.pose_hol ht).screen_inv

theorem quarter_smooth : c.Smooth r (wide h) (c.quarter g) where
  lifts := ((Glimmer.lifts_det b.screen_smooth.lifts).sqrt.sqrt : _)
  hol ht := (b.pose_hol ht).area

theorem quarter_inv_smooth : c.Smooth r (wide h) (fun y => (c.quarter g y)⁻¹) where
  lifts := b.quarter_smooth.lifts.inv (fun _ hy => (b.posed hy).area_pos.ne')
  hol ht := (b.pose_hol ht).area_inv

theorem jac_smooth : c.Smooth r (wide h) c.jac where
  lifts := b.frame_smooth.lifts.matMul (.const _)
  hol ht := (b.frame_smooth.hol ht).matMulZ (.const _)

theorem jac_inv_smooth : c.Smooth r (wide h) (fun y => (c.jac y)⁻¹) := by
  simp only [jac, Matrix.mul_inv_rev]
  exact {
    lifts := .matMul (.const _) b.frame_inv_smooth.lifts
    hol ht := .matMulZ (.const _) (b.frame_inv_smooth.hol ht)
  }

/-! ## Tuning -/

theorem gi_smooth : c.Smooth r (wide h) (fun y => (g (c.hit y))⁻¹) :=
  b.pull_smooth (f := fun x => (g x)⁻¹)
    (fun x => (b.rich.metric_inv_reg.hol x).mono (disc_anti (by aprice [b.zero_le])))
    b.rich.metric_inv_reg.lifts

theorem tuned_smooth (β : K) :
    c.Smooth r (wide h) (fun y => tune β (c.metric g y)) where
  lifts := (b.metric_smooth.lifts.linear (tuneLin β) : _)
  hol ht := ((b.metric_smooth.hol ht).linear (tuneLin β) : _)

theorem tuned_inv_smooth (β : K) :
    c.Smooth r (wide h) (fun y => (tune β (c.metric g y))⁻¹) where
  lifts := Glimmer.lifts_inv (b.tuned_smooth β).lifts
    (fun _ hy => ((b.here hy).low_tune β).ne_zero)
  hol ht :=
    ((b.tuned_smooth β).hol ht).matrix_inv_of_holZ
      (let hf := (b.frame_inv_smooth.hol ht).detZ
       ((hf.mul (b.gi_smooth.hol ht).detZ).mul hf).congr
         (fun _ hy => ((b.here (b.strip_sub ht hy)).inv_det_tune β).symm))

omit [ArcTheory] in
theorem smooth_congr {A R : Type} [Reps A R] [Arcs A] {f f' : K4 → A}
    (hf : c.Smooth r (wide h) f) (he : Set.EqOn f f' (c.cell (wide h))) :
    c.Smooth r (wide h) f' where
  lifts := hf.lifts.congr he
  hol ht := (hf.hol ht).congr (he.mono (b.strip_sub ht))

theorem tuned_light {β : K} (hp : Price 0 β) (F : K4 → M4)
    (he : ∀ y ∈ c.cell (wide h), F y = tune β (c.metric g y)) :
    c.Light r h F ∧
    c.Light r h (fun y => (F y)⁻¹) ∧
    ∀ y ∈ c.cell h, Low (fee r) (F y).det := by
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · apply b.light_of (b.smooth_congr (b.tuned_smooth β) (fun y hy => (he y hy).symm))
    intro y hy
    rw [he y hy]
    exact ((b.here hy).price_tune hp).mono (by unfold fee; aprice [b.zero_le])
  · apply b.light_of (b.smooth_congr (b.tuned_inv_smooth β)
      (fun y hy => congrArg Inv.inv (he y hy).symm))
    intro y hy
    rw [he y hy]
    exact ((b.here hy).inv_tune hp).mono (by unfold fee; aprice [b.zero_le])
  · rw [he y (b.cell_sub hy)]
    exact ((b.here (b.cell_sub hy)).low_tune β).mono (by unfold fee; aprice [b.zero_le])

/-! ## Density -/

theorem vol_lifts : Lifts (fun x => volume (g x)) :=
  (Glimmer.lifts_det b.rich.metric_reg.lifts).neg.sqrt

variable [ElemTheory]

theorem vol_fair (x) : FairZ (9 * r.b) x (fun u => volume (g u)) := by
  have hm : FairZ r.b x g :=
    ⟨b.zero_le, b.rich.metric_reg.hol x, fun _ _ => b.rich.nominal.price _⟩
  exact (hm.det.neg.sqrt (b.rich.nominal.det_low x).neg).mono
    (by rw [Fintype.card_fin]; aprice [])

theorem vol_smooth : c.Smooth r (wide h) (fun y => volume (g (c.hit y))) :=
  b.pull_smooth (f := fun x => volume (g x))
    (fun x => (b.vol_fair x).hol.mono (disc_anti (by aprice [b.zero_le]))) b.vol_lifts

theorem vol_inv_smooth : c.Smooth r (wide h) (fun y => (volume (g (c.hit y)))⁻¹) :=
  b.pull_smooth (f := fun x => (volume (g x))⁻¹)
    (fun x => ((b.vol_fair x).inv (b.vol_low x)).hol.mono
      (disc_anti (by aprice [b.zero_le])))
    (b.vol_lifts.inv (fun x _ => (b.vol_low x).ne_zero))

theorem density_smooth : c.Smooth r (wide h) (c.density g) := by
  rw [funext b.density_eq]
  exact {
    lifts := (Glimmer.lifts_det b.frame_smooth.lifts).mul b.vol_smooth.lifts
    hol ht := (b.frame_smooth.hol ht).detZ.mul (b.vol_smooth.hol ht)
  }

theorem density_inv_smooth : c.Smooth r (wide h) (fun y => (c.density g y)⁻¹) := by
  have eq (y) : (c.density g y)⁻¹ =
      (c.frame y)⁻¹.det * (volume (g (c.hit y)))⁻¹ := by
    rw [b.density_eq, mul_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  simp only [eq]
  exact {
    lifts := (Glimmer.lifts_det b.frame_inv_smooth.lifts).mul b.vol_inv_smooth.lifts
    hol ht := (b.frame_inv_smooth.hol ht).detZ.mul (b.vol_inv_smooth.hol ht)
  }

/-! ## Validity -/

theorem isValid : c.Valid g r h := by
  have n1 : -fee r ≤ -r.b := by unfold fee; aprice [b.zero_le]
  have neta : -fee r ≤ -r.η := n1.trans (neg_le_neg b.valid.η_le)
  obtain ⟨m, mi, md⟩ := b.tuned_light Price.zero (c.model g)
    (fun y _ => model_eq c g y)
  obtain ⟨p, pi, pd⟩ := b.tuned_light b.boost_price (c.pulled g)
    (fun _ hy => b.pulled_eq hy)
  exact {
    L_hol := b.L_hol.mono b.widen
    L_lifts := b.L_lifts.mono b.widen
    L_near := b.L_near
    offset_hol := b.offset_hol.mono b.widen
    offset_lifts := b.offset_lifts.mono b.widen
    offset_near := b.offset_near
    band hζ := b.offset_window (b.widen hζ)
    root hζ := b.root (b.widen hζ)
    mask_hol ratio := (b.mask_hol ratio).mono b.widen
    mask_shift ratio _ hζ := b.mask_shift ratio hζ

    strip_sub := b.strip_sub
    bright hy := b.bright (b.cell_sub hy)
    pose hy := (b.posed (b.cell_sub hy)).toPose
    hit := b.narrow b.hit
    hit_near := b.hit_near
    dif_hit hy := b.dif_hit (b.widen hy.1)
    frame := b.light_of b.frame_smooth fun _ hy =>
      (b.here hy).pF.mono (by unfold fee; aprice [b.zero_le])
    frame_inv := b.light_of b.frame_inv_smooth fun _ hy =>
      (b.posed hy).frame_inv.mono (by unfold fee; aprice [b.zero_le])
    frame_low hy := (b.here (b.cell_sub hy)).detF.mono (by unfold fee; aprice [b.zero_le])
    jac := b.light_of b.jac_smooth fun _ hy =>
      ((b.here hy).pF.matMul (Tuning.boost_price b.boost_price)).mono
        (by unfold fee; aprice [b.zero_le])
    jac_inv := b.narrow b.jac_inv_smooth
    jac_inv_price hy := b.jac_inv_price (b.cell_sub hy)
    jac_det := jac_det _

    metric := b.light_of b.metric_smooth fun _ hy =>
      (b.here hy).price.mono (by unfold fee; aprice [b.zero_le])
    screen := b.light_of b.screen_smooth fun _ hy => (b.posed hy).screen.mono neta
    screen_inv := b.light_of b.screen_inv_smooth fun _ hy => (b.posed hy).screen_inv.mono neta
    quarter := b.light_of b.quarter_smooth fun _ hy => (b.posed hy).area.mono neta
    quarter_inv := b.light_of b.quarter_inv_smooth fun _ hy => (b.posed hy).area_low.inv.mono neta
    quarter_pos hy := (b.posed (b.cell_sub hy)).area_pos
    pol := b.light_of (b.strip_smooth b.rich.smooth.pol)
      fun _ hy => (b.posed hy).pol.mono n1
    w := b.light_of (b.strip_smooth b.rich.smooth.w)
      fun _ hy => (b.posed hy).w.mono n1

    density := b.light_of b.density_smooth fun _ => b.density_price
    density_inv := b.light_of b.density_inv_smooth fun _ hy => (b.density_low hy).inv
    density_low hy := b.density_low (b.cell_sub hy)
    density_eq := b.density_eq
    model := m
    model_inv := mi
    model_low := md _
    pulled := p
    pulled_inv := pi
    pulled_low := pd _
    rosen hy := (b.rosen (b.cell_sub hy)).row
    near hy := b.near (b.cell_sub hy)
  }

end Mechanics.Ready
end

section
open ZoomCalc

public theorem theory [Stave.Theory] [ArcTheory] [ElemTheory] : Theory where
  valid quality v e _ _ wing band light boost sep :=
    Mechanics.Ready.isValid
      ⟨wing.symm ▸ (quality.rich v).pen e, band, light, boost, sep⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.PoseChart.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.PoseChart
