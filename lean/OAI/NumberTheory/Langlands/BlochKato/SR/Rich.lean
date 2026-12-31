module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Load
import OAI.NumberTheory.Langlands.Concave.Moreau

/-!
# Pressure inequality at ports

At the ride, remaining cash is
bounded below due to plus-gauge saturation along the calibration line; at
infinity it compares to the usual gauge. The grade inequality applied
at an envelope optimizer absorbs remaining distance costs. The sharp
credit comes directly from the Lipschitz constant of kernel longitude,
avoiding a completion with the heat line.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Filter

namespace Funds.Gauge

variable {X : Type} [PseudoMetricSpace X] {f : X → ℝ → ℝ}
    (h : Gauge f)
include h

lemma space (x y) (r) : f x r - f y r ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  simpa using h x y r r

lemma radius (x) (r s) : f x r - f x s ≤ |r-s| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  simpa using h x x r s

/-- At cold radius one can compare any two fixed points, with a fixed
arbitrarily slack loss (here 1), in addition to the radius difference. -/
lemma cold (x y) (r) : ∀ᶠ u in atTop, f y r - f x u ≤ u - r + 1 := by
  filter_upwards [eventually_ge_atTop (r + dist y x ^ 2 / 2)] with u hu
  apply le_of_sq_le_sq _ (by nlinarith)
  linear_combination h y x r u + 2*hu

end Funds.Gauge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S}
    {Y : Sky T} {F : Funds (Y.g.X T.bed)} {p : Y.Ports}

namespace Sky.Wealth
variable (h : Y.Wealth F)
include h

lemma cash (b r : ℝ) : ∃ C, ∀ {o y}, Y.Line o y → ∀ z L,
    - F.cash o r z L ≤ C + dist (y (b-L)) z := by
  obtain ⟨C,hC⟩ := h.shear
  refine ⟨C + 2 + (b-r) + |b-r|, fun {o y} hy z L => ?_⟩
  obtain ⟨x,hx⟩ := hy.chill
  obtain ⟨u,hu,d,far⟩ := ((eventually_ge_atTop (b-L)).and
    ((hx.eventually_le_const zero_lt_one).and
      ((h.usual o).cold (Y.g.split (T.bedJoin o) x 0) z r))).exists
  have hr := (h.plus o).radius z (b-L) (r-L)
  rw [sub_sub_sub_cancel_right] at hr
  rw [dist_comm] at d
  unfold Funds.cash
  linear_combination hr + (h.plus o).space (y (b-L)) z (b-L)
    + h.draw hy _ _ hu + (h.plus o).space (Y.g.split (T.bedJoin o) x u) (y u) u
    + d + hC o x u + far


lemma head (R : Y.Ride p) (b : ℝ) (l : ℕ) : ∃ A B, ∀ x z L,
    - F.head Y.C l z L ≤ A + B * dist (R.hop x (b-L)) z := by
  choose c hc using h.cash b
  refine ⟨∑ _o : Bool, ∑ j ∈ Finset.range l, stakeW Y.C j * c (5*j),
     ∑ _o : Bool, ∑ j ∈ Finset.range l, stakeW Y.C j, fun x z L => ?_⟩
  simp only [Funds.head, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun j _ => ?_
  obtain ⟨y,hy,eq⟩ := R.line x (b-L) o
  rw [← mul_neg, ← mul_add, ← eq]
  exact mul_le_mul_of_nonneg_left (hc _ hy z L) (stakeW.pos h.w _).le

end Sky.Wealth


/-- Envelope comparison at common time. -/
lemma both_bound {X : Type} [PseudoMetricSpace X] [CAT0 X] [CompleteSpace X]
    {d : DegreePair X} (h : d.HasReserve 0)
    {x : X} {A B t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hh : ∀ z ∈ d.dom, d.h z + d.v z ≤ A + B * dist x z) :
    d.h.M t x + d.v.M t x ≤ A + B^2/2 := by
  have hh0 := h ht ht x
  let z := (d.mix t t).prox 1 x
  have hz : z ∈ d.dom := (d.mix t t).prox_mem zero_lt_one _
  rw [DegreePair.surplus, Concave.M_eq _ zero_lt_one, d.mix_apply ht ht] at hh0
  rw [← mul_le_mul_iff_right₀ ht]
  linear_combination hh0 + t * hh z hz + t * sq_nonneg (B - dist x z)/2 +
    dist x z ^ 2 * ht' / 2

/-- Correction term. -/
def adjust (F : Funds (Y.g.X T.bed)) (R : Y.Ride p) (x : Y.ground.X) (L : ℝ) :=
  F.G (R.hop x (-L)) + (mass n m - T.ζ) * L - F.G (R.hop Y.ground.o 0)

lemma hop_dist (R : Y.Ride p) (x y) (s t : ℝ) :
    dist (R.hop x s) (R.hop y t) ≤ dist x y + 2*|t-s| := by
  apply le_of_sq_le_sq _ (by positivity)
  linear_combination R.metric x y s t - 2 * sq_abs (t-s) + 2 * sq_nonneg |t-s| +
    4 * mul_nonneg (dist_nonneg (x:=x) (y:=y)) (abs_nonneg (t-s))


namespace Sky.Wealth
variable (h : Y.Wealth F)
include h

lemma upper (R : Y.Ride p) (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ C, ∀ (x : Y.ground.X) {L t}, 0 ≤ L → 0 < t → t ≤ 1 →
      p.H x t (-b+2*L) + p.V x t (-b+2*L) + adjust F R x L ≤ C + ε * L := by
  let g0 := F.G (R.hop Y.ground.o 0)
  let r := Real.sqrt (mass n m)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  obtain ⟨l,grade⟩ := h.grade ε he
  obtain ⟨A,B,hb⟩ := h.head R (b/2) l
  refine ⟨A - g0 + r * (2*|-(b/2)|) + (B+r)^2/2, fun x {L t} hL ht ht' => ?_⟩
  let X := R.hop x (b/2-L)
  rw [R.H _ _ ht, R.V _ _ ht, show -(-b+2*L)/2 = b/2-L by ring]
  suffices hh : ∀ z ∈ (Y.g.d T.bed).dom,
      (Y.g.d T.bed).h z + (Y.g.d T.bed).v z ≤
      A - g0 + r * (2*|-(b/2)|) + ε*L - adjust F R x L + (B+r) * dist X z from by
    linear_combination both_bound h.reserve ht ht' hh
  intro z hz
  have d := hop_dist R x x (b/2-L) (-L)
  rw [dist_self, zero_add, show -L - (b/2-L) = -(b/2) by ring] at d
  unfold adjust

  have dx := h.G z X
  rw [dist_comm] at dx
  linear_combination grade z hz L hL + hb x z L + h.G X (R.hop x (-L)) + dx + r*d

lemma credit (R : Y.Ride p) {π} (hp : π ≤ mass n m - 2 - 2*T.ζ)
    (x y : Y.ground.X) (L) {δ : ℝ} (hd : 0 < δ) :
    adjust F R x L + (π / 4)*δ ≤ adjust F R y (L+δ/2) + dist y x ^ 2 / δ := by
  have hm : 0 ≤ mass n m := by unfold mass; positivity
  let D := dist (R.hop y (-(L+δ/2))) (R.hop x (-L))
  unfold adjust
  rw [← sub_le_iff_le_add', le_div_iff₀ hd]
  linear_combination
    δ * h.G (R.hop y (-(L+δ/2))) (R.hop x (-L)) +
    sq_nonneg (D - δ/2 * Real.sqrt (mass n m)) +
    R.metric y x (-(L+δ/2)) (-L) +
    δ^2 / 4 * Real.sq_sqrt hm +
    δ^2 * hp / 4


lemma lip (R : Y.Ride p) {H} (hc : 2*Real.sqrt (mass n m) + |mass n m - T.ζ| ≤ H)
    (x y : Y.ground.X) (L M) :
    |adjust F R y M - adjust F R x L| ≤ H * (dist y x + |M-L|) := by
  have hi (x y : Y.ground.X) (L M) :
      adjust F R y M - adjust F R x L ≤ H * (dist y x + |M-L|) := by
    have d := hop_dist R x y (-L) (-M)
    rw [dist_comm x y, show -M - -L = -(M-L) by ring, abs_neg] at d
    have md : (mass n m - T.ζ)*(M-L) ≤ |mass n m - T.ζ| * |M-L| := by
      rw [← abs_mul]; exact le_abs_self _
    unfold adjust
    linear_combination
      h.G (R.hop x (-L)) (R.hop y (-M)) + Real.sqrt (mass n m) * d + md +
      (dist y x + |M-L|) * hc +
      (Real.sqrt (mass n m) + |mass n m - T.ζ|) * dist_nonneg (x:=y) (y:=x)
  refine abs_le'.mpr ⟨hi .., ?_⟩
  rw [dist_comm, abs_sub_comm, neg_sub]
  exact hi ..

/-- The port pressure condition follows at any sufficiently large bound
and with pressure target up to m/n minus twice the longitude slack. -/
public theorem pressure (R : Y.Ride p)
    {π H} (hp : π ≤ mass n m - 2 - 2*T.ζ)
    (hc : 2*Real.sqrt (mass n m) + |mass n m - T.ζ| ≤ H) :
    Nonempty (p.Pressure H π) := by
  refine ⟨adjust F R, by simp [adjust], fun _ _ _ _ _ _ => h.lip R hc ..,
    fun x y L _ _ hd => h.credit R hp x y L hd, ?_⟩
  intro b ε _ he
  obtain ⟨C,hC⟩ := h.upper R b he
  refine ⟨C, fun x _ _ hl ht ht' => (hC x hl ht ht').trans ?_⟩
  gcongr
  exact le_add_of_nonneg_left dist_nonneg

end Sky.Wealth
end OAI.NumberTheory.Langlands.BlochKato.SR
