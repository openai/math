module
public import OAI.NumberTheory.BSD.C05.Frame.Cov.Shape
public import OAI.NumberTheory.BSD.C05.Frame.StudioAPI
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Scalar slope estimates

Refinement at a partial test, preserving a vanishing slope and realizing
a limiting central norm. Some estimates and extension of residual smallness
from null grids.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace OAI.NumberTheory.BSD.GFrame.Cov
open Filter Topology HeckeWeil.AR Paints
open scoped RealInnerProductSpace Studio.Fast

variable [Palette]

section One
variable {T : Studio} (s : T.State) {X K : T.P.Swatch}

private lemma diag_lower (hX : 0 ≤ X) :
    s.b X X ≤ size (s.G X) ^ 2 :=
  (s.G_bonus hX hX).trans (s.G_hit hX).le

private lemma cost (hX : 0 ≤ X) (hle : X ≤ K)
    {a : ℝ} (ha : -s.b X (K-X) ≤ a) :
    size (s.G X) ^ 2 ≤ size (s.G K) * size (s.G X) + a := by
  have g := s.G_bonus hX (sub_nonneg.mpr hle)
  rw [map_sub, s.G_hit hX] at g
  cash [s.D_le (hX.trans hle) (s.ok_G hX)]

private lemma cost' (hX : 0 ≤ X) (hle : X ≤ K)
    {a : ℝ} (ha : -s.b X (K-X) ≤ a) :
    size (s.G X) ≤ size (s.G K) ^ 2 + 2 * a + 1 := by
  cash [cost s hX hle ha, sq_nonneg (size (s.G X) - size (s.G K)),
    sq_nonneg (size (s.G X) - 1 / 2)]

private lemma prox_bound {x : s.F} (hx : s.ok x) (hK : 0 ≤ K) :
    dist (s.prox K x) x ^ 2 ≤
      size (s.G K) * (size x + size (s.G K)) - s.D x K := by
  have d := s.dist_prox hK hx s.ok_zero
  rw [s.prox_zero hK, dist_origin] at d
  have dx := s.prox_support hK hx hx
  rw [pair_self] at dx
  have dp := s.prox_hit hK hx
  rw [pair_comm] at dp
  rw [dist_sq_eq]
  have up := (s.D_le hK (s.ok_prox hK hx)).trans
    (mul_le_mul_of_nonneg_left ((size_triangle _ _).trans (add_le_add_left d _)) (size_nonneg _))
  cash

private lemma refine_prox [Refinery] {x : s.F} (hx : s.ok x) (hK : 0 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : T.State) (r : Travel s t),
      size (t.G K) ≤ 2 * ε + dist (s.prox K x) x ∧
      t.res (r.move x) ≤ ε + dist (s.prox K x) x := by
  obtain ⟨t,r,y,-,dy,hres,dy',-⟩ := s.prox_refine hK hx hε
  have d := (r.dist_move y x).trans (dist_triangle y (s.prox K x) x)
  refine ⟨t,r,(t.size_G_le_prox hK (r.ok_move hx)).trans ?_, (t.res_triangle _ (r.move y)).trans ?_⟩
  · refine (dist_triangle _ (r.move y) _).trans ?_
    rw [dist_comm _ (r.move y)]
    cash
  · rw [hres, add_zero, dist_comm]
    cash

public lemma pair_jump {t : T.State} (r : Travel s t) (x y : s.F) :
    pair (r.move x) (r.move y) ≤ pair x y + 2 * (s.res x * size y) := by
  let z := s.cen x
  have a := abs_pair_sub_left (s.mark z) x y
  rw [s.pair_mark', dist_comm] at a
  have b := (abs_pair_sub_left (r.move x) (r.move (s.mark z)) (r.move y)).trans
    (mul_le_mul_of_nonneg_right (r.dist_move ..) (size_nonneg _))
  rw [r.size_move, r.move_mark, pair_comm (t.mark _), t.pair_mark, r.inner_cen_up,
    real_inner_comm] at b
  change _ ≤ _ + 2 * (dist x (s.mark z) * _)
  cash

end One

omit [Palette] in
private lemma tiny_of_sq {f g : ℕ → ℝ}
    (h : ∀ n, f n ^ 2 ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have c := hg.sqrt
  rw [Real.sqrt_zero] at c
  refine squeeze_zero_norm (fun n => ?_) c
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h n)

section Asymptotic
variable {T : ℕ → Studio} (s : ∀ n, (T n).State)
  (X K : ∀ n, (T n).P.Swatch) (hX : ∀ n, 0 ≤ X n) (hle : ∀ n, X n ≤ K n)
  {a : ℝ}
  (diag : Tendsto (fun n => (s n).b (X n) (X n)) atTop (𝓝 a))
  (orth : Tendsto (fun n => (s n).b (X n) (K n)) atTop (𝓝 0))
  (small : Tendsto (fun n => size ((s n).G (K n))) atTop (𝓝 0))
include diag orth

omit [Palette] in
private lemma acrossNeg :
    Tendsto (fun n => -(s n).b (X n) (K n - X n)) atTop (𝓝 a) := by
  simpa only [Biform.sub_right, neg_sub, sub_zero] using diag.sub orth

include hX hle

private lemma cost_travel (t : ∀ n, (T n).State) (r : ∀ n, Travel (s n) (t n))
    (h : Tendsto (fun n => size ((t n).G (K n))) atTop (𝓝 0)) :
    Tendsto (fun n => size ((t n).G (X n)) ^ 2) atTop (𝓝 a) := by
  have c := acrossNeg s X K diag orth
  have u := (h.mul (((h.pow 2).add (c.const_mul 2)).add_const 1)).add c
  rw [zero_mul, zero_add] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le diag u (fun n => ?_) (fun n => ?_)
  · exact ((r n).b_mono (hX _) (hX _)).trans (diag_lower _ (hX _))
  · have d := neg_le_neg ((r n).b_mono (hX _) (sub_nonneg.mpr (hle _)))
    exact (cost _ (hX _) (hle _) d).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (cost' _ (hX _) (hle _) d) (size_nonneg _)) _)

include small

public theorem refine_pure [Refinery] :
    ∃ (t : ∀ n, (T n).State) (_ : ∀ n, Travel (s n) (t n)),
      Tendsto (fun n => size ((t n).G (K n))) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖(t n).g (X n)‖ ^ 2) atTop (𝓝 a) := by
  have hK (n) := (hX n).trans (hle n)
  have ok (n) := (s n).ok_G (hX n)
  have c := cost_travel s X K hX hle diag orth s (fun _ => .refl _) small
  have close : Tendsto (fun n => dist ((s n).prox (K n) ((s n).G (X n)))
      ((s n).G (X n))) atTop (𝓝 0) := by
    have u := (small.mul (c.sqrt.add small)).sub orth
    simp only [Real.sqrt_sq (size_nonneg _), zero_mul, sub_zero] at u
    exact tiny_of_sq (fun n => (prox_bound _ (ok n) (hK n)).trans (sub_le_sub_left
      ((s n).G_bonus (hX n) (hK n)) _)) u
  choose t r hr using fun n =>
    refine_prox _ (ok n) (hK n) (ε := 1 / (n+1:ℝ)) (by positivity)
  have small' : Tendsto (fun n => size ((t n).G (K n))) atTop (𝓝 0) := by
    have u := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).add close
    rw [mul_zero,zero_add] at u
    exact squeeze_zero (fun _ => size_nonneg _) (fun n => (hr n).1) u
  refine ⟨t,r,small',?_⟩
  have c' := cost_travel s X K hX hle diag orth t r small'
  have d : Tendsto (fun n => dist ((t n).G (X n)) ((r n).move ((s n).G (X n))))
      atTop (𝓝 0) := by
    have u := c'.sub c
    rw [sub_self] at u
    exact tiny_of_sq (fun n => le_sub_left_of_add_le ((r n).G_move (hX n))) u
  have res : Tendsto (fun n => (t n).res ((t n).G (X n))) atTop (𝓝 0) := by
    have u := d.add (tendsto_one_div_add_atTop_nhds_zero_nat.add close)
    rw [add_zero, add_zero] at u
    exact squeeze_zero (fun _ => Studio.State.res_nonneg ..)
      (fun n => ((t n).res_triangle ..).trans (add_le_add_right (hr n).2 _)) u
  simpa only [Studio.State.size_split, add_sub_cancel_right,
    (fun n => (t n).cen_G (hX n)), zero_pow (by decide : 2 ≠ 0), sub_zero] using
    c'.sub (res.pow 2)

end Asymptotic

section Grid

public theorem split_bound {m : ℕ} {T : Studio} (s : T.State)
    {Q : Param m → T.P.Swatch} (hq : Quad Q) (hp : ∀ x, 0 ≤ Q x)
    (a b x) (e : a+b=x) :
    size (s.G (Q x)) ^ 2 ≤
      8 * (size (s.G (Q a)) ^ 2 + size (s.G (Q b)) ^ 2) +
      2 * |T.e (Q x) (Q (a-b))| := by
  have i := s.G_ei (hp x) (hp (a-b))
  have p := hq.parallelogram a b
  rw [e, ← smul_add] at p
  rw [p, s.G_smul (by norm_num) (add_nonneg (hp _) (hp _)),
    size_dil (by norm_num)] at i
  have d := pow_le_pow_left₀ (size_nonneg _) (s.size_G_add_le (hp a) (hp b)) 2
  have w := s.e_le_b (hp x) (hp (a-b))
  cash [sq_nonneg (size (s.G (Q a)) - size (s.G (Q b)))]

public theorem residual_uniform (m : ℕ) (R ε : ℝ) (hε : 0 < ε) :
    ∃ R' δ, 0 < δ ∧ ∀ {T : Studio} (s : T.State) {Q : Param m → T.P.Swatch},
      Quad Q → (∀ x, 0 ≤ Q x) → ∀ {b : Bool},
      (∀ i, s.res (s.G (Q (nullPoint b i))) ≤ δ) →
      (∀ x y, Allowed b x → Allowed b y → ‖x‖ ≤ R' → ‖y‖ ≤ R' →
        |s.b (Q x) (Q y) - ⟪s.g (Q x), s.g (Q y)⟫| ≤ δ) →
      ∀ x, Allowed b x → ‖x‖ ≤ R → s.res (s.G (Q x)) ≤ ε := by
  obtain ⟨D,hD⟩ := nullPoint_bounded m
  obtain ⟨δ,hδ,h⟩ := absorb_null m R ε hε
  refine ⟨max R D,δ,hδ,?_⟩
  intro T s Q hq hp b small gap x hx hr
  have rx := hr.trans (le_max_left _ D)
  refine h b x hx hr _ (s.res_nonneg _)
    (fun y => s.D (s.G (Q x)) (Q y) - s.b (Q x) (Q y)) ?_
    (fun _ => sub_nonneg.mpr (s.G_bonus (hp _) (hp _))) ?_ ?_
  · exact (hq.map (s.D _).toLinearMap).sub (hq.map (s.b.right _).toLinearMap)
  · rw [← s.G_res_hit (hp _), s.cen_G (hp _)]
    cash only [gap x x hx hx rx rx]
  · intro i
    have d := s.D_res_le (hp (nullPoint b i)) (s.ok_G (hp x))
    rw [s.cen_G (hp _), real_inner_comm] at d
    have e := gap x (nullPoint b i) hx (nullPoint_allowed ..) rx
      ((hD _ _).trans (le_max_right ..))
    cash only [d, e, mul_le_mul_of_nonneg_right (small i) (s.res_nonneg (s.G (Q x)))]

end Grid

end OAI.NumberTheory.BSD.GFrame.Cov

namespace OAI.NumberTheory.BSD.GFrame.Studio.State
open HeckeWeil.AR Paints
open scoped RealInnerProductSpace Studio.Fast
variable {T : Studio} (s : T.State) {X X' Y Y' : T.P.Swatch}

@[expose] public def delta (X) (p : s.F) := dist (s.G X) p + s.res p

public lemma dist_le_delta (X p) : dist (s.G X) p ≤ s.delta X p :=
  le_add_of_nonneg_right (s.res_nonneg _)

public lemma delta_nonneg (X p) : 0 ≤ s.delta X p :=
  dist_nonneg.trans (s.dist_le_delta ..)

public lemma size_le_delta (X p) : size (s.G X) ≤ s.delta X p + size p :=
  (size_triangle ..).trans (add_le_add_left (s.dist_le_delta ..) _)

variable [Palette]

public lemma res_le_delta (X p) : s.res (s.G X) ≤ s.delta X p := s.res_triangle ..

public lemma delta_smul {r : ℝ} (hr : 0 ≤ r) (hX : 0 ≤ X) (p) :
    s.delta (r • X) (dil r p) = r * s.delta X p := by
  rw [delta, delta, s.G_smul hr hX, dist_dil hr, s.res_dil hr, mul_add]

public lemma dist_mark_g (hX : 0 ≤ X) (p) :
    dist (s.mark (s.g X)) p ≤ s.delta X p := by
  refine (dist_triangle _ (s.mark (s.cen p)) _).trans ?_
  rw [s.dist_mark, ← s.cen_G hX, dist_comm _ p]
  exact add_le_add_left (s.dist_cen ..) _

public lemma agree_g (hX : 0 ≤ X) (hX' : 0 ≤ X') (p) :
    ‖s.g X - s.g X'‖ ≤ s.delta X p + s.delta X' p := by
  rw [← dist_eq_norm, ← s.dist_mark]
  exact (dist_triangle_right _ _ p).trans
    (add_le_add (s.dist_mark_g hX p) (s.dist_mark_g hX' p))

omit [Palette] in
public lemma pair_g_sub (X X' Y Y' : T.P.Swatch) :
    |⟪s.g X, s.g Y⟫ - ⟪s.g X', s.g Y'⟫| ≤
      ‖s.g X - s.g X'‖ * ‖s.g Y‖ + ‖s.g Y - s.g Y'‖ * ‖s.g X'‖ := by
  refine (abs_sub_le _ ⟪s.g X', s.g Y⟫ _).trans ?_
  rw [← inner_sub_left, ← inner_sub_right, mul_comm _ ‖s.g X'‖]
  exact add_le_add (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..)

public lemma pair_mark_close (hX : 0 ≤ X) (hY : 0 ≤ Y) (p q) :
    |⟪s.g X, s.g Y⟫ - pair p q| ≤
      s.delta X p * ‖s.g Y‖ + s.delta Y q * size p := by
  rw [← s.pair_mark_mark, mul_comm _ (size p)]
  refine (abs_sub_le _ (pair p (s.mark (s.g Y))) _).trans (add_le_add ?_ ?_)
  · rw [← s.size_mark]
    exact (abs_pair_sub_left ..).trans (mul_le_mul_of_nonneg_right
      (s.dist_mark_g hX p) (size_nonneg _))
  · exact (abs_pair_sub_right ..).trans (mul_le_mul_of_nonneg_left
      (s.dist_mark_g hY q) (size_nonneg _))

public lemma neg_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hX : 0 ≤ X) (hY : 0 ≤ Y) {p} (ok : s.ok p)
    (c d r : E) (lower : ⟪r, c⟫ ≤ s.D p Y) :
    |(⟪s.g X, s.g Y⟫ - ⟪c, d⟫)⁻| ≤
      s.delta X p * size (s.G Y) + ‖r-d‖ * ‖c‖ := by
  rw [real_inner_comm d c, abs_of_nonneg (negPart_nonneg _)]
  refine max_le ?_ (add_nonneg (mul_nonneg (s.delta_nonneg ..) (size_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have i := (abs_pair_sub_left (s.mark (s.g X)) p (s.G Y)).trans
    (mul_le_mul_of_nonneg_right (s.dist_mark_g hX p) (size_nonneg _))
  rw [s.pair_mark', s.cen_G hY, pair_comm] at i
  have j := abs_real_inner_le_norm (r-d) c
  rw [inner_sub_left] at j
  cash [s.G_support hY ok]

@[fun_prop] public lemma slow_delta {E : Type*} [PseudoMetricSpace E]
    {Q : E → T.P.Swatch} {p : E → s.F} (h : Slow Q) (hp : Slow p) :
    Slow (fun z => s.delta (Q z) (p z)) :=
  ((s.slow_G h).dist hp).add (s.slow_res hp)

end OAI.NumberTheory.BSD.GFrame.Studio.State
