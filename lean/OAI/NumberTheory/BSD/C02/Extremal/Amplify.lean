module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Recovery
import OAI.NumberTheory.HeckeWeil.AR.Polar

/-!
# Dyadic amplification for squared distance

For any recovery from a valid paint, read squared distances on generators
by a diagonal limit with the preliminary squared distances.
No convolution, no centering hypothesis.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Paint
open Filter Topology HeckeWeil.AR

universe u
variable {I : Type u} {K S : Type} [Field K]
  {a : Atmos I K} {C : Catalog S} {P : Panel a C}
  [CharZero K] [a.Air]

/-- A dyadic diagonal squared distance. -/
@[expose] public def diagSq (p : Paint P) :
    ℕ → ∀ {R A}, P.T R A → P.T R A → ℝ
  | 0, _, _, x, y => p.cost₀ x y
  | n+1, _, _, x, y =>
    (p.diagSq n (P.ten x x) (P.ten y y) + p.diagSq n (P.ten x y) (P.ten y x)) / 4

variable {W : WOps a C} [WCore W]
  {p : Paint P} [p.Valid] {R : Rack C} {A : Row I} {x y : P.T R A}

/-- Flat box calculation as in `HeckeWeil.G.Short.box`. -/
lemma flat_lower (x y : W R A) :
    dist x y ^ 2 ≤
      (dist (W.ten x x) (W.ten y y) ^ 2 + dist (W.ten x y) (W.ten y x) ^ 2) / 4 := by
  have f (z : W R A) (w) :
      dist w (W.ten (halfChord x y) z) ^ 2 ≤
        (dist w (W.ten x z) ^ 2 + dist w (W.ten y z) ^ 2) / 2 - dist x y ^ 2 / 4 := by
    have iso : Isometry (W.ten (R := R) (A := A) · z) :=
      Isometry.of_dist_eq fun _ _ => WCore.dist_ten_right ..
    have h : W.ten (halfChord x y) z = halfChord (W.ten x z) (W.ten y z) := iso.map_chord ..
    rw [h]
    simpa only [WCore.dist_ten_right] using half_cn (W.ten x z) (W.ten y z) w
  have a := f y (W.ten x x)
  have b := f y (W.ten y x)
  have c := f x (W.ten (halfChord x y) y)
  rw [WCore.dist_ten_left] at a b c
  rw [dist_comm (W.ten y x) (W.ten x y)] at b
  rw [dist_comm y x, dist_comm (W.ten _ y), dist_comm (W.ten _ y)] at c
  linarith only [a, b, c]

public lemma Recovery.dist_sq_le_diagSq (D : p.Recovery W)
    (hx : p.Gen x) (hy : p.Gen y) (n : ℕ) :
    dist (D.rep x) (D.rep y) ^ 2 ≤ p.diagSq n x y := by
  have g := Valid.stbGen (N := p)
  induction n generalizing R A with
  | zero =>
    rw [diagSq]
    exact D.dist_sq_le hx hy
  | succ n ih =>
    refine (flat_lower ..).trans ?_
    rw [diagSq, ← D.rep_ten hx hx, ← D.rep_ten hy hy, ← D.rep_ten hx hy, ← D.rep_ten hy hx]
    exact div_le_div_of_nonneg_right (add_le_add (ih (g.ten hx hx) (g.ten hy hy))
      (ih (g.ten hx hy) (g.ten hy hx))) (by norm_num)

lemma Proxy.diagSq_le (Q : p.Proxy) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∀ {R A} {x y : P.T R A}, p.Gen x → p.Gen y → ∀ n,
      p.diagSq n x y ≤ (1+ε) * Q.δ x y + c / 2^n := by
  obtain ⟨c, hc⟩ := Q.upper ε hε
  have g := Valid.stbGen (N := p)
  refine ⟨c, fun {r a' _ _} hx hy n => ?_⟩
  induction n generalizing r a' with
  | zero => simpa only [diagSq, pow_zero, div_one] using hc hx hy
  | succ n ih =>
    rw [diagSq, pow_succ, ← div_div]
    have a := ih (g.ten hx hx) (g.ten hy hy)
    have b := ih (g.ten hx hy) (g.ten hy hx)
    have d := mul_le_mul_of_nonneg_left (Q.double hx hy) (show 0 ≤ 1 + ε by positivity)
    linarith only [a,b,d]

public theorem Recovery.tendsto_diagSq (D : p.Recovery W) (hx : p.Gen x) (hy : p.Gen y) :
    Tendsto (fun n => p.diagSq n x y) atTop (𝓝 (dist (D.rep x) (D.rep y)^2)) := by
  refine tendsto_order.mpr ⟨fun _ h =>
    .of_forall (fun _ => h.trans_le (D.dist_sq_le_diagSq hx hy _)), ?_⟩
  intro s hs
  let d := dist (D.rep x) (D.rep y)^2
  have h : Tendsto (fun t => (1+t)*(d+t)) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    have t : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (t.const_add 1).mul (t.const_add d)
  obtain ⟨ε,hε,k⟩ := ((eventually_mem_nhdsWithin).and (h.eventually (gt_mem_nhds hs))).exists
  change 0 < ε at hε
  obtain ⟨Q,hQ⟩ := D.proxy hx hy ε hε
  have k' : (1+ε) * Q.δ x y + 0 < s := by
    rw [add_zero]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 1+ε)) k
  obtain ⟨c,hc⟩ := Q.diagSq_le hε
  have t : Tendsto (fun n : ℕ => c / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  filter_upwards [(t.const_add _).eventually (gt_mem_nhds k')] with n hn
  exact lt_of_le_of_lt (hc hx hy n) hn

end OAI.NumberTheory.BSD.C02.Paint
