module

public import OAI.NumberTheory.BSD.C02.Charge.Sensor
public import OAI.NumberTheory.BSD.C02.Charge.Average
import OAI.NumberTheory.BSD.C02.Charge.Separation
import OAI.NumberTheory.RankCircuits.W.Depth

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Cart.Engine

open RankCircuits Spectrum Momentum
open Sampler Bell
open Filter MeasureTheory
open scoped Topology Pointwise NumberField RealInnerProductSpace

open RingPrism
open W

variable {p : Nat.Primes} (P : RingPrism p)
  {M : Type} [AddCommGroup M] [Module P.R M]
  {α σ : Type}

section Sound

variable (w : World scene p α) (f : α → M) (U : Pane)

/-- Evaluation followed by projection. -/
private def body (y : M →ₗ[P.R] P.R) : W p w.M.A :=
  w.proj baseFrame U.U (fun a => P.map (y (f a)))

private lemma body_smul (c : P.R) (y : M →ₗ[P.R] P.R) :
    body P w f U (c • y) = scalar _ (P.map c) * body P w f U y := by
  have eq : (fun a => P.map ((c • y) (f a))) =
      P.map c • (fun a => P.map (y (f a))) :=
    funext (fun _ => map_mul ..)
  rw [body, eq, map_smul, Algebra.smul_def]
  rfl

private lemma ghost_u (n : ℕ) :
    ‖ghost 0 ((P.map P.u)^n)‖ = Real.exp (-(n * P.μ)) := by
  rw [map_pow, norm_pow, P.teich_norm, ← Real.exp_nat_mul, mul_neg]

private lemma body_deep (k n) (y : M →ₗ[P.R] P.R)
    (h : ∀ a, y (f a) ∈ P.gridBox k n) :
    Deep k (n * P.μ) (body P w f U y) := by
  choose b c e using fun a => Ideal.mem_span_pair.mp (h a)
  have r : (fun a => P.map (y (f a))) =
      ((p.val : Ainf p)^k) • (fun a => P.map (b a)) +
      (P.map P.u)^n • (fun a => P.map (c a)) := by
    funext a
    rw [← e a, mul_comm (b a), mul_comm (c a),
      map_add, map_mul, map_mul, map_pow, map_pow, map_natCast]
    rfl
  rw [body, r, map_add, map_smul, map_smul,
    Algebra.smul_def, map_pow, map_natCast, Algebra.smul_def]
  refine (deep_of_p_pow_dvd (dvd_mul_right ..)).add ?_
  exact (deep_scalar_mul (P.teich.power n) (ghost_u P n)).mpr
    (deep_nonpos (sub_nonpos.mpr le_rfl))

private def channel (k : ℕ) (d : ℝ) : Submodule P.R (M →ₗ[P.R] P.R) where
  carrier := {y | Deep k d (body P w f U y)}
  zero_mem' := by
    have e : (fun a => P.map ((0 : M →ₗ[P.R] P.R) (f a))) = 0 :=
      funext (fun _ => map_zero P.map)
    simp only [Set.mem_ofPred,body,e,map_zero,deep_zero]

  add_mem' {y z} hy hz := by
    have e : (fun a => P.map ((y + z) (f a))) =
        (fun a => P.map (y (f a))) + (fun a => P.map (z (f a))) :=
      funext (fun _ => map_add ..)
    simp only [Set.mem_ofPred,body,e,map_add]
    exact Deep.add hy hz
  smul_mem' r y hy := by
    simp only [Set.mem_ofPred,body_smul]
    exact Deep.mul_left hy _

private def probe : P.Sounding M where
  deep := channel P w f U
  zero _ _ := deep_nonpos le_rfl
  mono _ _ _ h _ hy := Deep.mono hy h
  closed h := deep_of_lt h
  drop_p k l d y := by
    change Deep (l+k) d (body P w f U _) ↔ Deep k d (body P w f U y)
    rw [body_smul, map_pow, map_pow, map_natCast, map_natCast, add_comm]
    induction l with
    | zero => rw [pow_zero, one_mul, add_zero]
    | succ l ih => rw [← add_assoc, pow_succ', mul_assoc, deep_p_mul, ih]
  drop_u k n d y := by
    change Deep k d (body P w f U _) ↔ _
    rw [body_smul, map_pow]
    exact deep_scalar_mul (P.teich.power n) (ghost_u P n)
  box k n y h := body_deep P w f U k n y (fun _ => h _)

end Sound

variable [Timbre] (x : Plane) (s : α → σ) (f : σ → M) (U : Pane)
variable {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- Action for a single row. -/
@[expose] def ask (r : P.Row M) (d : ℝ) : Bell p (α → Cp p) :=
  dc x (fun a => P.map (r.y (f (s a)))) r.k U d

/-- Simultaneous action (including record). -/
@[expose] def basket (r : ι → P.Row M) (d : ι → ℝ) : Bell p (α → Cp p) :=
  record p s (loc x) * ∏ i, ask P x s f U (r i) (d i)

local notation "req" => ask P x s f U
local notation "bag" => basket P x s f U
local notation "base" => record p s (loc x)

variable [Finite α]

lemma stock_ask (r : P.Row M) (d : ℝ) : (req r d).Stock :=
  (carries_dc ..).stock

lemma carries_basket (r : ι → P.Row M) (d) : Carries x s (bag r d) :=
  (carries_record ..).mul_right (Stock.prod (fun _ _ => stock_ask ..))

lemma basket_elim (r : ι → P.Row M) (d) (r' : ι' → P.Row M) (d') :
    bag (Sum.elim r r') (Sum.elim d d') = bag r d * bag r' d' := by
  unfold basket
  rw [Fintype.prod_sum_type, mul_mul_mul_comm base _ base, (stock_record ..).idem]
  rfl

section

variable {P x s f U} {b : Bell p (α → Cp p)}

lemma basket_le (h : Carries x s b)
    {r : ι → P.Row M} {d} :
    bag r d ≤ b ↔ ∀ i, req (r i) (d i) ≤ b := by
  have pos : ∀ i ∈ Finset.univ, 1 ≤ req (r i) (d i) := fun _ _ => (stock_ask ..).pos
  rw [basket, covers_mul h.stock (stock_record ..).pos (Finset.one_le_prod pos),
    covers_prod h.stock pos, and_iff_right h.covers]
  simp only [Finset.mem_univ,true_implies]

private lemma ask_test (h : Carries x s b) {r : P.Row M} {d} :
    req r d ≤ b ↔ r.y ∈ (probe P h.world (f ∘ Subtype.val) U).deep r.k d :=
  h.d_iff (fun t => P.map (r.y (f t)))

end

lemma ask_le (r : ι → P.Row M) (d) (i) : req (r i) (d i) ≤ bag r d :=
  (basket_le (carries_basket ..)).mp le_rfl i

private lemma basket_nil (r : ι → P.Row M) (d) (zero : ∀ i, (r i).k = 0) :
    bag r d = base :=
  le_antisymm ((basket_le (carries_record ..)).mpr fun i => by
    rw [ask, zero, dc_zero_order]
    exact record_le _ _ (fun a a' h => congrArg (fun t => P.map ((r i).y (f t))) h)) (carries_basket ..).covers

variable [BoxFacts]

/-- Given snap kernel inclusion in each phase, already reach any
single target row at depth reduced by the available colength
increment. This is the key step (no price loss from rounding). -/
private lemma basket_reach (r : ι → P.Row M) (d) (r' : ι' → P.Row M) (d')
    (snap : ∀ t ∈ Set.Ico (0:ℝ) 1, P.snapKer r' d' t ≤ P.snapKer r d t)
    (j : ι') :
    req (r' j) (d' j - (P.col r' d' - P.col r d)) ≤ bag r d := by
  have h := carries_basket P x s f U r d
  rw [ask_test h]
  exact Sounding.consequence _ r d r' d' snap
    (fun _ => (ask_test h).mp (ask_le ..)) j

private lemma budget_step (r r' : ι → P.Row M) (d : ι → ℝ)
    (j : ι) (same : ∀ i, i ≠ j → r i = r' i)
    (row : (r j).y = (r' j).y) (step : (r' j).k = (r j).k + 1) :
    Budget (bag r d) (bag r' d) ((P.col r' d - P.col r d) * U.mass) := by
  have snap : ∀ t ∈ Set.Ico (0:ℝ) 1, P.snapKer r' d t ≤ P.snapKer r d t := by
    intro t _ z hz
    rw [mem_snapKer] at hz ⊢
    intro i
    by_cases e : i = j

    · subst i
      rw [row]
      exact P.gridBox_anti (by omega) le_rfl (hz j)
    · rw [same i e]
      exact hz i
  let Δ := P.col r' d - P.col r d
  have gain : 0 ≤ Δ := sub_nonneg.mpr (P.col_le_of_snapKer_avg r d r' d snap)
  have h := carries_basket P x s f U r d
  have pay : Budget (bag r d) (req (r' j) (d j)) (Δ * U.mass) := by
    have prev := ask_le P x s f U r d j
    have now := basket_reach P x s f U r d r' d snap j
    rw [ask,row] at prev
    rw [ask,step] at now ⊢
    rw [show Δ * U.mass = (d j - (d j - Δ)) * U.mass by rw [sub_sub_cancel]]
    exact dc_upgrade h.stock (sub_le_self _ gain) prev now
  have a := stock_ask P x s f U (r' j) (d j)
  apply (pay.adjoin h.stock).right
  apply (basket_le (h.mul_right a)).mpr
  intro i
  by_cases e : i = j
  · subst i
    exact le_mul_of_one_le_left' h.pos
  rw [← same i e]
  exact (ask_le ..).trans (le_mul_of_one_le_right' a.pos)

/-- Cost of adding a list, jointly with prior actions. -/
theorem budget_extend (r : ι → P.Row M) (d) (r' : ι' → P.Row M) (d') :
    Budget (bag r d) (bag r d * bag r' d')
      ((P.col (Sum.elim r r') (Sum.elim d d') - P.col r d) * U.mass) := by
  classical
  induction hn : ∑ j, (r' j).k using Nat.strong_induction_on generalizing r' with
  | h n ih =>
    by_cases zero : ∀ j, (r' j).k = 0
    · rw [basket_nil _ _ _ _ _ r' d' zero]
      have h := carries_basket P x s f U r d
      exact Budget.of_le (h.stock.combine le_rfl h.covers)
        (mul_nonneg (sub_nonneg.mpr (P.col_le_elim_avg ..)) U.mass_nonneg)
    obtain ⟨j, hj⟩ := not_forall.mp zero
    let r₀ := Function.update r' j { r' j with k := (r' j).k - 1 }
    have same (i) (h : i ≠ j) : r₀ i = r' i := Function.update_of_ne h ..
    have step : (r' j).k = (r₀ j).k + 1 := by
      simp only [r₀,Function.update_self]
      omega
    have hn₀ : ∑ i, (r₀ i).k < n := by
      rw [← hn]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j,Finset.mem_univ j,by omega⟩
      by_cases e : i = j
      · subst i; omega
      rw [same i e]
    have b₀ := ih _ hn₀ r₀ rfl

    have e : ∀ i, i ≠ Sum.inr j → Sum.elim r r₀ i = Sum.elim r r' i := by
      rintro (i|i) h
      · rfl
      · exact same i (fun k => h (congrArg _ k))
    have b₁ := budget_step P x s f U _ _ (Sum.elim d d') _ e
      (by simp [r₀]) step
    rw [basket_elim,basket_elim] at b₁
    have b := b₀.trans b₁
    rw [← add_mul, sub_add_sub_cancel'] at b
    exact b

/-- Cost for changing lists, given snap kernel containment. -/
theorem budget_basket (r : ι → P.Row M) (d) (r' : ι' → P.Row M) (d')
    (snap : ∀ t ∈ Set.Ico (0:ℝ) 1, P.snapKer r' d' t ≤ P.snapKer r d t) :
    Budget (bag r d) (bag r' d') ((P.col r' d' - P.col r d) * U.mass) := by
  have e := P.col_congr_snap (Sum.elim r r') (Sum.elim d d') r' d' (fun t ht => by
    rw [snapKer_elim, inf_eq_right.mpr (snap t ht)])
  rw [← e]
  exact (budget_extend ..).right (le_mul_of_one_le_left' (carries_basket ..).pos)

end OAI.NumberTheory.BSD.C02.Cart.Engine

/-!
## Complementary-factor row lists

Costs needed for branch requests. We do the comparisons in
coordinates for an integral basis, to take advantage of the real
colength shift identity in the coordinate-raising estimate.
-/

namespace OAI.NumberTheory.BSD.C02.Cart.Engine

open RankCircuits
open Sampler Bell RingPrism
open scoped NumberField

variable {p : Nat.Primes} (P : RingPrism p) {α : Type}
  {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  (b : Module.Basis ι ℤ (𝓞 K))

/-- The expression from a complementary-factor conversion. -/
@[expose] def rect [Timbre] (k : ℕ) (c : P.T K)
    (x : Plane) (f : α → 𝓞 K) (U : Pane) (d : ℝ) : Bell p (α → Cp p) :=
  record p f (loc x) *
    ∏ l, dc x (fun a => P.map (Over.coord b l (c * Over.ofR P.R (f a)))) k U d

/-- Coordinate cell probes. -/
@[expose] def digitCoords [Timbre] (p : Nat.Primes) (k : ℕ)
    (x : Plane) (f : α → 𝓞 K) (U : Pane) (d : ℝ) : Bell p (α → Cp p) :=
  record p f (loc x) *
    ∏ l, dc x (fun a => (b.repr (f a) l : Ainf p)) k U d

private def coord : P.T K ≃ₗ[P.R] (ι → P.R) :=
  (b.baseChange P.R).equivFun

private lemma coord_apply (x : P.T K) (l : ι) :
    coord P b x l = Over.coord b l x := by
  rw [Over.coord_apply, coord, Module.Basis.equivFun_apply]

private def letters (z : 𝓞 K) : ι → P.R :=
  coord P b (Over.ofR P.R z)

private def rectRows (k : ℕ) (c : P.T K) (l : ι) : P.Row (ι → P.R) where
  k := k
  y := (Over.coord b l).comp
    ((LinearMap.mulLeft P.R c).comp (coord P b).symm.toLinearMap)

private lemma rectRows_y (k : ℕ) (c : P.T K) (l : ι) (z) :
    (rectRows P b k c l).y z = Over.coord b l (c * (coord P b).symm z) :=
  rfl

private lemma basket_rect [Timbre] (k : ℕ) (c : P.T K)
    (x : Plane) (f : α → 𝓞 K) (U d) :
    basket P x f (letters P b) U (rectRows P b k c) (fun _ => d) =
    rect P b k c x f U d := by
  simp only [basket, ask, rectRows_y, letters, LinearEquiv.symm_apply_apply]
  rfl

private lemma basket_coords [Timbre] (k : ℕ) (x : Plane) (f : α → 𝓞 K) (U d) :
    basket P x f (letters P b) U (P.unitRows k) (fun _ => d) =
    digitCoords b p k x f U d := by
  have e (l) (z : 𝓞 K) : P.map ((P.unitRows k l).y (letters P b z)) = ↑(b.repr z l) := by
    change P.map (letters P b z l) = _
    rw [letters, coord_apply, Over.coord_ofR, map_intCast]
  simp only [basket, ask, e]
  rfl

variable [BoxFacts]
variable {P} {v : FinEmb K p} {B : BranchPacket P v} {i : WPrism.Node K P.J}
  {m k N : ℕ} {c : P.T K}

private lemma rowKer_rect (hc : B.RectComp i m k c N) {n} (hn : n ≤ N) :
    P.rowKer (rectRows P b k c) (fun _ => n) =
      (B.kernelB i m n).comap (coord P b).symm.toLinearMap := by
  ext
  rw [mem_rowKer, Submodule.mem_comap, B.mem_kernelB b hc hn]
  rfl

private lemma col_rect (hc : B.RectComp i m k c N) {d : ℝ} (hd : d ≤ N * P.μ) :
    P.col (rectRows P b k c) (fun _ => d) = m * d⁺ := by
  rw [← P.mean_steps d, ← intervalIntegral.integral_const_mul]
  apply mean_eq
  intro t ht
  have hn := le_trans (P.rnd_mono le_rfl hd) (P.rnd_steps ht N).le
  rw [snapKer, rowKer_rect b hc hn, dlen_comap,
    Submodule.map_top, LinearMap.range_eq_top.mpr (coord P b).symm.surjective,
    (B.dLen_kernelB ..).2, mul_assoc]

private lemma col_rect_coords (hc : B.RectComp i m m c N)
    {d h : ℝ} (hd : d ≤ N * P.μ) (hh : 0 ≤ h) :
    P.col (Sum.elim (rectRows P b m c) (P.unitRows m))
        (Sum.elim (fun _ => d) (fun _ => h)) =
      m * (d - h)⁺ + (Nat.card ι * (m : ℝ)) * h := by
  have e := P.col_shift_avg m (rectRows P b m c) (fun _ => d - h) (fun _ => le_rfl) hh
  simp_rw [sub_add_cancel] at e
  rw [e, col_rect b hc ((sub_le_self d hh).trans hd)]

variable [Timbre] [Finite α]

theorem budget_rect (hc : B.RectComp i m k c N) (x : Plane) (f : α → 𝓞 K) (U : Pane)
    {a d : ℝ} (ad : a ≤ d) (hd : d ≤ N * P.μ) :
    Budget (rect P b k c x f U a) (rect P b k c x f U d)
      (m * (d⁺ - a⁺) * U.mass) := by
  rw [← basket_rect, ← basket_rect, mul_sub, ← col_rect b hc hd,
    ← col_rect b hc (ad.trans hd)]
  exact budget_basket _ _ _ _ _ _ _ _ _ (fun _ _ => P.snapKer_anti _ (fun _ => ad) _)

/-- Upgrade all coordinates given the (rectangular conversion of
the) branch probe. On the available depth interval, save m digits. -/
theorem budget_coords_rect (hc : B.RectComp i m m c N)
    (x : Plane) (f : α → 𝓞 K) (U : Pane)
    {a d : ℝ} (ha : 0 ≤ a) (ad : a ≤ d) :
    Budget (rect P b m c x f U (min d (N * P.μ)) * digitCoords b p m x f U a)
      (digitCoords b p m x f U d)
      (((Nat.card ι * (m : ℝ) - m) * (d-a) + m * (d - N * P.μ)⁺) * U.mass) := by
  rw [← basket_rect, ← basket_coords P, ← basket_coords P]
  let h := min d (N * P.μ)
  let r := Sum.elim (rectRows P b m c) (P.unitRows m)
  let ds (z : ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun _ => h) (fun _ => z)
  have mono : ds a ≤ ds d := by
    rintro (i|i)
    · exact le_rfl
    · exact ad
  have q := budget_basket P x f (letters P b) U r (ds a) r (ds d)
    (fun _ _ => P.snapKer_anti r mono _)
  unfold r ds at q
  have hd : h ≤ N * P.μ := min_le_right ..
  rw [basket_elim,basket_elim,
    col_rect_coords b hc hd ha, col_rect_coords b hc hd (ha.trans ad)] at q
  refine (q.right (le_mul_of_one_le_left' (carries_basket ..).pos)).mono
    (mul_le_mul_of_nonneg_right ?_ U.mass_nonneg)

  rw [posPart_eq_zero.mpr (sub_nonpos.mpr (show h ≤ d from min_le_left ..))]
  have e : (d - N * P.μ)⁺ = d - h := by
    unfold h
    rcases le_total d (N * P.μ) with h|h
    · rw [min_eq_left h, sub_self, posPart_eq_zero.mpr (sub_nonpos.mpr h)]
    · rw [min_eq_right h, posPart_eq_self.mpr (sub_nonneg.mpr h)]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (le_posPart (h-a)) (Nat.cast_nonneg (α := ℝ) m)]

end OAI.NumberTheory.BSD.C02.Cart.Engine
