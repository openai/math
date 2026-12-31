module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.PGPath.Path
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Band
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.HasPG
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Triangle

/-!
Raw price operations in the coupon proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Real Filter Tensor
open Tri

variable {F S D R C C' C'' : Type} [Field F]
variable (u : RawX F S) (fmt : Format S D) (k : ℝ)

/-- Collected raw price laws with reserve width k over fmt. -/
structure Desk : Prop where
  law : u.Law .trivial
  pg : u.HasPG
  width : ∃ p, u.Reserve p k ∧ ↑fmt.support ⊆ p

variable [Fintype D] [Fintype R] [Fintype C]

/-- Cost of adjoining a moved, discounted copy. -/
def cost (X : Tri F R D C) (τ : Equiv.Perm R) (t : ℝ) : ℝ :=
  u.val fmt (X.cat ((X.move τ).shift (-t))) - u.val fmt X

/-- Power pressure: cost on a power. -/
def press (J : Type) [Fintype J] [DecidableEq J]
    (X : Tri F R D C) (τ : Equiv.Perm R) (t : ℝ) : ℝ :=
  u.val (.pi fun _ ↦ fmt)
    ((X.pow J).cat (((X.move τ).pow J).shift (-t))) -
    Fintype.card J * u.val fmt X

namespace Desk

variable {u fmt k} (d : Desk u fmt k)
include d

omit [Fintype D] in
theorem nonneg : 0 ≤ k := by
  obtain ⟨_, hr, -⟩ := d.width
  exact hr.nonneg

omit [Fintype D] in
theorem power (J : Type) [Finite J] : Desk u (.pi fun _ : J ↦ fmt) k := by
  obtain ⟨p, hr, h⟩ := d.width
  refine ⟨d.law, d.pg, p, hr, ?_⟩
  intro x hx
  obtain ⟨a, b, he⟩ := Format.mem_support.mp hx
  change ¬ ∀ j, fmt.eqAt x (a j) (b j) at he
  obtain ⟨_, hj⟩ := not_forall.mp he
  exact h (Format.mem_support.mpr ⟨_, _, hj⟩)

variable [Fintype C'] [Fintype C'']
variable {X : Tri F R D C} {Y : Tri F R D C'} {Z : Tri F R D C''}

theorem mono (hx : X.Sound) (h : X.Free Y) : u.val fmt X ≤ u.val fmt Y := by
  obtain ⟨M, hm, hs⟩ := h
  rw [← add_zero (u.val fmt Y)]
  refine d.law.col_le fmt (hx.col hm) hx M hm 0 fun i j ↦ ?_
  by_cases he : M i j = 0
  · simp [he]
  · simpa [Tariff.charge_trivial he] using hs i j he

theorem left (hx : X.Sound) (Y : Tri F R D C') :
    u.val fmt X ≤ u.val fmt (X.cat Y) :=
  d.mono hx (.left ..)

theorem reindex (hx : X.Sound) {R' : Type} [Fintype R'] (r : R ≃ R') (c : C ≃ C') :
    u.val fmt (X.reindex r (.refl _) c) = u.val fmt X :=
  d.law.reindex fmt hx _ _ _ _ (.refl _)

theorem move (hx : X.Sound) (τ : Equiv.Perm R) :
    u.val fmt (X.move τ) = u.val fmt X :=
  d.reindex hx τ (.refl _)

theorem shift (hx : X.Sound) (t : ℝ) :
    u.val fmt (X.shift t) = u.val fmt X + t := d.law.shift _ hx t

theorem cat_swap (hx : X.Sound) (Y : Tri F R D C') :
    u.val fmt (X.cat Y) = u.val fmt (Y.cat X) :=
  le_antisymm (d.mono (hx.cat _) (.cat (.right ..) (.left ..)))
    (d.mono (hx.cat_right _) (.cat (.right ..) (.left ..)))

theorem cat_move (hx : X.Sound) (Y : Tri F R D C') (τ : Equiv.Perm R) :
    u.val fmt ((X.move τ).cat (Y.move τ)) = u.val fmt (X.cat Y) := by
  rw [← move_cat, d.move (hx.cat _)]

theorem cat_shift (hx : X.Sound) (Y : Tri F R D C') (s : ℝ) :
    u.val fmt ((X.shift s).cat (Y.shift s)) = u.val fmt (X.cat Y) + s := by
  rw [← shift_cat, d.shift (hx.cat _)]

theorem tree (hx : X.Sound) (hy : Y.Sound) (Z : Tri F R D C'') :
    u.val fmt (X.cat Z) + u.val fmt Y ≤
      u.val fmt (X.cat Y) + u.val fmt (Y.cat Z) + 4*k := by
  obtain ⟨_, hr, h⟩ := d.width
  exact d.law.triangle fmt hr h hx hy

theorem cost_shift (hx : X.Sound) (τ : Equiv.Perm R) (s t : ℝ) :
    cost u fmt (X.shift s) τ t = cost u fmt X τ t := by
  rw [cost, cost, move_shift, shift_shift, add_comm s, ← shift_shift,
      d.cat_shift hx, d.shift hx]
  ring

/-- Triangle twice. Particularly useful when both prices are zero. -/
theorem cost_le (hx : X.Sound) (hy : Y.Sound) (τ : Equiv.Perm R) (t : ℝ) :
    cost u fmt X τ t ≤ cost u fmt Y τ t +
      2 * u.val fmt (Y.cat X) - u.val fmt X - u.val fmt Y + 8*k := by
  have h := d.tree hy ((hy.move τ).shift (-t)) ((X.move τ).shift (-t))
  rw [d.cat_shift (hy.move τ), d.cat_move hy, d.shift (hy.move τ), d.move hy] at h
  unfold cost
  linarith [d.cat_swap hx Y, d.tree hx hy ((X.move τ).shift (-t))]

theorem press_cost (J : Type) [Fintype J] [DecidableEq J]
    (hx : X.Sound) (τ : Equiv.Perm R) (t : ℝ) :
    press u fmt J X τ t =
      cost u (.pi fun _ ↦ fmt) (X.pow J) ((Equiv.refl J).arrowCongr τ) t := by
  rw [press, cost, d.law.pow fmt hx]
  rfl

theorem press_reps (I J : Type) [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
    (hx : X.Sound) (τ : Equiv.Perm R) (t : ℝ) :
    press u fmt J (X.reps I) ((Equiv.refl I).prodCongr τ) t =
      press u fmt J X τ t := by
  have hm : (X.reps I).move ((Equiv.refl I).prodCongr τ) = (X.move τ).reps I := by
    rw [← band_const, move_band, band_const]

  rw [press, press, d.law.reps _ hx, hm]
  congr 1
  let e := Equiv.arrowProdEquivProdArrow J (fun _ ↦ I) (fun _ ↦ C)
  rw [← (d.power J).reindex (((hx.reps I).pow J).cat _)
        (Equiv.arrowProdEquivProdArrow J (fun _ ↦ I) (fun _ ↦ R)) (e.sumCongr e),
      reindex_cat, reindex_shift]
  unfold e
  rw [reps_pow, reps_pow, shift_reps, ← reps_cat,
      (d.power J).reindex (((hx.pow J).cat _).reps _),
      d.law.reps _ ((hx.pow J).cat _)]

/-!
PG path bound comparing pressures of bare and coupon. The curve
discounts exactly the extra columns; its fourth-order tail is crucial.
-/

/-- Approximate triangle step. The array M is dominated by both X and Y. -/
private theorem lower_step {X Y M : Tri F R D C}
    (hm : M.Sound) (hx : X.Sound) (hx₀ : u.val fmt X = 0)
    (hx' : M.Free X) (hy' : M.Free Y) (A : Tri F R D C') :
    u.val fmt (X.cat A) ≤ u.val fmt (Y.cat A) - u.val fmt M + 4*k := by
  linarith [d.tree hx hm A, d.mono (hx.cat M) (.cat (.refl _) hx'),
    d.mono (hm.cat A) (hy'.mono_cat (.refl _))]

omit d [Fintype R] [Fintype C] [Fintype D] in
private theorem lin_pow {J : Type} [Fintype J]
    (χ : C → ℝ) {X Y : Tri F R D C} (q : ℝ)
    (h : X.bump (fun c ↦ q * χ c) = Y) :
    (X.pow J).bump (fun c ↦ q * ∑ j, χ (c j)) = Y.pow J := by
  subst Y
  exact Tri.ext rfl (by ext; simp [Tri.pow, bump, Finset.sum_add_distrib, Finset.mul_sum])

/-- If bare A is dominated by P with extras discounted at q for every q,
and prices on this ray have the given fourth-order bound, then adjoining
the extra columns (at q=0) cannot reduce power pressure too much. -/
theorem curve (J : Type) [Fintype J] [Nonempty J] [DecidableEq J]
    {A : Tri F R D C'} {P : ℝ → Tri F R D C}
    (ha : A.Sound) (ha₀ : u.val fmt A = 0) (hap : ∀ q, A.Free (P q))
    (χ : C → ℝ) (hχ : ∀ c, χ c = 0 ∨ χ c = 1)
    (lin : ∀ q r, (P q).bump (fun c ↦ (q-r) * χ c) = P r)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    (ray : ∀ a ∈ Set.Ioc (0 : ℝ) 1, u.val fmt (P (s * (1/a-2))) ≤ s * (δ^2 * a^4))
    (τ : Equiv.Perm R) (t : ℝ) :
    press u fmt J A τ t ≤ press u fmt J (P 0) τ t +
      4 * √(Fintype.card J) * (s * (2 * δ + 4 * δ^2) + 4*k) + 8*k := by
  have hp (q) : (P q).Sound := by
    obtain ⟨_, h, -⟩ := hap q
    exact ha.col h
  have d' := d.power J
  let fj := Format.pi fun _ : J ↦ fmt
  let n := Fintype.card J
  let f q := u.val fmt (P q)
  let Y q := (P q).pow J
  let X q := (Y q).shift (-(n * f q))

  let L q := u.val fj ((X q).cat (A.pow J))
  let count (c : J → C) := ∑ j, χ (c j)
  let w q (g : ℝ → ℝ) := u.val fj ((Y q).bump (g ∘ count)) - n * f q
  have hy (q) : (Y q).Sound := (hp q).pow _
  have hy₀ (q) : u.val fj (Y q) = n * f q := d.law.pow _ (hp q) J
  have hx (q) : (X q).Sound := (hy q).shift _
  have hx₀ (q) : u.val fj (X q) = 0 := by
    unfold X
    rw [d'.shift (hy q), hy₀, add_neg_cancel]
  have he (q r) : (Y q).bump (fun c ↦ (q-r) * count c) = Y r :=
    lin_pow _ _ (lin q r)
  have path : PGPath n f w L (4*k) := by
    constructor
    · intro q
      apply (d.pg fmt (hp q) Unit J (fun _ ↦ χ) (fun _ ↦ hχ)).single
      intro g
      simp [w, Y, count, Function.comp_def, n, f, fj]
    · intro q r
      change u.val fj ((Y q).bump (fun c ↦ _ * count c)) - _ = _
      rw [he, hy₀, mul_sub]
    · intro q r g hg hg'
      let M := ((Y q).bump (g ∘ count)).shift (-(n * f q))
      have hm := (hy q).bump (g ∘ count)
      have hw : w q g = u.val fj M := (d'.shift hm _).symm
      rw [hw]
      refine d'.lower_step (hm.shift _) (hx q) (hx₀ q) ?_ ?_ _
      · refine .same rfl fun c ↦ ?_

        exact add_le_add_left (add_le_of_nonpos_right (hg _)) _
      · unfold X
        rw [← he q r]
        refine .same rfl fun c ↦ ?_
        simp only [Tri.shift, bump, Function.comp_apply]
        linarith only [hg' (count c)]
  have hf (q) : 0 ≤ f q := ha₀ ▸ d.mono ha (hap q)
  have hl (q) : L q ≤ n * f q := by
    rw [← hy₀]
    exact d'.mono ((hx q).cat _)
      (.cat ((Free.refl _).down (neg_nonpos.mpr (by have := hf q; positivity))) ((hap q).pow J))
  have h := path.ray Fintype.card_pos hs hδ (by have := d.nonneg; positivity) hl hf (by
    intro a ha
    rw [show s / a - s - s = s * (1 / a - 2) by ring]
    exact ray a ha)
  rw [d.press_cost J ha, d.press_cost J (hp 0)]
  refine (d'.cost_le (ha.pow J) (hx 0) _ _).trans ?_
  rw [hx₀, d.law.pow _ ha, ha₀, mul_zero, sub_zero, sub_zero, d'.cost_shift (hy 0)]
  gcongr ?_ + _
  gcongr _ + ?_
  change 2 * L 0 ≤ 4 * √n * _
  linarith only [h]

end Desk
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
