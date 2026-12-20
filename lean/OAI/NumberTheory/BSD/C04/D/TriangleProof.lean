module

public import OAI.NumberTheory.BSD.C04.D.Triangle
import OAI.NumberTheory.HeckeWeil.AR.Gap
import OAI.NumberTheory.BSD.C13.CashRat
import OAI.NumberTheory.BSD.C04.Herm.RankOne
import OAI.NumberTheory.BSD.C04.D.Rank
import OAI.NumberTheory.BSD.C04.Herm.SplitInv

open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.BSD.CashRat

namespace OAI.NumberTheory.BSD.C04

noncomputable section

/-! Mesh estimate -/

-- A one-sided exponent-two bound on an interval implies antitonicity.
private theorem quadratic_nonincrease {T : ℚ} (hT : 0 ≤ T) (f : ℚ → ℝ) (C : ℝ)
    (h : ∀ x y : ℚ, 0 ≤ x → x ≤ y → y ≤ T →
      f y - f x ≤ C * ((y:ℝ) - x)^2) :
    f T ≤ f 0 := by
  have bound (n : ℕ) (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
      2 ^ n * (f y - f x) ≤ C * ((y:ℝ) - x)^2 := by
    induction n generalizing x y with
    | zero =>
      rw [pow_zero, one_mul]
      exact h x y hx hxy hy
    | succ n ih =>
      have h₁ : x ≤ (x+y)/2 := by cash only [hxy]
      have h₂ : (x+y)/2 ≤ y := by cash only [hxy]
      rw [pow_succ]
      cash only [ih _ _ hx h₁ (h₂.trans hy), ih _ _ (hx.trans h₁) h₂ hy]
  by_contra! he
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((C * (T:ℝ)^2) / (f T - f 0)) one_lt_two
  cash only [he, hn, bound n _ _ le_rfl hT le_rfl]

variable {L : Type*} [RankLat L]

private theorem increase_le {c x y z : L} (h : x ≤ y) (hc : c ≤ x ⊔ z) :
    len (y ⊓ c) - len (x ⊓ c) ≤ len (y ⊓ z) - len (x ⊓ z) := by
  have hle : x ⊔ c ≤ x ⊔ z := sup_le le_sup_left hc
  have hh := gap_anti_right y hle
  rw [gap_eq_sup, gap_eq_sup, ← sup_assoc, ← sup_assoc, sup_eq_left.mpr h] at hh
  cash only [hh, len_val x c, len_val y c, len_val x z, len_val y z]

private theorem triangle_len_le {T : ℚ} (hT : 0 ≤ T) (U V : ℚ → L)
    (hU : U 0 = ⊥) (hV : V 0 = ⊥)
    (monoU : ∀ x y, 0 ≤ x → x ≤ y → U x ≤ U y)
    (K : ℝ)
    (sq : ∀ x y, x ∈ Set.Icc 0 T → y ∈ Set.Icc 0 T →
      len (U x ⊓ V y) = K * x * y / 16)
    (c : L) (hc : ∀ x, 0 ≤ x → x ≤ T → c ≤ U x ⊔ V (T-x)) :
    len c ≤ K * (T:ℝ)^2 / 32 := by
  let f (x : ℚ) := len (U x ⊓ c) + K * ((T:ℝ) - x)^2 / 32
  have inc (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
      f y - f x ≤ (K / 32) * ((y:ℝ) - x)^2 := by
    have hxT := hxy.trans hy
    have ht : T-x ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hxT, sub_le_self _ hx⟩
    have hh := increase_le (monoU x y hx hxy) (hc x hx hxT)
    rw [sq y _ ⟨hx.trans hxy, hy⟩ ht, sq x _ ⟨hx, hxT⟩ ht] at hh
    dsimp only [f]
    cash only [hh]
  have hcT : c ≤ U T := by simpa [hV] using hc T hT le_rfl
  simpa [f, inf_eq_right.mpr hcT, hU, len_bot]
    using quadratic_nonincrease hT f _ inc

private theorem triangle_include {T : ℚ} (hT : 0 ≤ T) (U V : ℚ → L)
    (hU : U 0 = ⊥) (hV : V 0 = ⊥)
    (monoU : ∀ x y, 0 ≤ x → x ≤ y → U x ≤ U y)
    (monoV : ∀ x y, 0 ≤ x → x ≤ y → V x ≤ V y)
    (K : ℝ)
    (sq : ∀ x y, x ∈ Set.Icc 0 T → y ∈ Set.Icc 0 T →
      len (U x ⊓ V y) = K * x * y / 16)
    (c : L) (hc : ∀ x, 0 ≤ x → x ≤ T → c ≤ U x ⊔ V (T-x))
    (hcLen : K * (T:ℝ)^2 / 32 ≤ len c)
    {s t : ℚ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = T) :
    U s ⊓ V t ≤ c := by
  have hwin : c = c ⊔ (U s ⊓ V t) := by
    apply eq_of_len le_sup_left
    refine le_trans (triangle_len_le hT U V hU hV monoU K sq _ ?_) hcLen
    intro x hx hxT
    refine sup_le (hc x hx hxT) ?_
    rcases le_total s x with h|h
    · exact inf_le_left.trans ((monoU _ _ hs h).trans le_sup_left)
    · have h' : t ≤ T-x := by cash only [hst, h]
      exact inf_le_right.trans ((monoV _ _ ht h').trans le_sup_right)
  exact sup_eq_left.mp hwin.symm

/-! Tape calculation -/

variable {ι : Type} {pr : Set Nat.Primes}
variable {u v w : Wall ι}

variable [Finite ι]

/-! Determinant calculation -/

private theorem step {A : Herm ι ℚ} (hA : A.PD) (p : ι → ℚ) (t q : ℚ)
    (hq : A⁻¹.quad p = q) (ht : 0 < 1 - t * q) :
    (A - t • Herm.outer p).PD ∧
      (A - t • Herm.outer p).delta = A.delta * (1 - t * q) := by
  have pd : (A - t • Herm.outer p).PD := by
    rcases eq_or_ne p 0 with rfl | hp
    · simpa [Herm.outer_zero] using hA
    rw [hA.pd_sub_outer hp, Herm.span]
    cash only [hA.inv.quad_pos hp, hq, ht]
  refine ⟨pd, ?_⟩
  rw [pd.delta, hA.delta, sub_eq_add_neg, ← neg_smul, Herm.det_add_outer hA.isUnit_det,
    hq, neg_mul, sub_eq_add_neg]

section
variable [DecidableEq ι]

private abbrev axis (i : ι) : ι → ℚ := Pi.single i 1

private theorem axis_step {A : Herm ι ℚ} (hA : A.PD) {i : ι} (hi : A.SplitFour i)
    {x : ℚ} (hx : x ≤ 1.03) :
    (A - x • Herm.outer (axis i)).PD ∧
    (A - x • Herm.outer (axis i)).delta = A.delta * (1 - x * 4⁻¹) := by
  apply step hA
  · rw [Herm.quad_single]
    exact (hi.inv hA.det_pos.ne').diag
  · cash only [hx]

private theorem pair_step {A : Herm ι ℚ} (hA : A.PD) {i j : ι} (hne : i ≠ j)
    {r : ℚ} (hi : A.Split i r) (hj : A.SplitFour j) (hr : 2 ≤ r)
    {t : ℚ} (ht : t ≤ 1.03) :
    (A - t • Herm.outer (axis i + axis j)).delta =
      A.delta * (1 - t * (r⁻¹ + 4⁻¹)) := by
  have hq := (hi.inv hA.det_pos.ne').quad_pair (hj.inv hA.det_pos.ne') hne
  exact (step hA _ t _ hq (by cash only [ht, hr])).2

private theorem mix
    {A : Herm ι ℚ} (hA : A.PD)
    (h : TapeTriangle A u v w)
    (x y : ℚ) (hx : x ∈ Set.Icc 0 1.03) (hy : y ∈ Set.Icc 0 1.03) :
    (A - x • u.sq ℚ - y • v.sq ℚ).delta - (A - x • u.sq ℚ).delta -
      (A - y • v.sq ℚ).delta + A.delta = A.delta * x * y / 16 := by
  rcases h with ⟨i, j, _, hne, hi, hj, rfl, hor⟩
  rw [Wall.sq_wall, Col.sq_eq, Col.vec_axis]
  obtain ⟨hA', he⟩ := axis_step hA hi hx.2
  have hj' := hj.sub_axis_ne hne.symm x
  rcases hor with ⟨rfl, _⟩|⟨rfl, _⟩
  · rw [Wall.sq_wall, Col.sq_eq, Col.vec_axis,
      (axis_step hA' hj' hy.2).2, he,
      (axis_step hA hj hy.2).2]
    cash only
  · rw [Wall.sq_wall, Col.sq_eq, Col.vec_pair hne, Col.vec_axis, Col.vec_axis]
    have hr : 2 ≤ 4-x := by cash only [hx.2]
    rw [pair_step hA' hne (hi.sub_axis x) hj' hr hy.2, he,
      pair_step hA hne hi hj (by norm_num) hy.2]
    cash only [hr]

end

/-- Triangle from the witness rule in split blocks. -/
public theorem WitnessRule.triangle
    {X : State ι} {g : TapeSym ι pr → L} {sp : L → Prop}
    (hw : WitnessRule X g sp)
    (hX : X.Ok)
    (inc_zero : g (.inc 0) = ⊥)
    (inc_sup : ∀ {e e' : TIndex ι pr}, 0 ≤ e → 0 ≤ e' →
      g (.inc (e ⊔ e')) = g (.inc e) ⊔ g (.inc e'))
    (inc_len : ∀ {e : TIndex ι pr}, 0 ≤ e →
      len (g (.inc e)) = X.rank - (X - e.deg).rank)
    (h : TapeTriangle X.1 u v w)
    {s t : ℚ} (hs : 0 < s) (ht : 0 < t) (hsum : s + t ≤ 1.03) :
    g (.wall u s) ⊓ g (.wall v t) ≤ g (.wall w (s+t)) := by
  have hT := add_pos hs ht
  obtain ⟨c, _, hcLen, hcW, hcUV⟩ := hw h _ hT hsum
  have at_zero (r : Wall ι) : g (.wall r 0) = ⊥ := by rw [TapeSym.wall, map_zero, inc_zero]
  have mono (r : Wall ι) (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      g (.wall r x) ≤ g (.wall r y) := by
    have he : 0 ≤ TIndex.wall (pr := pr) r x := (TIndex.wall_nonneg _ _).mpr hx
    have le := TIndex.wall_mono (pr := pr) r hxy
    rw [← sup_eq_right, TapeSym.wall, TapeSym.wall, ← inc_sup he (he.trans le), sup_eq_right.mpr le]
  refine le_trans ?_ hcW
  refine triangle_include hT.le (fun z => g (.wall u z)) (fun z => g (.wall v z))
    (at_zero _) (at_zero _) (mono _) (mono _) X.rank ?_ c hcUV hcLen hs.le ht.le rfl
  intro x y hx hy
  have hu : 0 ≤ TIndex.wall (pr := pr) u x := (TIndex.wall_nonneg _ _).mpr hx.1
  have hv : 0 ≤ TIndex.wall (pr := pr) v y := (TIndex.wall_nonneg _ _).mpr hy.1
  rw [TapeSym.wall, TapeSym.wall, eq_sub_iff_add_eq.mpr (len_val _ _)]
  rw [← inc_sup hu hv, TIndex.wall_sup h.ne_uv hx.1 hy.1, inc_len hu, inc_len hv,
    inc_len (add_nonneg hu hv), map_add, TIndex.deg_wall, TIndex.deg_wall, ← sub_sub]
  simp only [State.rank, Prod.fst_sub, Prod.snd_sub, sub_zero]
  classical
  cash only [mix hX.1 h x y ⟨hx.1, hx.2.trans hsum⟩ ⟨hy.1, hy.2.trans hsum⟩]

end

end OAI.NumberTheory.BSD.C04
