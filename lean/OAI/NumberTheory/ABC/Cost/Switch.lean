module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Flat.Cap Filter Topology
open Real (log)
open scoped Classical

variable {K X I : Type} [Field K] [Finite X] [Fintype I] [DecidableEq I]
  {v : AbsoluteValue K ℝ} (p : PlanePrice v)
  {L : Layout Plane X} {a b c : Plane}

/-- The basic restriction: adjoining the two wires estimates the
filtered tensor times an independent shared catalyst label. -/
private lemma switch
    {T U : X → K} {f g h : X → I}
    (hf : L.At a f) (hg : L.At b g) (hh : L.At c h)
    (he : ∀ x, T x ≠ 0 → f x = g x)
    (hU : ∀ x, U x = if f x = h x then T x else 0)
    {J : Finset ℕ} (hJ : J ⊆ Finset.range (Fintype.card I)) (free : ThreeAPFree (J : Set ℕ)) :
    let W := Fin (3 * Fintype.card I)
    p.val L U + p.val (Layout.shared ![a, b, c] J) (shared (Fin 3) J K) ≤
    p.val L T + (p.val (Layout.wire a c W) (wire W K) +
      p.val (Layout.wire b c W) (wire W K)) := by
  intro W
  let e := Fintype.equivFin I
  have bound (j : J) := Finset.mem_range.mp (hJ j.property)
  let m (x : I) (j : J) : W := ⟨(e x).val + j.val, by have := bound j; omega⟩
  let n (x : I) (j : J) : W := ⟨(e x).val + 2 * j.val, by have := bound j; omega⟩
  have match_iff (x y : I) (j : Fin 3 → J) :
      (m x (j 0) = m y (j 2) ∧ n x (j 1) = n y (j 2)) ↔ x = y ∧ ∀ a b, j a = j b := by
    constructor
    · simp only [m, n, W, Fin.mk.injEq]
      rintro ⟨hm, hn⟩
      have hj := free (j 0).property (j 1).property (j 2).property (by omega)
      have all (a) : j a = j 0 := by
        apply Subtype.ext
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> omega
      exact ⟨e.injective (Fin.ext (by omega)), fun a b => (all a).trans (all b).symm⟩
    · rintro ⟨rfl, hj⟩
      rw [hj 0 2, hj 1 2]
      exact ⟨rfl, rfl⟩
  -- Decode output indices into the input indices (coordinate restriction).
  let pull (z : X × (Fin 3 → J)) := (z.1,
    (m (f z.1) (z.2 0), m (h z.1) (z.2 2)),
    (n (g z.1) (z.2 1), n (h z.1) (z.2 2)))
  simp only [← p.val_tmul]
  refine p.val_le_of_pull (f := pull) ?_ ?_
  · rintro s x y ⟨hxy, hj⟩
    refine ⟨hxy, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro rfl; exact congrArg₂ m (hf _ _ hxy) (hj 0 rfl)
    · rintro rfl; exact congrArg₂ m (hh _ _ hxy) (hj 2 rfl)
    · rintro rfl; exact congrArg₂ n (hg _ _ hxy) (hj 1 rfl)
    · rintro rfl; exact congrArg₂ n (hh _ _ hxy) (hj 2 rfl)
  · rintro ⟨x, j⟩
    by_cases hx : T x = 0
    · simp [pull, hU, hx]
    · simp only [tmul_apply, pull, hU, shared, wire, ← he x hx,
        mul_ite, mul_one, mul_zero, ← ite_and]
      exact if_congr (and_comm.trans ((match_iff _ _ _).symm.trans and_comm)) rfl rfl

variable [Nonempty I]

private lemma switch_estimate
    {T U : X → K} {f g h : X → I}
    (hf : L.At a f) (hg : L.At b g) (hh : L.At c h)
    (he : ∀ x, T x ≠ 0 → f x = g x)
    (hU : ∀ x, U x = if f x = h x then T x else 0) :
    let r := log (Fintype.card I)
    let w := Flat.width {a, b, c}
    p.val L U + (↑(w * (r - 4 * √r)) : WithBot ℝ) ≤
    p.val L T + (↑((dist a c + dist b c) * (log 3 + r)) : WithBot ℝ) := by
  intro r w
  obtain ⟨J, hJ, card, free⟩ := rothNumberNat_spec (Fintype.card I)
  have bound : (Fintype.card I : ℝ) * Real.exp (-4 * √r) ≤ J.card :=
    card ▸ Behrend.roth_lower_bound
  have hpos : 0 < (J.card : ℝ) := lt_of_lt_of_le (by positivity) bound
  have lower : r - 4 * √r ≤ log J.card := by
    have := Real.log_le_log (by positivity) bound
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_exp, neg_mul] at this
  have : Nonempty (J : Type) :=
    (Finset.card_pos.mp (by exact_mod_cast hpos)).to_subtype
  refine le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_left lower (p.width_nonneg _ (by simp))))) ?_
  have img : Finset.univ.image ![a, b, c] = {a, b, c} := by simp [Fin.univ_succ]
  have : NeZero (3 * Fintype.card I) := ⟨by positivity⟩
  have sw := switch p hf hg hh he hU hJ free
  dsimp only at sw
  rw [p.val_shared, p.val_wire, p.val_wire, img, width_pair, width_pair,
      ← WithBot.coe_add, ← add_mul] at sw
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (by positivity : (Fintype.card I : ℝ) ≠ 0)] using sw

private lemma sublinear {x A B : ℝ} (h : ∀ n : ℕ, n * x ≤ A + B * √(n : ℝ)) :
    x ≤ 0 := by
  have ha : Tendsto (fun n : ℕ => A / n + B / √(n : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := A)).div_atTop tendsto_natCast_atTop_atTop).add
      ((tendsto_const_nhds (x := B)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine ge_of_tendsto ha ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [show B / √(n : ℝ) = B * √n / n by
    rw [div_eq_div_iff (by positivity) (by positivity),
      mul_assoc, ← sq, Real.sq_sqrt (by positivity)],
    ← add_div, le_div_iff₀' (by positivity)]
  exact h n

/-- Cost of imposing an equality `f = h` on an array, where label `f`
is available at two sites `a,b` on its support, and label `h` is at site `c`.

In particular one can adjoin a dummy leg at `c` (constant tensor factor),
and impose that its index is `f`; this copies `f` from `a,b` to `c`. -/
public theorem copy_filter_bound
    {T U : X → K} {f g h : X → I}
    (hf : L.At a f) (hg : L.At b g) (hh : L.At c h)
    (he : ∀ x, T x ≠ 0 → f x = g x)
    (hU : ∀ x, U x = if f x = h x then T x else 0) :
    p.val L U ≤ p.val L T +
      (↑((dist a c + dist b c - dist a b) / 2 * log (Fintype.card I)) : WithBot ℝ) := by
  by_cases hu : U = 0
  · simp [hu]
  have ht : T ≠ 0 := by
    rintro rfl
    exact hu (funext fun x => by simp [hU])
  let w := Flat.width {a, b, c}
  let r := log (Fintype.card I)
  let d := dist a c + dist b c
  rw [p.val_eq_real _ ht, p.val_eq_real _ hu, ← WithBot.coe_add,
      WithBot.coe_le_coe,
      show (dist a c + dist b c - dist a b) / 2 = d - w by
        dsimp only [d, w]
        rw [width_triangle, perim3, dist_comm c a]; ring,
      ← sub_nonpos]
  refine sublinear (A := d * log 3) (B := w * 4 * √r) fun n => ?_
  have at_n {a : Plane} {f : X → I} (hf : L.At a f) :
      (L.pow n).At a (fun x => f ∘ x) :=
    fun _ _ h => funext fun i => hf _ _ (h i)
  have he_n (x) (hx : tpow T n x ≠ 0) : f ∘ x = g ∘ x := by
    simp [tpow, Finset.prod_eq_zero_iff] at hx
    exact funext fun i => he _ (hx i)
  have hU_n (x) : tpow U n x = if f ∘ x = h ∘ x then tpow T n x else 0 := by
    split
    · rename_i eq
      rw [tpow_apply, tpow_apply]
      exact Finset.prod_congr rfl fun i _ =>
        (hU _).trans (ite_eq_left (congrFun eq i))
    · rename_i ne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
      rw [tpow_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hU _).trans (ite_eq_right hi))
  have sw := switch_estimate p (at_n hf) (at_n hg) (at_n hh) he_n hU_n
  dsimp only at sw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
      Real.sqrt_mul (Nat.cast_nonneg _),
      p.val_tpow, p.val_tpow, p.val_eq_real _ ht, p.val_eq_real _ hu,
      ← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add, ← WithBot.coe_add,
      WithBot.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at sw
  linarith only [sw]

end OAI.NumberTheory.ABC.Cost
