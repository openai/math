module

public import OAI.NumberTheory.BSD.C02.Landing.Show
public import OAI.NumberTheory.BSD.C02.MatMore
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

/-!
# Wing of an integral matrix and rank-bearing join

`wing M s` uses shear columns at score s, with a complementary
block at score zero. We calculate the join with `wing 0 s` on a
diagonalized matrix.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02

open Landing HeckeWeil.AR HeckeWeil.T Filter
open scoped Classical

universe u
variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K}
variable {A B C : Row I}

namespace Landing.Respects

theorem pair {M : Mat a B A} {N : Mat a C A} {p : Pitch A} {q : Pitch B} {r : Pitch C}
    (hm : Respects M p q) (hn : Respects N p r) :
    Respects (M.pair N) p (q.sum r) := by
  intro ε hε
  filter_upwards [hm ε hε, hn ε hε] with i hi hi' j k
  cases j
  · exact hi _ _
  · exact hi' _ _

theorem copair {M : Mat a C A} {N : Mat a C B} {p : Pitch A} {q : Pitch B} {r : Pitch C}
    (hm : Respects M p r) (hn : Respects N q r) :
    Respects (M.copair N) (p.sum q) r := by
  intro ε hε
  filter_upwards [hm ε hε, hn ε hε] with i hi hi' j k
  cases k
  · exact hi _ _
  · exact hi' _ _

theorem zero {p : Pitch A} {q : Pitch B} : Respects (0 : Mat a B A) p q := by
  intro ε hε
  simp

theorem one {p : Pitch A} : Respects (1 : Mat a A A) p p := respects_one fun _ _ => le_rfl

theorem neg {M : Mat a B A} {p : Pitch A} {q : Pitch B} (hm : Respects M p q) :
    Respects (-M) p q := by simpa [Respects, a.scalar_neg] using hm

private theorem of_diag {M : Mat a A A} {p q : Pitch A} {z : (i : I) → A i → K}
    (h : ∀ i, M i = Matrix.diagonal (z i))
    (hb : ∀ i j, (a.tariff i).scalar (z i j) ≤ ↑(q i j - p i j)) :
    Respects M p q := by
  intro ε hε
  filter_upwards with i j k
  rw [h, Matrix.diagonal_apply]
  split
  · subst k; exact (hb i j).trans (WithBot.coe_le_coe.mpr (le_add_of_nonneg_right hε.le))
  · simp

end Landing.Respects

namespace Landing

/-- After diagonalization, the gain on target column z. -/
def gain (t : Tariff K) (z : K) (s : ℝ) : ℝ :=
  if z = 0 then 0 else max (s + t.lam * Real.log (t.abv z)) 0

theorem gain_nonneg (t : Tariff K) (z : K) (s : ℝ) : 0 ≤ gain t z s := by
  unfold gain; split
  · exact le_refl _
  · exact le_max_right ..

theorem gain_le {t : Tariff K} {z : K} (h : t.scalar z ≤ 0) (s : ℝ) :
    gain t z s ≤ max s 0 := by
  unfold gain; split
  · exact le_max_right ..
  · rename_i hn
    rw [t.scalar_of_ne hn, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
    exact max_le_max (add_le_of_nonpos_right h) le_rfl

private theorem gain_up (t : Tariff K) (z : K) (s : ℝ) :
    t.scalar z ≤ ↑(gain t z s - s) := by
  unfold gain; split
  · subst z; simp
  · rw [t.scalar_of_ne (by assumption), WithBot.coe_le_coe]
    exact le_sub_iff_add_le'.mpr (le_max_left ..)

private theorem gain_split (t : Tariff K) (z : K) (s : ℝ) :
    ∃ x y : K, z * x + y = 1 ∧
      t.scalar x ≤ ↑(s - gain t z s) ∧ t.scalar y ≤ ↑(0 - gain t z s) := by
  rcases (gain_nonneg t z s).eq_or_lt with h|h
  · exact ⟨0,1, by simp [← h]⟩
  unfold gain at *
  split
  · rename_i hz; rw [ite_eq_left hz] at h; exact (lt_irrefl _ h).elim
  · rename_i hn
    rw [ite_eq_right hn, lt_max_iff] at h
    rw [max_eq_left ((h.resolve_right (lt_irrefl _)).le)]
    refine ⟨z⁻¹, 0, by simp [hn], ?_, by simp⟩
    rw [t.scalar_of_ne (inv_ne_zero hn), WithBot.coe_le_coe, map_inv₀, Real.log_inv]
    exact le_of_eq (by ring)

private theorem diag_mat {p q : Pitch A} {x : (i : I) → A i → K}
    (h : ∀ i j, (a.tariff i).scalar (x i j) ≤ ↑(q i j - p i j)) :
    ∃ X : Mat a A A, (∀ i, X i = Matrix.diagonal (x i)) ∧ Respects X p q := by
  obtain ⟨C,hp⟩ := p.bdd
  obtain ⟨D,hq⟩ := q.bdd
  refine ⟨⟨fun i => Matrix.diagonal (x i), D+C, ?_⟩, fun _ => rfl,
    Respects.of_diag (fun _ => rfl) h⟩
  intro d hd
  filter_upwards with i j k
  rw [Matrix.diagonal_apply]
  split
  · exact (h i j).trans (WithBot.coe_le_coe.mpr ((add_le_add
      ((le_abs_self _).trans (hq i j)) ((neg_le_abs _).trans (hp i j))).trans hd.le))
  · simp

private theorem right_inverse {M : Mat a A A} (s : ℝ)
    {z : (i : I) → A i → K} (hm : ∀ i, M i = Matrix.diagonal (z i))
    {p : Pitch A} (hp : ∀ i j, p i j = gain (a.tariff i) (z i j) s) :
    ∃ X Y : Mat a A A, Respects X p (.const A s) ∧ Respects Y p 0 ∧ M * X + Y = 1 := by
  choose x y he hx hy using fun i j => gain_split (a.tariff i) (z i j) s
  obtain ⟨X,hX,rX⟩ := diag_mat (p := p) (q := Pitch.const A s) (a := a) (x := x)
    (fun i j => by rw [hp]; exact hx i j)
  obtain ⟨Y,hY,rY⟩ := diag_mat (p := p) (q := 0) (a := a) (x := y)
    (fun i j => by rw [hp]; exact hy i j)
  refine ⟨X,Y,rX,rY, Mat.ext fun i => ?_⟩
  rw [Mat.add_apply, Mat.mul_apply, Mat.one_apply, hm, hX, hY,
    Matrix.diagonal_mul_diagonal]
  ext j k
  simp [Matrix.diagonal_apply, Matrix.one_apply]
  split
  · exact he i j
  · simp

def liftPitch (A B : Row I) (s : ℝ) : Pitch (A+B) :=
  (Pitch.const A s).sum (0 : Pitch B)

private theorem cols_eq (M X Y : Mat a A A) (h : M * X + Y = 1) :
    (1 : Mat a (A+A) (A+A)) =
    (Change.lower M).hom * (((0 : Mat a A A).copair X).pair ((0 : Mat a A A).copair Y)) +
      ((1 : Mat a A A).copair (-X)).pair 0 := by
  rw [Change.lower_hom]
  apply Mat.pair_ext
  · rw [Mat.mul_add, ← Mat.mul_assoc, Mat.fst_mul_pair, Mat.fst_mul_pair, Mat.fst_mul_pair]
    apply Mat.copair_ext <;> simp [Mat.add_mul, Mat.fst]
  · rw [Mat.mul_add, ← Mat.mul_assoc, Mat.snd_mul_pair, Mat.snd_mul_pair,
      Mat.copair_mul_pair, Mat.mul_copair]
    apply Mat.copair_ext <;> simp [Mat.add_mul, Mat.snd, h]

end Landing

namespace WOps
variable [CharZero K] [a.Air] {D : Catalog S}
variable (W : WOps a D) (R : Rack D)

/-- Scored shear columns. -/
def wing (M : Mat a B A) (s : ℝ) : W R (A+B) :=
  W.showcase R (.lower M) (liftPitch A B s)

variable [WCore W]

theorem wing_zero (A B : Row I) (s : ℝ) :
    W.wing R (0 : Mat a B A) s = W.steps R (liftPitch A B s) := by
  rw [wing, Change.lower_zero, showcase_refl]

theorem wing_shift (h : Row.Match a.U A B) (M : Mat a B A) (s : ℝ) :
    W.wing R M s = W.act (.lower M) (W.sum h (shift 0 s) 0) := by
  rw [wing, showcase, liftPitch, W.steps_sum R h, steps_const, steps_zero]

/-- If the matrix is uniformly deep, this wing reads just like the axis. -/
theorem wing_flat (M : Mat a B A) {s : ℝ} (h : M.Weigh (-s)) :
    W.wing R M s = W.wing R (0 : Mat a B A) s := by
  have hr : Respects M (Pitch.const A s) 0 := by
    intro ε hε
    simpa using h (-s + ε) (lt_add_of_pos_right _ hε)
  rw [wing, wing, Change.lower_zero]
  apply le_antisymm
  · apply W.showcase_le
    rw [Change.refl_inv, Mat.one_mul, Change.lower_hom]
    exact .pair (.copair .one .zero) (.copair hr .one)
  · apply W.showcase_le
    rw [Change.refl_hom, Mat.mul_one, Change.lower_inv]
    exact .pair (.copair .one .zero) (.copair hr.neg .one)

theorem wing_sup_diag (M : Mat a A A) (s : ℝ)
    {z : (i : I) → A i → K} (hm : ∀ i, M i = Matrix.diagonal (z i))
    {p : Pitch A} (hp : ∀ i j, p i j = gain (a.tariff i) (z i j) s) :
    W.wing R M s ⊔ W.wing R (0 : Mat a A A) s =
      W.steps R ((Pitch.const A s).sum p) := by
  rw [wing, wing, Change.lower_zero, ← showcase_refl]
  apply le_antisymm
  · have hp' i j : (0 : Pitch A) i j ≤ p i j := by rw [hp]; exact gain_nonneg ..
    apply sup_le
    · apply W.showcase_le
      rw [Change.refl_inv, Mat.one_mul, Change.lower_hom]
      exact .pair (.copair .one .zero) (.copair
        (Respects.of_diag hm (fun i j => by rw [hp]; exact gain_up ..))
        (respects_one hp'))
    · apply W.showcase_mono
      refine Eventually.of_forall fun i j => ?_
      cases j
      · exact le_rfl
      · exact hp' i _
  · obtain ⟨X,Y,hx,hy,h⟩ := right_inverse s hm hp
    exact W.showcase_le_sup R _ _ _
      (.pair (.copair .zero hx) (.copair .zero hy))
      (.pair (.copair .one hx.neg) .zero)
      (by rw [Change.refl_hom, Mat.one_mul]; exact cols_eq M X Y h)

theorem wing_act (M N : Mat a A A) (s : ℝ) {g h : Change a A A}
    (hg : g.Integral) (hh : h.Integral) (he : h.hom * M = N * g.hom) :
    W.act (g.sum h) (W.wing R M s) = W.wing R N s := by
  have e : (Change.lower M).trans (g.sum h) = (g.sum h).trans (Change.lower N) := by
    apply Change.ext
    rw [Change.trans_hom, Change.trans_hom, Change.lower_hom, Change.lower_hom,
      Change.sum_hom, Mat.block_mul_pair, Mat.pair_mul, Mat.copair_mul_block,
      Mat.mul_copair, Mat.mul_copair, Mat.copair_mul_block, he]; simp
  have hr : Row.Match a.U A A := .refl A
  rw [W.wing_shift R hr, W.wing_shift R hr, ← W.act_trans, e, W.act_trans,
    W.act_sum _ _ hr hr, W.act_shift, W.act_zero R hg, W.act_zero R hh]

theorem wing_sup_len (M N : Mat a A A) (s : ℝ) {g h : Change a A A}
    (hg : g.Integral) (hh : h.Integral) (he : h.hom * M = N * g.hom)
    {z : (i : I) → A i → K} (hn : ∀ i, N i = Matrix.diagonal (z i))
    {p : Pitch A} (hp : ∀ i j, p i j = gain (a.tariff i) (z i j) s) :
    len (W.wing R M s ⊔ W.wing R (0 : Mat a A A) s) =
      (s + len (W.steps R p)) / 2 := by
  have e (x : W R (A+A)) : len x = len (W.act (g.sum h) x) := by
    rw [WCore.len_act, W.act_zero R (hg.sum hh), len_zero, add_zero]
  rw [e, W.act_sup, W.wing_act R _ _ _ hg hh he,
    W.wing_act R 0 0 _ hg hh (by simp), W.wing_sup_diag R N s hn hp,
    W.steps_sum R (.refl _), WCore.len_sum, W.steps_const,
    Row.prop_self, len_shift, len_zero, WAlgebra.rate_one]
  ring

open scoped BigOperators

private theorem liftPitch_mean (A B : Row I) (s : ℝ) (i : I) (f : ℝ → ℝ)
    (h0 : f 0 = 0) :
    (𝔼 j, f (liftPitch A B s i j)) =
      (Fintype.card (A i) / (Fintype.card (A i) + (Fintype.card (B i) : ℝ))) * f s := by
  change (𝔼 j : A i ⊕ B i, f (Sum.elim (fun _ => s) (fun _ => 0) j)) = _
  simp [Finset.expect_eq_sum_div_card, Fintype.sum_sum_type, h0, div_mul_eq_mul_div]

theorem showcase_wing {g : Change a (A+B) C} (hg : g.Integral)
    {s : ℝ} (hs : 0 ≤ s) {d : ℝ}
    (hd : ∀ i, (Fintype.card (A i) : ℝ) /
      (Fintype.card (A i) + Fintype.card (B i)) = d) :
    let x := W.showcase R g (liftPitch A B s)
    0 ≤ x ∧ x ≤ shift 0 s ∧ len x = d * s ∧ dist 0 x ^ 2 = d * s^2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← W.showcase_zero R hg]
    apply W.showcase_mono
    filter_upwards with i j
    cases j
    · exact hs
    · exact le_rfl
  · rw [← W.showcase_const R hg s]
    apply W.showcase_mono
    filter_upwards with i j
    cases j
    · exact le_rfl
    · exact hs
  · refine tendsto_nhds_unique (W.showcase_len R hg _) (tendsto_const_nhds.congr fun i => ?_)
    rw [liftPitch_mean _ _ _ _ (fun x => x) rfl, hd]
  · rw [← W.showcase_zero R hg]
    refine tendsto_nhds_unique (W.showcase_dist_sq ..) (tendsto_const_nhds.congr fun i => ?_)
    simp only [Pitch.sub_apply, Pitch.zero_apply, sub_zero]
    rw [liftPitch_mean _ _ _ _ (fun x => x^2) (by simp), hd]

/-- The complementary target axis sums with wing to the full shift. -/
theorem wing_sup_target {M : Mat a B A} (hm : M.Integral) {s : ℝ} (hs : 0 ≤ s) :
    W.wing R M s ⊔ W.steps R ((0 : Pitch A).sum (.const B s)) = shift 0 s := by
  let p := (0 : Pitch A).sum (.const B s)
  have hr : Respects M 0 (.const B s) :=
    respects_of_high hm (Eventually.of_forall fun _ _ _ _ => hs)
  have e : W.steps R p = W.showcase R (.lower M) p := by
    rw [← showcase_refl]
    apply le_antisymm
    · apply W.showcase_le
      rw [Change.refl_hom, Mat.mul_one, Change.lower_inv]
      exact .pair (.copair .one .zero) (.copair hr.neg .one)
    · apply W.showcase_le
      rw [Change.refl_inv, Mat.one_mul, Change.lower_hom]
      exact .pair (.copair .one .zero) (.copair hr .one)
  have e' : max (liftPitch A B s) p = Pitch.const _ s := by
    ext i j
    cases j
    · exact max_eq_left hs
    · exact max_eq_right hs
  rw [wing, e, ← showcase_max, e', W.showcase_const R (Change.integral_lower hm)]

end WOps
end OAI.NumberTheory.BSD.C02
