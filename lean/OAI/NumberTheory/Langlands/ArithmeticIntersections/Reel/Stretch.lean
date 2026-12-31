module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Diagram

/-!
# Resampling blocks in ordinary coordinates

Uses a grade-two basis including a compensating replication factor. This avoids
ribbons here, while keeping normalization independent of a for every block,
as required in Paper 1 §64.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open OC Filter
open scoped Topology

variable (s : OC.Scale) (a : PosReal)

/-- The coarse matrix index for the given ordinary coordinate realization. -/
def index (i : s.ι) : ℕ := ⌊(a : ℝ) * s.K i⌋₊

private theorem K_grows : Tendsto s.K s.U atTop :=
  tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 2 ≠ 0) _) s.grows

theorem index_grows : Tendsto (index s a) s.U atTop :=
  (tendsto_nat_floor_mul_atTop _ a.prop).comp (K_grows s)

theorem index_ratio :
    Tendsto (fun i => (index s a i : ℝ) / s.K i) s.U (𝓝 (a : ℝ)) :=
  (tendsto_nat_floor_mul_div_atTop a.prop.le).comp
    (tendsto_natCast_atTop_atTop.comp (K_grows s))

namespace Block

variable (X : Block)

private theorem density :
    Tendsto (fun i => (Fintype.card (X.idx (index s a i) × Fin (index s a⁻¹ i)) : ℝ)
      / (s.K i : ℝ) ^ 2) s.U (𝓝 X.rank) := by
  have h := ((X.tends.comp (index_grows s a)).mul (index_ratio s a)).mul (index_ratio s a⁻¹)
  have ae : X.rank * (a : ℝ) * (a⁻¹ : PosReal) = X.rank :=
    mul_inv_cancel_right₀ a.prop.ne' _
  rw [ae] at h
  refine h.congr' ?_
  filter_upwards [(index_grows s a).eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, idx, sq]
  rw [← mul_div_assoc _ (index s a i : ℝ), div_mul_cancel₀ _ (by positivity), div_mul_div_comm]

/-- Rank-preserving basis. -/
abbrev space : Space s where
  grade := 2
  basis i := X.idx (index s a i) × Fin (index s a⁻¹ i)
  bound := by
    obtain ⟨n, h⟩ := exists_nat_gt X.rank
    use n
    filter_upwards [(density s a X).eventually (gt_mem_nhds h)] with i hi
    have := s.K_pos i
    rw [div_lt_iff₀ (by positivity)] at hi
    exact_mod_cast hi.le

theorem rank_space : (X.space s a).rank = X.rank := (density s a X).limUnder_eq

end Block

namespace Ink

variable {X Y Z : Block} {S : Type}

/-- Copy a matrix on stretched coordinates. -/
def stretch [Zero S] (M : Ink X Y S) : Mat (X.space s a) (Y.space s a) S :=
  fun i => Matrix.of fun y x =>
    if y.2 = x.2 then M (index s a i) y.1 x.1 else 0

theorem stretch_apply [Zero S] (M : Ink X Y S) (i y x) :
    M.stretch s a i y x = if y.2 = x.2 then M (index s a i) y.1 x.1 else 0 := rfl

section

variable [Semiring S]

theorem stretch_congr {M N : Ink X Y S} (h : ∀ᶠ l in atTop, M l = N l) :
    ∀ᶠ i in s.U, M.stretch s a i = N.stretch s a i := by
  filter_upwards [(index_grows s a).eventually h] with i hi
  exact Matrix.ext fun y x => by rw [stretch_apply, stretch_apply, hi]

theorem stretch_id (X : Block) :
    (id (S := S) X).stretch s a = Mat.id _ := by
  classical
  funext i
  rw [Mat.id_apply]
  refine Matrix.ext ?_
  rintro ⟨y, k⟩ ⟨x, j⟩
  rw [stretch_apply, Matrix.one_apply, id, Matrix.one_apply]
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

theorem stretch_add (M N : Ink X Y S) :
    (M + N).stretch s a = M.stretch s a + N.stretch s a := by
  funext i
  refine Matrix.ext fun y x => ?_
  rw [Pi.add_apply, Matrix.add_apply, stretch_apply, stretch_apply, stretch_apply]
  split
  · rfl
  · rw [add_zero]

theorem stretch_seq (M : Ink X Y S) (N : Ink Y Z S) :
    (M.seq N).stretch s a = (M.stretch s a).seq (N.stretch s a) := by
  funext i
  refine Matrix.ext fun z x => ?_
  rw [stretch_apply, Mat.seq_apply, seq, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp only [stretch_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ite_mul, zero_mul]
  split <;> simp_all

end

/-- Transferring any log-cost upper bound along resampling. This version uses
one strict inequality at block level. -/
theorem eventual_eventual {P : ℕ → ℝ → Prop} (mono : ∀ l, Monotone (P l))
    {c : ℝ} (h : ∀ d > c, ∀ᶠ l in atTop, P l (d * l)) {r : ℝ} (hr : a * c < r) :
    ∀ᶠ i in s.U, P (index s a i) (r * s.K i) := by
  rw [mul_comm, ← lt_div_iff₀ a.prop] at hr
  obtain ⟨d, hd, hd'⟩ := exists_between hr
  rw [lt_div_iff₀ a.prop] at hd'
  filter_upwards [((index_ratio s a).const_mul d).eventually (gt_mem_nhds hd'),
    (index_grows s a).eventually (h d hd)] with i hi vi
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr (s.K_pos _))] at hi
  exact mono _ hi.le vi

theorem Bound.stretch [SeminormedAddCommGroup S] {M : Ink X Y S} {c : ℝ}
    (h : M.Bound c) : (M.stretch s a).AtMost (a * c) := by
  intro r hr
  let P l c := ∀ y x, ‖M l y x‖ ≤ Real.exp c
  have mono (l) : Monotone (P l) := fun _ _ e v y x =>
    (v y x).trans (Real.exp_le_exp.mpr e)
  filter_upwards [eventual_eventual s a mono h hr] with i hi y x
  rw [stretch_apply]
  split
  · exact hi ..
  · rw [norm_zero]
    exact (Real.exp_pos _).le

theorem Small.stretch {p : ℕ} [Fact p.Prime] {M : Ink X Y (QpBar p)}
    (h : M.Small) : (M.stretch s a).Small := by
  obtain ⟨c, b⟩ := h.bound
  refine ⟨⟨rfl, _, b.stretch s a⟩, ?_⟩
  filter_upwards [h.fixed] with E e
  filter_upwards [(index_grows s a).eventually e] with i hi y x
  rw [stretch_apply]
  split
  · exact hi ..
  · exact E.zero_mem

end Ink
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
