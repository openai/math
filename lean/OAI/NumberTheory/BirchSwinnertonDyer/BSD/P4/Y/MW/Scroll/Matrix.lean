module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Scroll.Write
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Certified

/-!
# Grid matrices: bounds and small defects
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common P2 Filter
open scoped Classical

variable {M : Dyad} {g : Pipe M} {I : Type} {R : Grid M Ω I}
variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]

namespace Scroll

open _root_.Matrix Matrix

private lemma defect {k m n : Type} [Field k]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n k) (B : Matrix n m k)
    (square : Fintype.card m = Fintype.card n) :
    rank (B*X - 1) ≤ rank (X*B - 1) := by
  let f := (B*X - 1).mulVecLin
  let g' := (X*B - 1).mulVecLin
  have kf (x) : x ∈ f.ker ↔ B.mulVec (X.mulVec x) = x := by
    simp [f, sub_eq_zero]
  have kg (x) : x ∈ g'.ker ↔ X.mulVec (B.mulVec x) = x := by
    simp [g', sub_eq_zero]
  let j : g'.ker →ₗ[k] f.ker :=
    B.mulVecLin.restrict (fun x hx => (kf _).mpr (congrArg B.mulVec ((kg x).mp hx)))
  have ji : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    rw [← (kg _).mp x.property, ← (kg _).mp y.property]
    exact congrArg X.mulVec (congrArg Subtype.val h)
  have := LinearMap.finrank_le_finrank_of_injective ji
  have fm := f.finrank_range_add_finrank_ker
  have gm := g'.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at fm gm
  change Module.finrank k f.range ≤ Module.finrank k g'.range
  omega

private lemma by_rows {k m n : Type} [Field k] [Fintype m] [Fintype n] [Fintype I]
    (A : Matrix m n k) (last : I → m)
    (h : ∀ j ∉ Set.range last, ∀ n', A j n' = 0) :
    rank A ≤ Fintype.card I := by
  rw [Matrix.rank_eq_finrank_span_row]
  refine le_trans ?_ (finrank_range_le_card (R := k) (A.row ∘ last))
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ Set.range last
  · obtain ⟨i, rfl⟩ := hj
    exact Submodule.subset_span ⟨i, rfl⟩
  · have : A.row j = 0 := funext (h j hj)
    rw [this]
    exact Submodule.zero_mem _

variable (s : Scroll g R) (F : Level) (S : ℕ) (w : I → ℕ)

/-- Blocks of the forward and return matrices. -/
def forward (i : I) : Matrix (Fin (2*w i)) (g.P.HMon S) Ω :=
  of fun j u => s.row S i j.val u

def backward (i : I) : Matrix (g.P.HMon S) (Fin (2*w i)) Ω :=
  of fun u j => s.column F S w i j.val u

def code (i : I) : Matrix (g.P.HMon S) (g.P.HMon S) Ω :=
  s.backward F S w i * s.forward S w i

abbrev Rows := Σ i : I, Fin (2*w i)

/-- Square matrix to jet readings, and its partial inverse. -/
def toRows : Matrix (Rows w) (g.P.HMon S) Ω :=
  of fun j => s.forward S w j.1 j.2

def fromRows : Matrix (g.P.HMon S) (Rows w) Ω :=
  of fun u j => s.backward F S w j.1 u j.2

variable [Fintype I]

lemma sum_code :
    ∑ i, s.code F S w i = s.fromRows F S w * s.toRows S w := by
  ext u v
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]
  rfl

variable {s F S w} {e : Ω →+* K} {C : ℝ}

namespace Live

variable (H : s.Live S w e C) (ink : s.Ink F)
include H

lemma square (hS : 0 < S) : Fintype.card (Rows w) = Fintype.card (g.P.HMon S) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.mul_sum, H.stable.total]
  symm
  have := M.m_pos
  rw [← Module.finrank_fintype_fun_eq_card K, H.lens.view.finrank_eq]
  exact finrank_V K (show 0 < M.m^2 * S by positivity)

include ink

lemma short (i j) (hj : (j : Fin (2*w i)).val < 2*w i - 1) (a k) :
    (s.toRows S w * s.fromRows F S w - 1 : Matrix (Rows w) (Rows w) Ω) ⟨i, j⟩ ⟨a, k⟩ = 0 := by
  rw [Matrix.sub_apply, sub_eq_zero, Matrix.one_apply]
  have h := (H.written ink a k.val).1
  by_cases hi : i = a
  · subst a
    exact (h.own j.val hj).trans (by simp [Fin.ext_iff])
  · rw [_root_.ite_eq_right (fun eq => hi (congrArg Sigma.fst eq))]
    exact h.other i hi j.val j.isLt

lemma rank_defect (hS : 0 < S) : rank ((∑ i, s.code F S w i) - 1) ≤ Fintype.card I := by
  rw [sum_code]
  refine (defect _ _ (H.square hS)).trans ?_
  let last (i) : Fin (2*w i) := ⟨2*w i - 1, by have := H.positive i; omega⟩
  apply by_rows _ (fun i => ⟨i, last i⟩)
  rintro ⟨i, j⟩ hi ⟨a, k⟩
  refine H.short ink i j ?_ a k
  by_contra! hj
  have : last i = j := Fin.ext (by dsimp [last]; omega)
  exact hi ⟨i, this ▸ rfl⟩

lemma code_mem (i u v) : s.code F S w i u v ∈ F.toIntermediateField := by
  rw [code, Matrix.mul_apply]
  exact sum_mem fun j _ => mul_mem ((H.written ink i j.val).2 u) (ink.row_mem ..)

lemma price (i u v) : ‖e (s.code F S w i u v)‖ ≤ (C^S)^74 := by
  have := H.pos
  rw [code, Matrix.mul_apply, map_sum]
  have one (j : Fin (2*w i)) :
      ‖e (s.backward F S w i u j * s.forward S w i j v)‖ ≤ (C^S)^73 := by
    rw [map_mul, norm_mul, show 73 = 60+13 from rfl, pow_add]
    exact mul_le_mul (H.column_price ink i j.val u) (H.row_price i j.val j.isLt v)
      (norm_nonneg _) (by positivity)
  rcases H.room with ultra | room
  · refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (by positivity) (fun j _ => one j)).trans ?_
    exact pow_le_pow_right₀ (one_le_pow₀ H.one.le) (by decide)
  · refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j _ => one j)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h : ((2*w i : ℕ):ℝ) ≤ C^S := le_trans (by exact_mod_cast H.depth i) room
    simpa only [← pow_succ'] using mul_le_mul_of_nonneg_right h
      (show 0 ≤ (C^S)^73 by positivity)

omit ink in
lemma kills (i) (n : ℕ) (hn : 2*w i ≤ n)
    (z : g.P.HMon S → Ω)
    (hz : (g.P.taylor (g.pts (R.p i)) S n).mulVec z = 0) :
    (s.code F S w i).mulVec z = 0 := by
  have h : (n:ℕ∞) ≤ (H.lens.view (e ∘ z)).order ((R.map e).p i) :=
    (H.lens.order (R.p i) n _).mpr (funext fun k => by rw [← RingHom.map_mulVec, hz]; simp)
  have hz' : (s.forward S w i).mulVec z = 0 := by
    ext j
    apply e.injective
    rw [RingHom.map_mulVec, Pi.zero_apply, map_zero]
    exact (H.at_point ..).mp h j.val (j.isLt.trans_le hn)
  rw [code, ← Matrix.mulVec_mulVec, hz', Matrix.mulVec_zero]

end Live

/-! ## Exact factorial profiles -/

open Masks

variable {u : ℚ} {U : Table g.P (M.width u) I} {k : ℕ}

/-- The profile exactly fits the (perturbed) table at factorial scale k. -/
structure Matches (R : Grid M Ω I) (U : Table g.P (M.width u) I)
    (k : ℕ) (w : I → ℕ) : Prop where
  hu : 0 < u
  pos : 0 < k
  high : 0 < g.S u k
  size : 2 * (g.S u k : ℝ) = k * (u : ℝ)
  points (i) : U.pt i = g.pts (R.p i)
  positive (i) : 0 < w i
  length (i) : 2 * (w i : ℝ) = k * U.dep i

variable (H : s.Live (g.S u k) w e C)

namespace Live
include H

lemma full (h : Matches R U k w) : U.Full := by
  have := h.pos
  refine ⟨M.width_pos h.hu, fun i => ?_, ?_⟩
  · have := h.positive i
    exact pos_of_mul_pos_right (h.length i ▸ by positivity) (Nat.cast_nonneg k)
  · apply mul_left_cancel₀ (show (k:ℝ) ≠ 0 by positivity)
    rw [Finset.mul_sum]
    simp_rw [← h.length]
    rw [← Finset.mul_sum, ← Nat.cast_sum, H.stable.total]
    unfold Dyad.width
    push_cast
    linear_combination M.m^2 * h.size

lemma inverse (ink : s.Ink F) (h : Matches R U k w) {ε : ℝ} (hε : 0 < ε)
    (large : (Fintype.card I:ℝ) ≤ ε * k) :
    U.Inverse (RingHom.id Ω) ε k (s.code F (g.S u k) w) where
  kills i z hz := by
    rw [JetZero, h.points] at hz
    refine H.kills i ⌊k*(U.dep i + ε)⌋₊ ?_ z hz
    apply Nat.le_floor
    push_cast
    rw [h.length]
    gcongr
    linarith
  loss := le_trans (by exact_mod_cast H.rank_defect ink h.high) large

lemma rate (ink : s.Ink F) (h : Matches R U k w) {c : ℝ}
    (hc : (u : ℝ) * (37 * Real.log C) ≤ c) (i j l) :
    ‖e (s.code F (g.S u k) w i j l)‖ ≤ Real.exp (k * c) := by
  refine (H.price ink i j l).trans ?_
  conv_lhs => rw [← Real.exp_log H.pos, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  rw [Real.exp_le_exp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k))
  rw [← mul_assoc (k:ℝ), ← h.size]
  norm_num
  exact le_of_eq (by ring)

end Live
end Scroll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
