module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Palette

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.WitnessBasic

/-!
# Boundedness by shifts, limiting raw volume
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sheet

open Filter Blk
open scoped Ac Classical

variable {F : Type} [Field F] (S : Sheet F)
  {B : Type} {s : Assay F B} {p : B → ℕ+} {A D E A' D' : Row s.C}
  {R R' T T' C C' : Type}

variable {x : s.Page p A} {y : s.Page p A}

/-- Origin handles every row arrow with a scalar shift controlled by entry costs. -/
lemma witness_base (a : A.Same D) (f : Mor A.obj D.obj) (u v : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ K in S.U, ∀ i j, s.ev f K i j ≠ 0 →
      S.log K (s.ev f K i j) + u ≤ v + ε) :
    S.Witness ((Assay.Page.base s p A).shift u) f ((Assay.Page.base s p D).shift v) :=
  .mk a fun ε he => by
    filter_upwards [h ε he] with K hk
    refine ⟨s.band p a f K, ?_, fun i j => ?_⟩
    · change _ * (Tri.base _ _ _).mat = (Tri.base _ _ _).mat * _
      rw [base_mat,base_mat,mul_eye,eye_mul]
    · change _ → _ + (0 + u) ≤ (0 + v) + ε
      rw [Assay.band, lane_apply, zero_add,zero_add]
      split
      · exact hk _ _
      · simp

lemma witness_base_base [CharZero F] (a : A.Same D) (f : Mor A.obj D.obj) :
    S.Witness (Assay.Page.base s p A) f (Assay.Page.base s p D) :=
  .mk a fun ε he => by
    filter_upwards [S.eventual_log_le ((s.bd f).lane (Assay.tapeCast p a)) he] with K hk
    refine ⟨s.band p a f K, ?_, fun i j hij => ?_⟩
    · rw [Assay.Page.base_tri, Assay.Page.base_tri, base_mat,base_mat,mul_eye,eye_mul]
    · change _ + 0 ≤ 0 + _
      rw [add_zero, zero_add]; exact hk i j hij

/-- Bounds, on both sides by shifted origins. -/
lemma bounds [CharZero F] (x : s.Page p A) :
    ∃ d : ℝ, S.Witness x (aid _) ((Assay.Page.base s p A).shift d) ∧
      S.Witness ((Assay.Page.base s p A).shift (-d)) (aid _) x := by
  obtain ⟨d,hd⟩ := x.prepared.score
  refine ⟨d,.mk .rfl (fun ε he => ?_),.mk .rfl (fun ε he => ?_)⟩
  · filter_upwards [S.eventual_log_le x.prepared.bd he] with K hk
    refine ⟨(x.tri K).mat, ?_, fun i j hij => ?_⟩
    · rw [s.band_aid]
      change _ = (Tri.base F _ _).mat * (x.tri K).mat
      rw [base_mat]
    · change _ ≤ (0 + d) + _
      rw [zero_add, add_comm d]
      exact add_le_add (hk i j hij) (le_of_abs_le (hd K j))
  · obtain ⟨M,m,hm⟩ := x.prepared.split_eye
    filter_upwards [S.eventual_log_le m he] with K hk
    refine ⟨M K, ?_, fun i j hij => ?_⟩
    · rw [s.band_aid, eye_mul, hm]
      exact base_mat
    · change _ + (0 + -d) ≤ _
      rw [zero_add, add_comm _ ε]
      exact add_le_add (hk i j hij) (abs_le.mp (hd K i)).1

namespace Palette
variable {S} (P : S.Palette p)

lemma raw_base (K : ℕ+) :
    (P.ink K).val (P.layout.fmt s A.grade) ((Assay.Page.base s p A).tri K) ∈
      Set.Icc 0 (P.k * Real.log (Fintype.card (s.Tape p A.grade))) :=
  (P.reserve K).base _ _ _ (P.layout.fmt_on s P.on_pool _)

lemma raw_shift (x : s.Page p A) (d : ℝ) (K : ℕ+) :
    (P.ink K).val (P.layout.fmt s A.grade) ((x.shift d).tri K) =
      (P.ink K).val (P.layout.fmt s A.grade) (x.tri K) + d :=
  (P.law K).shift _ (x.sound K) d

lemma eventually_le (h : S.Witness x (aid _) y) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K in S.U, (P.ink K).val (P.layout.fmt s A.grade) (x.tri K) ≤
      (P.ink K).val (P.layout.fmt s A.grade) (y.tri K) + ε := by
  filter_upwards [h.ev he] with K hk
  rw [s.band_aid] at hk
  obtain ⟨N,e,b⟩ := hk
  rw [eye_mul] at e
  exact (P.law K).col_le _ (y.sound _) (x.sound _) N e _ b.charge

variable [CharZero F]
open Topology

lemma tendsto_vol (x : s.Page p A) :
    Tendsto (fun K => (P.ink K).val (P.layout.fmt s A.grade) (x.tri K)) S.U (𝓝 (P.vol x)) := by
  obtain ⟨d,h,k⟩ := S.bounds x
  let c := P.k * Real.log (Fintype.card (s.Tape p A.grade))
  have hb : Set.Icc (-d - 1) (c + d + 1) ∈
      S.U.map (fun K => (P.ink K).val (P.layout.fmt s A.grade) (x.tri K)) := by
    change ∀ᶠ K in S.U,
      (P.ink K).val (P.layout.fmt s A.grade) (x.tri K) ∈ Set.Icc _ _
    filter_upwards [P.eventually_le h zero_lt_one, P.eventually_le k zero_lt_one] with K i j
    rw [raw_shift] at i j
    obtain ⟨a,b⟩ := P.raw_base (A:=A) K
    dsimp [c]; constructor <;> linarith
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hb
  exact tendsto_nhds_limUnder ⟨z,hz⟩

lemma vol_base :
    P.vol (Assay.Page.base s p A) ∈ Set.Icc 0 (P.k * Real.log (Fintype.card (s.Tape p A.grade))) :=
  isClosed_Icc.mem_of_tendsto (P.tendsto_vol _) (.of_forall P.raw_base)

lemma vol_shift (x : s.Page p A) (d) : P.vol (x.shift d) = P.vol x + d :=
  tendsto_nhds_unique (P.tendsto_vol _) (by simp_rw [raw_shift]; exact (P.tendsto_vol x).add_const d)

end Palette

open scoped Topology in
lemma tendsto_vol [CharZero F] (x : s.Page p A) :
    Tendsto (fun K => (S.raw K).val (x.tri K)) S.U (𝓝 (S.vol x)) :=
  (S.mono p).tendsto_vol x

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
