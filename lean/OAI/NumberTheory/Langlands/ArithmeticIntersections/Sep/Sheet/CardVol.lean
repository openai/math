module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Card
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Vol
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sym
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Page.CardIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CardSum

/-!
# Raw volume laws on pages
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

open Assay.Page

lemma theory [CharZero F] : (S.rel s p).Theory where
  sum_left _ _ _ h := Witness.pair h .aid
  sum_right _ _ _ h := Witness.pair .aid h
  mul_left _ _ h := Witness.mul h .aid
  mul_right _ _ h := Witness.mul .aid h
  shift _ t h := Witness.shift h t
  origin := S.witness_base_base
  act e _ := Witness.proj_iso e
  inl a _ _ := Witness.pair_inl a
  inr a _ _ := Witness.pair_inr a
  fst a _ _ := Witness.pair_fst a
  snd a _ _ := Witness.pair_snd a
  diag _ := Witness.add (.pair_inl _) (.pair_inr _)
  codiag _ := Witness.add (.pair_fst _) (.pair_snd _)
  mul_one _ := Match.iso (rightMatch _)
  one_mul _ := Match.iso (leftMatch _)
  mul_comm _ _ := Match.iso (swapMatch ..)
  mul_assoc _ _ _ := Match.iso (assocMatch ..)
  mul_origin _ _ := Match.iso basesMatch
  mul_shift _ _ _ _ := Match.iso (shiftMatch ..)
  shift_zero _ := Match.iso (Match.shiftZero _)
  shift_shift _ _ _ := Match.iso (Match.shift_add ..)
  shift_mono _ _ _ h := Witness.shift_mono h
  aid _ := Witness.aid
  seq _ _ := fun h k => Witness.seq h k

variable {S} (P : S.Palette p)
section

variable {α : Tensor.Format P.sites T} {β : Tensor.Format P.sites T'}

variable {K : ℕ+} [Fintype R] [Fintype R'] [Fintype T] [Fintype T'] [Fintype C] [Fintype C']

lemma send_le {X : Tri F R T C} (hx : X.Sound)
    (r : R ≃ R') (e : T ≃ T') (M : Matrix R' R F)
    (he : FitTape α β e)
    (hy : (X.send e M).Sound)
    {c : ℝ} (h : ∀ i j, M i j ≠ 0 → S.log K (M i j) ≤ c) :
    (P.ink K).val β (X.send e M) ≤ (P.ink K).val α X + c := by
  have eq : X.send e M =
      (X.reindex r e (.refl _)).row (M.submatrix id r.symm) := by
    apply Tri.ext
    · ext ⟨i,t⟩ j
      simpa [Tri.send,Tri.reindex,Tri.row] using
        r.symm.sum_comp (fun k => M i k * X.mat (k,e.symm t) j) |>.symm
    · rfl
  rw [eq] at hy ⊢
  rw [← (P.law K).reindex _ hx r e (.refl _) _ he]
  refine (P.law K).row_le _ (hx.reindex ..) _ hy _ (fun i j => ?_)
  change (S.tariff K).charge (M i (r.symm j)) ≤ _
  rcases eq_or_ne (M i (r.symm j)) 0 with m|m
  · rw [m,charge_zero]; exact bot_le
  · rw [S.charge K m]; exact_mod_cast h _ _ m

lemma Cols.send_le {X : Tri F R T C} {Y : Tri F R' T' C'}
    {e : T ≃ T'} {M : Matrix R' R F} {c d : ℝ}
    (h : S.Cols K X Y (lane e M) d) (hx : X.Sound) (hy : Y.Sound) (r : R ≃ R')
    (he : FitTape α β e)
    (L : Matrix R R' F) (l : L * M = eye)
    (b : ∀ i j, L i j ≠ 0 → S.log K (L i j) ≤ c) :
    (P.ink K).val α X ≤ (P.ink K).val β Y + (c+d) := by
  obtain ⟨N,h,k⟩ := h
  have z : X.mat = (Y.send e.symm L).mat * N := by
    rw [send_mat,Matrix.mul_assoc,← h,← Matrix.mul_assoc,lane_mul,l,
      Equiv.self_trans_symm,lane_eye,eye_mul]
  have hz := hx.col z
  rw [← add_assoc]
  exact ((P.law K).col_le _ hz hx N z d k.charge).trans
    (add_le_add_left (Sheet.send_le P hy r.symm _ L he.symm hz b) _)

end

variable [CharZero F]
namespace Witness
variable {x : s.Page p A} {y : s.Page p D} {f : Mor A.obj D.obj}

lemma vol_le_of_inv (h : S.Witness x f y) (rank : A.dim = D.dim)
    (inv : ∀ δ : ℝ, 0 < δ → ∀ᶠ K in S.U,
      ∃ L : Matrix (s.I A.obj K) (s.I D.obj K) F, L * s.ev f K = eye ∧
      ∀ i j, L i j ≠ 0 → S.log K (L i j) ≤ δ) :
    P.vol x ≤ P.vol y := by
  apply le_of_forall_pos_le_add
  intro ε he
  apply le_of_tendsto_of_tendsto (P.tendsto_vol _) ((P.tendsto_vol _).add_const _)
  filter_upwards [h.ev (half_pos he),inv _ (half_pos he)] with K h' i
  obtain ⟨L,l,b⟩ := i
  rw [← add_halves ε]
  exact h'.send_le P (x.sound _) (y.sound _)
    (Fintype.equivOfCardEq (s.card_eq h.same rank K))
    (P.layout.cast s h.same.grade_eq) L l b

lemma vol_le_of_iso {e : A.Iso D} (h : S.Witness x e.hom y) : P.vol x ≤ P.vol y := by
  apply h.vol_le_of_inv P e.dim_eq
  intro δ hd
  filter_upwards [S.eventual_log_le (s.bd e.inv) hd] with K b
  exact ⟨_,s.ev_inv_mul e.toIsoA K,b⟩

lemma vol_le_of_regular (h : S.Witness x f y) (t : S.Trivial) (r : s.Regular S.U f) :
    P.vol x ≤ P.vol y := by
  apply h.vol_le_of_inv P r.dim_eq
  intro δ hd
  filter_upwards [r.eventually_eye]
  rintro K ⟨L,l,_⟩
  exact ⟨L,l,fun i j n => by simpa [log,t K _ n] using hd.le⟩

end Witness

namespace Palette

variable (x : s.Page p A) (y : s.Page p D)

lemma vol_pair (a : A.Same D) (rank : A.dim = D.dim) :
    |P.vol (x.pair a y) - (P.vol x + P.vol y)/2| ≤ P.k := by
  apply le_of_tendsto
    ((P.tendsto_vol _).sub (((P.tendsto_vol x).add (P.tendsto_vol y)).div_const _)).abs
  apply Eventually.of_forall
  intro K
  let e := Assay.tapeCast p a.symm
  have h := (y.sound K).reindex (.refl _) e (.refl _)
  erw [pair_tri,(P.law K).reindex (P.layout.fmt s A.grade)
    ((x.sound K).pair h) _ _ _ _ (.refl _)]
  have k := (P.reserve K).pair _ (x.sound K) h (P.layout.fmt_on s P.on_pool _)
  rw [s.card_eq a rank K,(P.law K).reindex _ (y.sound K) _ e _ _
    (P.layout.cast s a.symm.grade_eq)] at k
  have N : (Fintype.card (s.I D.obj K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have half (z : ℝ) (h : z ≠ 0) : z/(z+z) = 1/2 := by
    rw [← two_mul]; field_simp
  rw [half _ N] at k
  obtain ⟨lo,hi⟩ := k
  apply abs_le.mpr
  have v := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) P.nonneg
  have w := mul_le_mul_of_nonneg_left (Real.binEntropy_le_log_two (p := 1/2)) P.nonneg
  constructor <;> linarith

lemma vol_mul_le : P.vol x + P.vol y ≤ P.vol (x.mul y) := by
  apply le_of_tendsto_of_tendsto ((P.tendsto_vol x).add (P.tendsto_vol y)) (P.tendsto_vol _)
  apply Eventually.of_forall
  intro K
  have h := (x.sound K).prod (y.sound K)
  dsimp only
  erw [mul_tri,(P.law K).reindex (P.layout.fmt s (A.grade * D.grade))
      (h.copies _) _ _ _ _ (.refl _),
     ← (P.law K).prod _ (x.sound K) (y.sound K)]
  exact (P.law K).copies _ h _ _ (P.layout.mul s)

omit [CharZero F] in
lemma copies_eq {K} [Fintype R] [Fintype T] [Fintype C]
    [Fintype T'] [Fintype R'] [Unique R']
    {X : Tri F R T C} (h : X.Sound) {α : Tensor.Format P.sites T}
    {β : Tensor.Format P.sites T'} {e : R' → T ≃ T'} (he : ∀ i, FitTape α β (e i)) :
    (P.ink K).val β (X.copies e) = (P.ink K).val α X := by
  have eq : X.copies e = (X.reps R').reindex (.refl _) (e default) (.refl _) := by
    apply Tri.ext
    · ext ⟨⟨m,i⟩,j⟩ k
      rw [Unique.eq_default m]
      rfl
    · rfl
  rw [eq,(P.law K).reindex _ (h.reps _) _ _ _ _ (he _),(P.law K).reps _ h]

omit [CharZero F] in
lemma raw_mul (b : s.Bare A.grade ∨ s.Bare D.grade) (K) :
    (P.ink K).val (P.layout.fmt s (A.grade * D.grade)) ((x.mul y).tri K) =
      (P.ink K).val (P.layout.fmt s A.grade) (x.tri K) + (P.ink K).val (P.layout.fmt s D.grade) (y.tri K) := by
  have h := (x.sound K).prod (y.sound K)
  let := s.uniqueMix b
  rw [mul_tri,(P.law K).reindex (P.layout.fmt s (A.grade * D.grade))
      (h.copies _) _ _ _ _ (.refl _),
    P.copies_eq h (P.layout.mul s),(P.law K).prod _ (x.sound K) (y.sound K)]

lemma vol_mul (b : s.Bare A.grade ∨ s.Bare D.grade) :
    P.vol (x.mul y) = P.vol x + P.vol y :=
  tendsto_nhds_unique (P.tendsto_vol _)
    (((P.tendsto_vol x).add (P.tendsto_vol y)).congr (fun K => (P.raw_mul x y b K).symm))

lemma vol_base_bare (b : s.Bare A.grade) : P.vol (base s p A) = 0 := by
  let := s.uniqueTape p b
  simpa using P.vol_base (A:=A)

end Palette
end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
