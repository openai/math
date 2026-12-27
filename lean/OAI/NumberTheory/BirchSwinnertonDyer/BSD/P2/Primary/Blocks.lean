module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Ready
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Two-by-two blocks on tapes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}
variable {a b c d : Coords σ} {u v : ℝ}

/-! ## Coordinates -/

open scoped Topology

abbrev pairIndex (a b : Coords σ) : Index where
  val n := a n ⊕ b n

lemma pair_tendsto (a b : Coords σ) :
    Tendsto (fun n ↦ (σ.k n : ℝ) * (pairIndex a b).card n / σ.s n)
      σ.f (𝓝 (a.volume + b.volume)) := by
  refine (a.tendsto.add b.tendsto).congr fun n ↦ ?_
  simp [pairIndex, Index.card, mul_add, add_div]

abbrev pair (a b : Coords σ) : Coords σ :=
  ⟨pairIndex a b, Index.fits_of_tendsto (pair_tendsto ..)⟩

lemma cap_pair (F : Level) (a b : Coords σ) : cap F (pair a b) = cap F a + cap F b := by
  unfold cap
  rw [(pair a b).volume_eq (pair_tendsto a b), add_mul]

lemma vol_mono (h : a.card ≤ᶠ[σ.f] b.card) : a.volume ≤ b.volume := by
  apply le_of_tendsto_of_tendsto a.tendsto b.tendsto
  filter_upwards [h] with n hn
  have := σ.s_pos n
  gcongr

lemma cap_mono (F : Level) (h : a.card ≤ᶠ[σ.f] b.card) : cap F a ≤ cap F b :=
  mul_le_mul_of_nonneg_right (vol_mono h) (by positivity)

lemma card_le_of_injective {α β : Type*} [Fintype α] [Fintype β] {M : Matrix β α Qbar}
    (h : Function.Injective M.mulVec) : Fintype.card α ≤ Fintype.card β := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := M.mulVecLin) h

lemma Inj.cap_le {M : Mat a b} (hi : Inj σ M) (F : Level) :
    cap F a ≤ cap F b :=
  cap_mono F (hi.mono fun _ ↦ card_le_of_injective)

/-! ## Matrices -/

def cols (M : Mat a c) (N : Mat b c) : Mat (pair a b) c :=
  fun n ↦ (M n).fromCols (N n)

def rows (M : Mat c a) (N : Mat c b) : Mat c (pair a b) :=
  fun n ↦ (M n).fromRows (N n)

def mdInl (a b : Coords σ) : Mat a (pair a b) := rows 1 0
def mdInr (a b : Coords σ) : Mat b (pair a b) := rows 0 1
def mdFst (a b : Coords σ) : Mat (pair a b) a := cols 1 0
def mdSnd (a b : Coords σ) : Mat (pair a b) b := cols 0 1

lemma Allowed.cols {M : Mat a c} {N : Mat b c} (hM : Allowed σ F u M) (hN : Allowed σ F u N) :
    Allowed σ F u (cols M N) := by
  have m : Allowed σ F u (Primary.cols M (0 : Mat b c)) :=
    hM.of_entries (.of_forall fun _ i z ↦ Sum.rec (fun j ↦ .inr ⟨i,j,rfl⟩) (fun _ ↦ .inl rfl) z)
  have n : Allowed σ F u (Primary.cols (0 : Mat a c) N) :=
    hN.of_entries (.of_forall fun _ i z ↦ Sum.rec (fun _ ↦ .inl rfl) (fun j ↦ .inr ⟨i,j,rfl⟩) z)
  refine (m.add n).congr (.of_forall fun i ↦ ?_)
  ext x y
  cases y
  · exact add_zero _
  · exact zero_add _

lemma Allowed.rows {M : Mat c a} {N : Mat c b} (hM : Allowed σ F u M) (hN : Allowed σ F u N) :
    Allowed σ F u (rows M N) := by
  have m : Allowed σ F u (Primary.rows M (0 : Mat c b)) :=
    hM.of_entries (.of_forall fun _ z ↦ Sum.rec (fun i j ↦ .inr ⟨i,j,rfl⟩) (fun _ _ ↦ .inl rfl) z)
  have n : Allowed σ F u (Primary.rows (0 : Mat c a) N) :=
    hN.of_entries (.of_forall fun _ z ↦ Sum.rec (fun _ _ ↦ .inl rfl) (fun i j ↦ .inr ⟨i,j,rfl⟩) z)
  refine (m.add n).congr (.of_forall fun i ↦ ?_)
  ext x y
  cases x
  · exact add_zero _
  · exact zero_add _

lemma alInl : Allowed σ F (u-u) (mdInl a b) := .rows (.one (by simp)) .zero
lemma alInr : Allowed σ F (u-u) (mdInr a b) := .rows .zero (.one (by simp))
lemma alFst : Allowed σ F (u-u) (mdFst a b) := .cols (.one (by simp)) .zero
lemma alSnd : Allowed σ F (u-u) (mdSnd a b) := .cols .zero (.one (by simp))

namespace World

variable (w : World σ F)

section
variable {M : Mat a c} {N : Mat b c} (hM : Allowed σ F (v-u) M) (hN : Allowed σ F (v-u) N)
include hM hN

lemma mdInl_cols :
    w.through u u (mdInl a b) ≫ w.through u v (cols M N) = w.through u v M := by
  rw [through_comp _ alInl (hM.cols hN)]
  congr 1
  funext n
  unfold mdInl rows cols
  rw [Matrix.fromCols_mul_fromRows]
  simp

lemma mdInr_cols :
    w.through u u (mdInr a b) ≫ w.through u v (cols M N) = w.through u v N := by
  rw [through_comp _ alInr (hM.cols hN)]
  congr 1
  funext n
  unfold mdInr rows cols
  rw [Matrix.fromCols_mul_fromRows]
  simp

end

section
variable {M : Mat c a} {N : Mat c b} (hM : Allowed σ F (v-u) M) (hN : Allowed σ F (v-u) N)
include hM hN

lemma rows_mdFst :
    w.through u v (rows M N) ≫ w.through v v (mdFst a b) = w.through u v M := by
  rw [through_comp _ (hM.rows hN) alFst]
  congr 1
  funext n
  unfold mdFst rows cols
  rw [Matrix.fromCols_mul_fromRows]
  simp

lemma rows_mdSnd :
    w.through u v (rows M N) ≫ w.through v v (mdSnd a b) = w.through u v N := by
  rw [through_comp _ (hM.rows hN) alSnd]
  congr 1
  funext n
  unfold mdSnd rows cols
  rw [Matrix.fromCols_mul_fromRows]
  simp

end

lemma md_total :
    w.through u u (mdFst a b) ≫ w.through u u (mdInl a b) +
    w.through u u (mdSnd a b) ≫ w.through u u (mdInr a b) =
    𝟙 (w.tape (pair a b) u) := by
  rw [through_comp _ alFst alInl, through_comp _ alSnd alInr,
      ← through_add _ (alInl.comp alFst) (alInr.comp alSnd),
      ← through_one]
  congr 1
  funext n
  unfold mdFst mdInl mdSnd mdInr rows cols
  rw [Pi.add_apply, Matrix.fromRows_mul, Matrix.fromRows_mul]
  ext x y
  cases x <;> cases y <;> simp [Matrix.one_apply]

abbrev binTape (a b : Coords σ) (u : ℝ) : BinSum (w.tape a u) (w.tape b u) where
  pt := w.tape (pair a b) u
  inl := w.through u u (mdInl a b)
  inr := w.through u u (mdInr a b)
  fst := w.through u u (mdFst a b)
  snd := w.through u u (mdSnd a b)
  inl_fst := by rw [mdFst, mdInl_cols _ (.one (by simp)) .zero, through_one]
  inr_fst := by rw [mdFst, mdInr_cols _ (.one (by simp)) .zero, through_zero]
  inl_snd := by rw [mdSnd, mdInl_cols _ .zero (.one (by simp)), through_zero]
  inr_snd := by rw [mdSnd, mdInr_cols _ .zero (.one (by simp)), through_one]
  total := w.md_total

lemma through_cols {M : Mat a c} {N : Mat b c}
    (hM : Allowed σ F (v-u) M) (hN : Allowed σ F (v-u) N) :
    w.through u v (cols M N) =
      (w.binTape a b u).desc (w.through u v M) (w.through u v N) := by
  apply (w.binTape a b u).hom_ext'
  · rw [BinSum.inl_desc]
    exact w.mdInl_cols hM hN
  · rw [BinSum.inr_desc]
    exact w.mdInr_cols hM hN

lemma through_rows {M : Mat c a} {N : Mat c b}
    (hM : Allowed σ F (v-u) M) (hN : Allowed σ F (v-u) N) :
    w.through u v (rows M N) =
      (w.binTape a b v).lift (w.through u v M) (w.through u v N) := by
  apply (w.binTape a b v).hom_ext
  · rw [BinSum.lift_fst]
    exact w.rows_mdFst hM hN
  · rw [BinSum.lift_snd]
    exact w.rows_mdSnd hM hN

lemma push_binTape {M : Mat a c} {N : Mat b c}
    (hM : Allowed σ F (v-u) M) (hN : Allowed σ F (v-u) N) (X Y) :
    ((w.binTape a b u).subobj X Y).push (w.through u v (cols M N)) =
      X.push (w.through u v M) ⊔ Y.push (w.through u v N) := by
  rw [through_cols _ hM hN, BinSum.subobj, push_sup, ← push_comp, ← push_comp,
    BinSum.inl_desc, BinSum.inr_desc]

lemma binTape_anchor [w.Good] (hu : 0 ≤ u) (p : Pole) :
    (w.binTape a b u).subobj (w.anchor a u p) (w.anchor b u p) = w.anchor (pair a b) u p := by
  apply le_antisymm
  · rw [BinSum.subobj]
    exact sup_le
      (push_le_iff_le_pull.mpr (w.le_pull_anchor hu le_rfl alInl _))
      (push_le_iff_le_pull.mpr (w.le_pull_anchor hu le_rfl alInr _))
  · rw [BinSum.subobj_eq_pull]
    exact le_inf (w.le_pull_anchor hu le_rfl alFst _) (w.le_pull_anchor hu le_rfl alSnd _)

end World

/-! ## Extending column sets -/

open Set

lemma extend_cols {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix γ α Qbar) (N : Matrix γ β Qbar) (hi : Function.Injective M.mulVec) :
    ∃ s : Set β,
      Function.Injective (M.fromCols (N.submatrix id ((↑) : s → β))).mulVec ∧
      N.rank ≤ Fintype.card (α ⊕ s) := by
  let v := (M.fromCols N).col
  have h : LinearIndepOn Qbar v (range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective v).mpr (Matrix.mulVec_injective_iff.mp hi)
  let t := h.extend (subset_univ _)
  let s := Sum.inr ⁻¹' t
  let L := M.fromCols (N.submatrix id ((↑) : s → β))
  let f : (α ⊕ s) → (α ⊕ β) := Sum.map id Subtype.val
  have fi : Function.Injective f := Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
  have ft : range f = t := by
    apply le_antisymm
    · rintro _ ⟨(x|x), rfl⟩
      · exact h.subset_extend _ (mem_range_self _)
      · exact x.prop
    · rintro (x|x) hx
      · exact ⟨.inl x,rfl⟩
      · exact ⟨.inr ⟨x,hx⟩,rfl⟩
  have eq : L.col = v ∘ f := funext (by rintro (_|_) <;> rfl)
  refine ⟨s, ?_, ?_⟩
  · change Function.Injective L.mulVec
    rw [Matrix.mulVec_injective_iff, eq, ← linearIndepOn_range_iff fi, ft]
    exact h.linearIndepOn_extend _
  · refine le_trans ?_ L.rank_le_card_width
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, eq, range_comp, ft]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact h.image_subset_span_image_extend _ ⟨Sum.inr j, trivial, rfl⟩

lemma Inj.extend {M : Mat a c} (hi : Inj σ M)
    {I : ℕ → Type} [∀ n, Fintype (I n)]
    (X : Mx I c) :
    ∃ (b : Coords σ) (f : ∀ n, b n → I n),
      Inj σ (cols M (fun n ↦ (X n).submatrix id (f n))) ∧
      ∀ᶠ n in σ.f, (X n).rank ≤ (pair a b).card n := by
  choose! s hs using fun n ↦ extend_cols (M n) (X n)
  replace hs := hi.mono hs
  let b' : Index := {val n := s n}
  have hb : b'.Fits σ := Index.fits_of_le c <| hs.mono fun n hn ↦
    le_trans (Fintype.card_le_of_injective _ Sum.inr_injective) (card_le_of_injective hn.1)
  exact ⟨⟨b',hb⟩, fun _ ↦ Subtype.val, hs.mono fun _ h ↦ h.1, hs.mono fun _ h ↦ h.2⟩

/-! ## Zero coordinates -/

abbrev noIndex : Index where
  val _ := Empty

lemma no_tendsto (σ : Scale) :
    Tendsto (fun n ↦ (σ.k n : ℝ) * noIndex.card n / σ.s n) σ.f (𝓝 0) := by
  simp [Index.card, noIndex]

abbrev noCoords (σ : Scale) : Coords σ :=
  ⟨noIndex, Index.fits_of_tendsto (no_tendsto σ)⟩

lemma cap_no (F) (σ) : cap F (noCoords σ) = 0 := by
  rw [cap, (noCoords σ).volume_eq (no_tendsto σ), zero_mul]

lemma Inj.empty (M : Mat (noCoords σ) a) : Inj σ M :=
  .of_forall fun _ _ _ _ ↦ funext (fun x ↦ Empty.elim x)

end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
