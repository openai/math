module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Double

/-!
# Constructing lots for rectangular masks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Lot Triangle

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
namespace Lot

def quarter : I := ⟨1/4, by norm_num, by norm_num⟩

abbrev cutback (L : Lot P) : Cost P := L.box quarter quarter

abbrev portion (p : P) : P := (quarter : ℝ) • p

abbrev gap (p : P) : P := (1 - (quarter : ℝ)) • p

omit [Lattice P] [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
lemma portion_four (p : P) : portion ((4 : ℝ) • p) = p := by
  simp only [portion, quarter, smul_smul]
  norm_num

lemma apart {p a : P} (h : Apart p a) : Apart (portion p) (gap a) :=
  (h.symm.smul (lo _)).symm.smul (sub_nonneg.mpr (hi _))

end Lot

variable {A : Chart P} {w : Widths}

variable {p q a b : P} {x y : ℕ} {d : Cost P}

omit [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
lemma Passage.vol {a' : Cost P} (h : Passage x y p q d a') (A : Chart P) (w : Widths) :
    A.vol w d ≤ A.vol w a' := by
  have grow (e : Cost P) (x : ℕ) (a : P) (ha : 0 ≤ a) :
      A.vol w e ≤ A.vol w (e + poi x a) := by
    rw [Y.vol _ _ _ x, vol_add]
    exact mul_le_mul_of_nonneg_left
      (max_le_max (le_add_of_nonneg_right (width_nonneg A ha)) le_rfl)
      (A.rest_nonneg ..)
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact (grow d x a ha.snd).trans (grow _ _ _ hb.snd)

/-- A unit pole available as auxiliary for `p`. -/
structure Room (A : Chart P) (p a : P) : Prop where
  apart : Apart p a
  width : A.width a = 1

lemma Room.fit (h : Room A p a) {t : ℝ} (ht : 0 ≤ t) :
    ∃ a, Apart p a ∧ A.width a = t :=
  ⟨_, h.apart.smul ht, by rw [map_smul, h.width, smul_eq_mul, mul_one]⟩

abbrev four (p : P) : P := (4 : ℝ) • p

variable {p' q' : P}

lemma shorten (hne : x ≠ y)
    (hp : Room A p' a) (hq : Room A q' b)
    (wx : A.width p ≤ A.wide w (.inl x) d) (wy : A.width q ≤ A.wide w (.inl y) d) :
    ∃ e, Passage x y p' q' e d ∧ A.width p = A.wide w (.inl x) e ∧
      A.width q = A.wide w (.inl y) e := by
  obtain ⟨u, hu, wu⟩ := hp.fit (sub_nonneg.mpr wx)
  obtain ⟨v, hv, wv⟩ := hq.fit (sub_nonneg.mpr wy)
  refine ⟨d - poi y v - poi x u, ⟨_, _, hu, hv, by rw [sub_add_cancel, sub_add_cancel]⟩, ?_, ?_⟩
  · rw [wide_sub, wide_sub_ne _ _ _ hne, wu, sub_sub_cancel]
  · rw [wide_sub_ne _ _ _ hne.symm, wide_sub, wv, sub_sub_cancel]

lemma runway (hne : x ≠ y)
    (hp : Room A p' a) (hq : Room A q' b)
    (sub : ∀ t, Apart p' t → Apart p t) (sub' : ∀ t, Apart q' t → Apart q t)
    (wx : A.width p = A.wide w (.inl x) d) (wy : A.width q = A.wide w (.inl y) d) :
    ∃ L : Lot P, L.x = x ∧ L.y = y ∧ L.p = four p ∧ L.cutback = d ∧
      Passage x y p' q' d L.d ∧ L.Proper A w ∧ Apart (four q) L.b ∧ A.width (four q) = A.width L.b := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have sp (t) (ht : Apart p' t) : Apart (four p) t := ((sub _ ht).symm.smul h4).symm
  have sq (t) (ht : Apart q' t) : Apart (four q) t := ((sub' _ ht).symm.smul h4).symm
  obtain ⟨u, hu, wu⟩ := hp.fit (width_nonneg A (sp _ hp.apart).fst)
  obtain ⟨v, hv, wv⟩ := hq.fit (width_nonneg A (sq _ hq.apart).fst)
  refine ⟨⟨d + poi y (gap v) + poi x (gap u), x, y, four p, u, v⟩, rfl, rfl, rfl, ?_,
    ?_, ⟨hne, sp _ hu, hv.snd, ?_, ?_, wu.symm⟩, sq _ hv, wv.symm⟩
  · simp only [cutback, box, gap, add_sub_cancel_right]
  · have := sub_nonneg.mpr (hi quarter)
    exact ⟨gap u, gap v, hu.smul this, hv.smul this, add_right_comm ..⟩
  · dsimp only
    rw [wide_add, wide_add_ne _ _ _ hne, gap, map_smul, wu, four, map_smul, wx]
    simp only [smul_eq_mul, quarter]
    ring
  · dsimp only
    rw [wide_add_ne _ _ _ hne.symm, wide_add, gap, map_smul, wv, four, map_smul, wy]
    simp only [smul_eq_mul, quarter]
    ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
