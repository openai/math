module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.RealizationDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rectangles on one color
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave

open Set

namespace Block

variable {b c : Block} {w : ℝ}

@[simp] lemma age_self : b.age b.h = b := rfl
@[simp] lemma age_x (h : ℝ) : (b.age h).x = b.x := rfl
@[simp] lemma age_ℓ (h : ℝ) : (b.age h).ℓ = b.ℓ := rfl
@[simp] lemma age_h (h : ℝ) : (b.age h).h = h := rfl
@[simp] lemma age_band (h : ℝ) : (b.age h).band = b.band := rfl
@[simp] lemma age_age (h h' : ℝ) : (b.age h).age h' = b.age h' := rfl

lemma age_le_age {u v : ℝ} (hband : b.band ⊆ c.band) (h : u ≤ v) : b.age u ≤ c.age v :=
  ⟨hband, h⟩

lemma age_le {u : ℝ} (h : u ≤ b.h) : b.age u ≤ b := ⟨.rfl, h⟩

lemma Weak.age (hb : b.Weak w) {u : ℝ} (hu : u ∈ Icc 0 b.h) : (b.age u).Weak w :=
  ⟨hb.ℓ_nonneg, hu.1, hb.short, (mul_le_mul_of_nonneg_left hu.2 hb.ℓ_nonneg).trans hb.fits⟩

lemma Weak.sub (hc : c.Weak w) (hℓ : 0 ≤ b.ℓ) (hh : 0 ≤ b.h) (h : b ≤ c) : b.Weak w := by
  have : b.ℓ ≤ c.ℓ := by
    rcases hℓ.eq_or_lt with h0|h0
    · exact h0.ge.trans hc.ℓ_nonneg
    · obtain ⟨_, _⟩ := (Ioc_subset_Ioc_iff (lt_add_of_pos_right _ h0)).mp h.1
      linarith
  exact ⟨hℓ, hh, this.trans hc.short, (mul_le_mul this h.2 hh hc.ℓ_nonneg).trans hc.fits⟩

end Block

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

lemma disjoint_of_sum {f : Bool → L} (h : rk (⨆ i, f i) = ∑ i, rk (f i)) :
    Disjoint (f true) (f false) := by
  rw [iSup_bool_eq, Fintype.sum_bool] at h
  rw [disjoint_iff]
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [rk_bot]
  linarith [rk_sup_add_rk_inf (f true) (f false)]

namespace RectOK

variable {w : ℝ} {rect : Block → L}

theorem disjoint (R : RectOK w rect) {a b : Block} (ha : a.Weak w) (hb : b.Weak w)
    (hd : Disjoint a.band b.band) (hfit : a.ℓ * a.h + b.ℓ * b.h ≤ w) :
    Disjoint (rect a) (rect b) := by
  have := R.direct (fun z : Bool => if z then a else b)
    (by rintro (_ | _) <;> assumption)
    (by rintro (_ | _) (_ | _) h <;> first | exact hd | exact hd.symm | exact (h rfl).elim)
    (by simpa)
  exact disjoint_of_sum this

theorem complement (R : RectOK w rect) {b : Block} (hb : b.Weak w) :
    ∃ y, IsCompl (rect b) y := by
  let b' : Block := ⟨b.x + b.ℓ, 1/2, 2 * (w - b.ℓ * b.h)⟩
  have fit : b.ℓ * b.h + b'.ℓ * b'.h = w := by dsimp [b']; ring
  have hb' : b'.Weak w :=
    ⟨by norm_num [b'], mul_nonneg (by norm_num) (sub_nonneg.mpr hb.fits), by norm_num [b'],
     fit ▸ le_add_of_nonneg_left (mul_nonneg hb.ℓ_nonneg hb.h_nonneg)⟩
  have hd := R.disjoint hb hb' (Set.disjoint_left.mpr fun x h h' => h'.1.not_ge h.2) fit.le
  refine ⟨_, hd, ?_⟩
  rw [codisjoint_iff]
  apply eq_of_le_of_rk_ge le_top
  have e := rk_sup_add_rk_inf (rect b) (rect b')
  rw [hd.eq_bot, rk_bot, add_zero, R.rank hb, R.rank hb', ← mul_add, ← add_div, fit,
    div_self R.pos.ne', mul_one] at e
  exact e.ge

end RectOK

omit [CutOK L] in
/-- With no marked axes, a plain geometry is a valid pavement. -/
lemma Pavement.valid_empty {ι S : Type} [Fintype ι] [IsEmpty ι] [Nontrivial S]
    {w : ℝ} {P : Pavement ι S L} (h : RectOK w P.rect) :
    P.Valid w where
  toRectOK := h
  sites := inferInstance
  jet_one _ := isEmptyElim
  jet_mono _ _ _ := isEmptyElim
  jet_direct _ := isEmptyElim
  rank_le_tile := by intros; simp [tile]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
