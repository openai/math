module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Model
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Half

/-!
# Shared cells on apartment overlaps

Pair of cells built by simultaneous cuts at common sites. Includes halves,
strips, and cuts *on* noncentral strips even at threshold zero.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement

open Vertical Assembly Model

variable {p : ℕ} [Fact p.Prime] {N L : Type} {d : Data p N L}
  {M : Model d} {a : Apt N} {w v : d.W} {t : ℝ} {c : Cell Plane}

public inductive Shared (a a' : Apt N) : Cell Plane → Cell Plane → Prop where
  | top : Shared a a' ⊤ ⊤
  | bot : Shared a a' ⊥ ⊥
  | cut {c c'} (h : Shared a a' c c') {ℓ ℓ' : Plane} {b : ℝ}
      (he : a.site ℓ = a'.site ℓ') (hc : c.CanCut ℓ b) (hc' : c'.CanCut ℓ' b) :
      Shared a a' (c.cut ℓ b hc) (c'.cut ℓ' b hc')

variable {a' : Apt N} {c' : Cell Plane} {ℓ : Plane} {b k : ℝ}

private lemma can (hk : 0 < k) (h : c.CanCut ℓ b) : (c.dilate k).CanCut ℓ (k*b) := by
  rcases h with hb | ⟨hn,hc⟩
  · exact .inl (mul_ne_zero hk.ne' hb)
  · exact .inr ⟨hn, mt (Cell.isCentral_dilate k).mp hc⟩

private lemma scale (hk : 0 < k) (h : c.CanCut ℓ b) :
    (c.cut ℓ b h).dilate k = (c.dilate k).cut ℓ (k*b) (can hk h) := by
  ext
  rw [Cell.mem_dilate, Cell.mem_cut, Cell.mem_cut, Cell.mem_dilate,
    real_inner_smul_right, inv_mul_lt_iff₀ hk]

public lemma Shared.dilate (h : Shared a a' c c') (hk : 0 < k) :
    Shared a a' (c.dilate k) (c'.dilate k) := by
  induction h with
  | top => rw [Cell.dilate_top]; exact .top
  | bot => rw [Cell.dilate_bot]; exact .bot
  | cut _ he _ _ ih => rw [scale hk, scale hk]; exact ih.cut he _ _

public lemma Shared.common [M.SpectrumLaw] (h : Shared a a' c c') (x : M.A w t) :
    (M.cuts w t a).On c x ↔ (M.cuts w t a').On c' x := by
  induction h with
  | top => exact iff_of_true (CellCuts.on_top ..) (CellCuts.on_top ..)
  | bot => simp only [CellCuts.On, CellCuts.proj_bot]
  | cut _ he _ _ ih => exact Parapet.cut_overlap he ih

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement
