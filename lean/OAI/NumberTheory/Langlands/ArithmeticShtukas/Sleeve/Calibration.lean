module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Prototype
public import OAI.NumberTheory.Langlands.Aperture
public import OAI.NumberTheory.Langlands.IntegerDb
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Wires.WindowLength

/-! # Single rate in effective coefficients -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open DG _root_.CategoryTheory Depths
open scoped Ac

variable [Db.Law]

section

variable {A : Ac.{0}} [Abel A] [Measured A] [QLinear A]

public lemma up_pure (M : A) :
    (Db.price A).Icc 0 0 ((Db.up A).obj M) :=
  (Db.integral A).pure_iHeart (Db.unit A M)

lemma from_up {v} (p : (Db.price A).Icc 0 0 v) :
    ∃ M, Nonempty ((Db.up A).obj M ≅ v) := by
  obtain ⟨M, ⟨i⟩⟩ := (Db.unit_equiv A).essSurj
    ⟨v, p.1 (by norm_num), (Db.price A).low_mono p.2 (by norm_num)⟩
  exact ⟨M, ⟨i.unheart⟩⟩

public lemma narrow_up {D : TriCat.{0}} {Q : Price D} {L : (Db A).triCat ⥤ D} {a}
    (h : ∀ M, Q.Icc (-a) a (L.obj ((Db.up A).obj M))) :
    SendsNarrow (Db.price A) Q L a := by
  intro v p
  obtain ⟨M, ⟨i⟩⟩ := from_up p
  exact ⟨fun _ t => Q.high_iso ((h M).1 t) (L.mapIso i),
    Q.low_iso (h M).2 (L.mapIso i)⟩

public lemma wraps_up {M N : A}
    {g : Mor M N} (epi : g.Epic) {h : Mor N M} (mono : h.Monic) :
    Wraps (Db.price A) ((Db.up A).obj M) ((Db.up A).obj N) := by
  have t : ShortExactA g.ker.incl g := ⟨g.ker.incl_monic, g.exact_ker, epi⟩
  have u : ShortExactA h h.range.proj := ⟨mono, h.exact_range, h.range.proj_epic⟩
  exact ⟨up_pure N, ⟨_, up_pure _, ((Db.seed A).short t).ext⟩,
    ⟨_, up_pure _, ((Db.seed A).short u).ext⟩⟩

lemma calibrated_up (h : ∀ ℓ : Length A ℝ, ∃ r, ∀ M, ℓ M = r * len A M) :
    SingleRate (Db.price A) := by
  intro z q b
  let ℓ : Length A ℝ :=
    { toFun := fun M => z ((Db.up A).obj M)
      zero := q.isZero ((Db.price A).mass_eq_zero_iff.mp ((Db.up_mass A 0).trans (len A).zero))
      add := fun t => q ((Db.seed A).short t).ext
      nonneg := fun M => b _ (up_pure M) }
  obtain ⟨r, hr⟩ := h ℓ
  refine ⟨r, fun v p => ?_⟩
  obtain ⟨M, ⟨i⟩⟩ := from_up p
  rw [← q.iso i, ← (Db.price A).mass_iso i, Db.up_mass]
  exact hr M

end

public lemma calibrated_aperture {N C : Ac.{0}} [Abel C] [Depths C] [Measured C] [QLinear C]
    (W : Wires N C) [W.Rich] (w : {x : ℝ // 0 < x}) :
    SingleRate (Db.price (Aperture C w)) := by
  apply calibrated_up
  intro ℓ
  obtain ⟨X, hx⟩ := W.has_rank 1 zero_le_one
  let r := ℓ (W.aperture w X)
  refine ⟨r, fun M => ?_⟩
  rw [Aperture.len_eq, ← mul_div_assoc, ← div_mul_eq_mul_div]
  refine W.len_ext ℓ w.2 X (hx.symm ▸ zero_lt_one) ?_ M
  rw [W.len_pane, max_eq_left w.2.le, hx, mul_one, div_mul_cancel₀ _ w.2.ne']
  rfl
