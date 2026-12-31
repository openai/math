module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Splice
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Halving in presence of a powered gate -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool

open CategoryTheory.Langlands

open Filter MeasureTheory
open scoped Ac

private theorem move_square {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix α α ℚ) (B : Matrix β β ℚ) (f : α → β) (hf : Function.Bijective f)
    (h : ∀ i j, B (f i) (f j) = A i j) :
    B * moveMatrix f = moveMatrix f * A := by
  classical
  ext i j
  obtain ⟨i, rfl⟩ := hf.2 i
  rw [mul_moveMatrix, h]
  simp [Matrix.mul_apply, moveMatrix_apply, hf.1.eq_iff]

variable {I : Type} {c : Clock I} {b d : I → ℕ} {α : Type} {X Y : PureWire c}

private theorem power_splice (p : Pattern b d) (e : Layout b α X) (f : Layout d α Y)
    (T : Matrix α α ℚ) (i : I) (hp : Function.Bijective (p i)) (x y) :
    power e T i (splice p e f i x) (splice p e f i y) =
      (power f T).tensor (power f T) i x y := by
  rw [power, Matrix.of_apply, splice_run, splice_run]
  simp only [Function.comp_apply]
  let u (x : (Y.tensor Y).idx i) := Sum.elim (f i x.1) (f i x.2)
  refine ((Equiv.ofBijective _ hp).prod_comp (fun j => T (u x j) (u y j))).trans ?_
  rw [Fintype.prod_sum_type]
  rfl

variable {K : Ac} [Tensor K] {F : Frame c K}

private theorem gate_splice (h : F.Law) (p : Pattern b d) (e : Layout b α X) (f : Layout d α Y)
    (T : Matrix α α ℚ) (hp : ∀ᶠ i in c.U.f, Function.Bijective (p i))
    (he : (Y.tensor Y).Matches X) :
    (F.mul Y Y).hom ≫ₐ F.move _ _ (splice p e f) ≫ₐ F.map X X (power e T) =
      F.map Y Y (power f T) ⊗ₐ F.map Y Y (power f T) ≫ₐ
      (F.mul Y Y).hom ≫ₐ F.move _ _ (splice p e f) := by
  rw [← Mor.seq_assoc (_ ⊗ₐ _), h.mul_nat (.refl _) (.refl _), Mor.seq_assoc]
  unfold Frame.move
  rw [← h.map_seq he (.refl _), ← h.map_seq (.refl _) he]
  refine congrArg _ (h.map_congr ?_)
  filter_upwards [hp] with i hi
  let := Fintype.ofFinite (X.idx i)
  let := Fintype.ofFinite ((Y.tensor Y).idx i)
  exact move_square _ _ _ (splice_bijective p e f i hi) (power_splice p e f T i hi)

variable [Abel K] [Measured K] [TensorMeasured K]

private theorem iso_square {X : K} (f : Mor X X) (hf : (f ⊗ₐ f).IsIso) : f.IsIso := by
  have e := (len K).rk_monic hf.monic
  rw [rk_tensor_map, len_tObj] at e
  have eq : (len K).rk f = len K X := by
    nlinarith [(len K).rk_nonneg f,(len K).nonneg X]
  exact (len_faithful K).isIso_iff.mpr ⟨eq, eq⟩

variable [LengthComplete K]

private theorem split_gate {U V : K} (u : IsoA (V ⊗ₒ V) U) (x : Score2 (Sb U)) (y : Score2 (Sb V))
    (hr : x = carry u (y.tensor y))
    (g : IsoA U U) (a : Mor V V) (sq : u.hom ≫ₐ g.hom = a ⊗ₐ a ≫ₐ u.hom) :
    ∃ r : IsoA V V, r.hom = a ∧
      x.pairLaw (carry g x) = y.pairLaw (carry r y) ∗ y.pairLaw (carry r y) := by
  have ha : a.IsIso := by
    apply iso_square
    have h := (u.hom_isIso.seq g.hom_isIso).seq u.inv_isIso
    rwa [sq, Mor.seq_assoc, u.hom_inv, Mor.seq_aid] at h
  have e : u.trans g = (ha.iso.tensor ha.iso).trans u := IsoA.ext sq
  refine ⟨ha.iso, rfl,?_⟩
  rw [hr, ← carry_trans, e, carry_trans, pairLaw_carry, carry_tensor]
  simp only [Score2.tensor, IndepPair.toScore_tensor2, IndepPair.pairLaw_tensor]
  rfl

theorem halve_gate {e} {x} (h : F.Valid) (hs : Spool F b α X e x)
    (p : Pattern b d) (hp : ∀ᶠ i in c.U.f, Function.Bijective (p i))
    (T : Matrix α α ℚ) (g : IsoA (F X) (F X)) (hg : g.hom = F.map X X (power e T)) :
    ∃ (Y : PureWire c) (f : Layout d α Y) (y : F.Flag Y) (r : IsoA (F Y) (F Y)),
      Spool F d α Y f y ∧ r.hom = F.map Y Y (power f T) ∧
      x.pairLaw (carry g x) = y.pairLaw (carry r y) ∗ y.pairLaw (carry r y) := by
  obtain ⟨Y, f, y, i, hy, hi, he⟩ := hs.halve p h hp
  let u := (F.mul Y Y).trans i.toIsoA
  have hs' : x = carry u (y.tensor y) := he.trans (carry_trans ..).symm
  have sq : u.hom ≫ₐ g.hom = F.map Y Y (power f T) ⊗ₐ F.map Y Y (power f T) ≫ₐ u.hom := by
    change (_ ≫ₐ i.hom) ≫ₐ _ = _ ≫ₐ _ ≫ₐ i.hom
    rw [hi, hg, Mor.seq_assoc]
    exact gate_splice h.toLaw p e f T hp i.matches'
  obtain ⟨r, hr⟩ := split_gate u x y hs' g _ sq
  exact ⟨Y, f, y, r, hy, hr⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool
