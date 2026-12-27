module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussianUL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ultra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Pieces


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tile
open _root_.CategoryTheory CategoryTheory SharedCat Filter Gauss Rectangle

attribute [local instance 2000] Preorder.smallCategory

variable {ι : Type} [Fintype ι] {P : ι → Pencil} {u : Factorial}

/-- A panel which works up to widths A. -/
structure Blank (u : Factorial) (P : ι → Pencil) (A : ι → ℚ) where
  C : TensorCat.{0}
  gaussian : Gaussian C
  T : Panel P C
  shifts : T.ShiftsJets
  portrait {a} : a ≤ A → Wire.Portrait u a (factor a) (T.jets a)
  sharp {a} : a ≤ A → (∀ i, 0 < a i) → (T.wire a).square.IsSharp (factor a * factor a)

section Grading
open scoped NNReal

/-- The square goes in grade 2: tensor comparison. -/
def squareImage {C : TensorCat.{0}} (W : Wire C) (w : Multiplicative ℤ →* ℝ≥0ˣ) :
    W.square.Image (Wire.square (W.mapLeftExact (Pieces.single w C 1)))
      (Pieces.weight w 1 * Pieces.weight w 1) where
  F := Pieces.single w C (1+1)
  scale X := (Pieces.len_single ..).trans (by rw [Pieces.weight_add])
  app _ := (Pieces.singleTensor ..).symm
  naturality h := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Pieces.singleTensor_naturality w C 1 1 (W.incl h.1) (W.incl h.2)).symm

omit [Fintype ι] in
/-- Normalize, preserving portraits, sharp square and Gaussianity. -/
lemma boost {A : ι → ℚ} (p : JetPackage.{0} u P A) {r : ℝ} (hr : 0 < r) :
    ∃ (C : TensorCat.{0}) (W : Wire C) (J : W.Jets P),
      Gaussian C ∧ Wire.Portrait u A r J ∧ W.square.IsSharp (r*r) := by
  let w : Multiplicative ℤ →* ℝ≥0ˣ := zpowersHom _ (Pieces.gradeOf hr).toMul
  have h : Pieces.weight w 1 = r := by
    simp [Pieces.weight, w, zpowersHom_apply]
    rfl
  let E := Sheet.Image.ofFunctor p.W (Pieces.single w p.C 1) (fun X => Pieces.len_single ..)
  have hp : Wire.Portrait u A 1 p.J := ⟨p.lengths,p.compat,p.displays⟩
  rw [← h]
  refine ⟨TensorCat.of (Pieces w p.C),_,E.jets p.J,p.gaussian.pieces w,?_,?_⟩
  · simpa only [mul_one] using E.portrait hp
  · simpa only [mul_one] using (squareImage p.W w).sharp p.sharp

end Grading

lemma blank_exists [∀ i, (P i).IsArith] {A : ι → ℚ} (hA : ∀ i : ι, 0 < A i)
    (p : JetPackage.{0} u P A) : Nonempty (Blank u P A) := by
  obtain ⟨C,_,_,g,h,s⟩ := boost p (factor_pos.mpr hA)
  refine ⟨⟨C,g,Wire.JetsCompat.trim A h.compat,
    Wire.JetsCompat.shifts_trim A h.compat, h.trim_factor hA, ?_⟩⟩
  intro a e ha
  exact Wire.sharp_subwire (factor_pos.mpr ha) (factor_pos.mpr hA)
    (h.trim_factor hA e).len h.len s (Wire.JetsCompat.trimInc A h.compat a)
    (fun _ => inferInstance)

variable {A : ℕ → ι → ℚ} (b : ∀ n, Blank u P (A n)) {v : Ultrafilter ℕ}
variable (ha : ∀ a, ∀ᶠ n in v, a ≤ A n)

include ha in
lemma length (p a) :
    ∀ᶠ n in v, ((b n).T.wire a).HasLengthsBelow (factor a) p :=
  (ha a).mono fun n e => ((b n).portrait e).len.below _

abbrev ul (v : Ultrafilter ℕ) := Ultra.std (fun n => (b n).C.carrier) v

include ha in
lemma bounded (X : Rectangle ι) :
    (ul b v).Bounded (fun n => (b n).T.W.obj X) :=
  Wire.bounded_ultra_of_local (fun n => (b n).T.wire X.2) (fun p => length b ha p X.2) X.1

variable [CountablyIncomplete v]

include b ha in
lemma assemble [Nonempty ι] (arith : ∀ i, (P i).IsArith) (land : ∀ i, (P i).IsGeom) :
    Nonempty (TilePackage.{0} u P) := by
  let S : Sheet (Rectangle ι) (ul b v).UL :=
    Sheet.ultra _ (fun n => (b n).T.W) (bounded b ha)
  choose J _ hd hj using fun a => Wire.exists_jets_ultra
    (fun n => (b n).T.wire a) (fun p => bounded b ha (p,a)) (fun n => (b n).T.jets a)
    (fun p => length b ha p a) (fun n => Panel.ShiftsJets.compat (b n).shifts a)
    (fun p => (ha a).mono fun n e => ((b n).portrait e).displays p)
  let T : Panel P (ul b v).UL := ⟨S,fun x => J x.2 x.1⟩
  have level X i x t : (T.jet X i x).level t =
      (ul b v).cut _ (fun n => ((b n).T.jet X i x).level t) :=
    hj X.2 X.1 i x t
  have shifts : T.ShiftsJets := by
    intro X Y e i x t
    rw [level,level]
    unfold T S
    rw [Sheet.ultra_incl, ← Ultra.cut_pull]
    exact (ul b v).cut_congr _ (.of_forall fun n => (b n).shifts e i x t)
  have prints : T.Prints u :=
    Panel.prints_of_portrait shifts fun a =>
      ⟨Wire.lengths_ultra (fun n => (b n).T.wire a) (fun p => bounded b ha (p,a))
        (fun p => length b ha p a), shifts.compat a, hd a⟩
  have sharp (a) (hp : ∀ i, 0 < a i) : (T.wire a).square.IsSharp (factor a * factor a) :=
    Wire.ultra_square_sharp (fun n => (b n).T.wire a) (fun p => bounded b ha (p,a))
      ((ha a).mono fun n e => (b n).sharp e hp)
  exact ⟨⟨TensorCat.of (ul b v).UL, Gaussian.ul_std v (fun n => (b n).gaussian), T,
    prints.complete arith land sharp, prints.displays, sharp⟩⟩

public theorem exists_tile [Nonempty ι]
    (u : Factorial) (P : ι → Pencil) (hgeom : ∀ i, (P i).IsGeom) :
    Nonempty (TilePackage.{0} u P) := by
  have arith : ∀ i, (P i).IsArith := fun i => (hgeom i).radical.isArith
  let A (n : ℕ) (_ : ι) : ℚ := (n:ℚ)+1
  have hp (n i) : 0 < A n i := by unfold A; positivity
  obtain ⟨s⟩ := exists_jetSystem u (fun z : ℕ × ι => P z.2) (fun _ => hgeom _)
    (fun z => A z.1 z.2) (fun z => hp _ z.2)
  have blanks n : Nonempty (Blank u P (A n)) :=
    blank_exists (hp n) (s.package (⟨Prod.mk n, fun _ _ h => congrArg Prod.snd h⟩ : ι ↪ ℕ × ι))
  refine assemble (v:=Ultrafilter.of atTop) (fun n => (blanks n).some) ?_ arith hgeom
  intro a
  apply Ultrafilter.of_le
  refine eventually_all.mpr fun i => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (a i))] with n hn
  exact le_add_of_le_of_nonneg hn zero_le_one

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tile
