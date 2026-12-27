module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti

/-!
# Betti-coordinate connection across root change

For two comparable stars, restrict with identity message in the Betti
template. Its matrix of scalar coefficients has profile the Gaussian
signature matrix of the connector. This is an integral statement at
the level of Wide systems, not just arch bands.

* `Ribbon.bettiConnection`, `Ribbon.bettiConnection_writes`
* `Ribbon.bettiConnection_of_gauss`, `Ribbon.betaCol_res_row_of_gauss`:
  consequence when the sign is fixed over the new mask
* `Ribbon.bettiCol_res`, `Ribbon.bettiRow_res`: naturality same-root
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4

open Common

namespace Coeff

/-- Conjugation on negative sign, identity on positive sign. -/
def signature (A : Coeff) (s : ℤˣ) : Matrix A.ι A.ι ℤ :=
  if s = 1 then 1 else A.conj

variable (A : Coeff)

@[simp] lemma signature_one : A.signature 1 = 1 := by simp [signature]

@[simp] lemma signature_neg_one : A.signature (-1) = A.conj := by simp [signature]

lemma signature_inv (s : ℤˣ) : A.signature s⁻¹ = A.signature s := by simp [signature]

lemma template_act_eq_signature (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    A.template.act ℓ g = (A.signature (gaussChar g)).castInt ℤ_[ℓ] := by
  rw [signature]
  unfold template
  rw [invol_act]
  split
  · exact (Matrix.castInt_one _).symm
  · rfl

lemma template_act_div (ℓ : Nat.Primes) (x y : GalAbs ℚ) :
    A.template.act ℓ (y / x) = (A.signature (gaussChar (x / y))).castInt ℤ_[ℓ] := by
  rw [template_act_eq_signature, ← inv_div x, map_inv, signature_inv]

private lemma component_calc (i j : A.ι) (ℓ : Nat.Primes) (x y : GalAbs ℚ) :
    ((Matrix.single () j (1 : ℤ)).castInt ℤ_[ℓ] * A.template.act ℓ y) *
      (A.template.act ℓ x⁻¹ * (Matrix.single i () (1 : ℤ)).castInt ℤ_[ℓ]) =
      A.signature (gaussChar (x/y)) j i • (1 : Matrix Unit Unit ℤ_[ℓ]) := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (A.template.act ℓ y), ← map_mul,
    ← div_eq_mul_inv, template_act_div, ← Matrix.castInt_mul, ← Matrix.castInt_mul,
    Matrix.single_mul_mul_single, one_mul, mul_one]
  ext ⟨⟩ ⟨⟩
  simp

end Coeff

namespace Ribbon

variable {C : Context} {X Y : Ribbon} {A : Coeff}

lemma Writes.zsmul_int {m : X.wide C ⟶ Y.wide C} {φ : Signal X Y}
    (h : Writes m φ) (n : ℤ) :
    Writes (n • m) (n • φ) := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul, zero_smul]; exact .zero h.src h.tgt h.le
  | succ n ih => rw [add_smul, add_smul, one_smul, one_smul]; exact ih.add h
  | pred n ih => rw [sub_smul, sub_smul, one_smul, one_smul]; exact ih.sub h

/-- Betti message of root change read vertically in scalar coordinates. -/
def bettiConnection (C) (X Y : Ribbon) (A : Coeff) (i j : A.ι) :
    (X.tag 1).wide C ⟶ (Y.tag 1).wide C :=
  bettiCol C X A i ≫ res C (X.betti A) (Y.betti A) ≫ bettiRow C Y A j

lemma bettiConnection_fits {w}
    (h : Link C (X.betti A) (Y.betti A))
    (fits : (res C (X.betti A) (Y.betti A)).Fits w)
    (i j : A.ι) : (bettiConnection C X Y A i j).Fits w := by
  have hx : X.Valid C := h.src.tag _
  have hy : Y.Valid C := h.tgt.tag _
  simpa only [bettiConnection, mul_one, one_mul] using (bettiCol_fits hx A i).comp
    (fits.comp (bettiRow_fits hy A j))

private lemma tag_signal (X Y : Ribbon) (b : Wrd Unit) (ℓ g) :
    signal (X.tag b) (Y.tag b) (identity _ _) ℓ g = (1 : Matrix b.ι b.ι ℤ_[ℓ]) := by
  change (align b.ι b.ι).castInt _ = _
  rw [align_self, Matrix.castInt_one]

private lemma betti_color_out (X : Ribbon) (A : Coeff) (M : Matrix Unit A.ι ℤ) (ℓ g) :
    color (X.betti A) (X.tag 1) M ℓ g =
      M.castInt _ * A.template.act ℓ (g X.star.root) :=
  congrArg (· * A.template.act ℓ (g X.star.root)) (Matrix.one_mul (M.castInt ℤ_[ℓ]))

private lemma betti_color_in (X : Ribbon) (A : Coeff) (M : Matrix A.ι Unit ℤ) (ℓ g) :
    color (X.tag 1) (X.betti A) M ℓ g =
      A.template.act ℓ ((g X.star.root)⁻¹) * M.castInt _ :=
  Matrix.mul_one _

lemma bettiConnection_writes (h : Link C (X.betti A) (Y.betti A))
    (i j : A.ι) :
    Writes (bettiConnection C X Y A i j)
      (fun ℓ g =>
        A.signature (gaussChar (g X.star.root / g Y.star.root)) j i •
          signal (X.tag 1) (Y.tag 1) (identity _ _) ℓ g) := by
  have hx : X.Valid C := h.src.tag _
  have hy : Y.Valid C := h.tgt.tag _
  apply ((paints_of_scalar hx A _).writes.comp
      (h.writes.comp (paints_to_scalar hy A _).writes)).congr
  intro ℓ t g _
  rw [betti_color_out, betti_color_in, tag_signal, tag_signal, Matrix.mul_one]
  exact Coeff.component_calc A i j ℓ ..

/-- If the Gaussian sign across the connector is fixed at the target
mask, then the Betti matrix coefficients of the transition are signed
multiples of the bare transition. -/
lemma bettiConnection_of_gauss (h : Link C (X.betti A) (Y.betti A))
    (k : Link C (X.tag 1) (Y.tag 1)) {s : ℤˣ}
    (hs : ∀ t g, Y.star.Positive t g →
      gaussChar (g X.star.root / g Y.star.root) = s)
    (i j : A.ι) :
    bettiConnection C X Y A i j = A.signature s j i • res C (X.tag 1) (Y.tag 1) := by
  refine (bettiConnection_writes h i j).detect (k.writes.zsmul_int _) fun ℓ t g pos => ?_
  rw [hs t g pos]
  rfl

private lemma localMap_zsmul_int (m : X.wide C ⟶ Y.wide C) (n : ℤ) (v) :
    (n • m).localMap v = n • m.localMap v := by
  let f : (X.wide C ⟶ Y.wide C) →+ _ :=
    { toFun := fun x => x.localMap v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_zsmul f _ _

/-- Fixed-sign formula on the arch band of any primary transition. -/
lemma betaCol_res_row_of_gauss {P : Primary} {c d : ℝ}
    (h : Link C (X.prim P c) (Y.prim P d))
    (j : Link C (X.betti P.obj) (Y.betti P.obj))
    (k : Link C (X.tag 1) (Y.tag 1)) {s : ℤˣ}
    (hs : ∀ t g, Y.star.Positive t g →
      gaussChar (g X.star.root / g Y.star.root) = s)
    (a b : P.obj.ι) :
    betaCol C X P c a ≫
      (res C (X.prim P c) (Y.prim P d)).localMap (.infinite ratInf) ≫
      betaRow C Y P d b =
    P.obj.signature s b a • (res C (X.tag 1) (Y.tag 1)).localMap (.infinite ratInf) := by
  rw [betaCol_res_row h j, ← localMap_zsmul_int]
  exact congrArg (fun m => m.localMap _) (bettiConnection_of_gauss j k hs a b)

lemma paint_res_same_root {a b : Wrd Unit}
    (h : Link C (X.tag a) (Y.tag a))
    (k : Link C (X.tag b) (Y.tag b))
    {M : Matrix b.ι a.ι ℤ}
    (p : Paints C (X.tag a) (X.tag b) M)
    (q : Paints C (Y.tag a) (Y.tag b) M)
    (e : X.star.root = Y.star.root) :
    paint C (X.tag a) (X.tag b) M ≫ res C (X.tag b) (Y.tag b) =
    res C (X.tag a) (Y.tag a) ≫ paint C (Y.tag a) (Y.tag b) M := by
  refine (p.writes.comp k.writes).detect (h.writes.comp q.writes) fun ℓ t g _ => ?_
  rw [tag_signal, tag_signal, Matrix.one_mul, Matrix.mul_one,
    color_apply, color_apply]
  rw [show (X.tag b).star.root = (Y.tag b).star.root from e,
    show (X.tag a).star.root = (Y.tag a).star.root from e]
  rfl

lemma bettiCol_res (h : Link C (X.betti A) (Y.betti A))
    (k : Link C (X.tag 1) (Y.tag 1)) (e : X.star.root = Y.star.root)
    (i : A.ι) :
    bettiCol C X A i ≫ res C (X.betti A) (Y.betti A) =
    res C (X.tag 1) (Y.tag 1) ≫ bettiCol C Y A i := by
  have hx : X.Valid C := h.src.tag _
  have hy : Y.Valid C := h.tgt.tag _
  exact paint_res_same_root k h (paints_of_scalar hx A _) (paints_of_scalar hy A _) e

lemma bettiRow_res (h : Link C (X.betti A) (Y.betti A))
    (k : Link C (X.tag 1) (Y.tag 1)) (e : X.star.root = Y.star.root)
    (i : A.ι) :
    bettiRow C X A i ≫ res C (X.tag 1) (Y.tag 1) =
    res C (X.betti A) (Y.betti A) ≫ bettiRow C Y A i := by
  have hx : X.Valid C := h.src.tag _
  have hy : Y.Valid C := h.tgt.tag _
  exact paint_res_same_root h k (paints_to_scalar hx A _) (paints_to_scalar hy A _) e

end Ribbon

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
