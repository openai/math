module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Affine
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinaryPairing

/-!
# Cost estimates for divided powers in varying degree
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

open OAI.NumberTheory.Transcendence Matrix Coefficients

variable {r : ThermalInput} {s t : GrowthTerm}

namespace WithinBound

open BinarySym Modularity.Pat

variable {k : ℕ}

lemma fiberCard (hk : WithinBound r k s) (i : Fin (k+1)) :
    WithinBound r (fiber i).card (.chain .rise ((GrowthTerm.const 2).join s)) := by
  apply (WithinBound.num.natPow hk).smaller
  simpa [DP.Bit, Fintype.card_fun] using Finset.card_le_univ (fiber i)

private lemma cardK (hk : WithinBound r k s) : WithinBound r (Fintype.card (Fin k)) s := by simpa

variable {R : Type} [CommRing R] [HeightBound R] [BoundedArithmetic R]

lemma binaryGradeBound :
    BoundExists fun q => ∀ {r} {k : ℕ} {x : Fin 2 → R},
      WithinBound r k s → WithinBound r x t → WithinBound r (grade k x) q := by
  start_ticket
  intro r k x hk hx
  apply WithinBound.pi; intro i
  rw [grade_bits]
  exact sumAll hk.cardK fun _ => hx.ap _

lemma binaryGrade {x : Fin 2 → R} (hk : WithinBound r k s) (hx : WithinBound r x t) :
    WithinBound r (grade k x) ((binaryGradeBound (R := R) (s := s) (t := t)).bill) :=
  binaryGradeBound.pay hk hx

lemma binaryTangentBound :
    BoundExists fun q => ∀ {r} {k : ℕ} {x : DP.Mat R},
      WithinBound r k s → WithinBound r x t → WithinBound r (tangent k x) q := by
  start_ticket
  intro r k x hk hx
  apply WithinBound.mat; intro i j
  rw [tangent_apply]
  exact sum (hk.fiberCard _) fun _ _ => sumAll hk.cardK fun _ => .ite _ (hx.entry _ _) .fixed

lemma binaryTangent {x : DP.Mat R} (hk : WithinBound r k s) (hx : WithinBound r x t) :
    WithinBound r (tangent k x) ((binaryTangentBound (R := R) (s := s) (t := t)).bill) :=
  binaryTangentBound.pay hk hx

lemma binaryMatBound :
    BoundExists fun q => ∀ {r} {k : ℕ} {x : DP.Mat R},
      WithinBound r k s → WithinBound r x t → WithinBound r (DP.mat k x) q := by
  start_ticket
  intro r k x hk hx
  apply WithinBound.mat; intro i j
  rw [mat_apply]
  exact sum (hk.fiberCard _) fun _ _ => prodAll hk.cardK fun _ => hx.entry _ _

lemma binaryMat {x : DP.Mat R} (hk : WithinBound r k s) (hx : WithinBound r x t) :
    WithinBound r (DP.mat k x) ((binaryMatBound (R := R) (s := s) (t := t)).bill) :=
  binaryMatBound.pay hk hx

lemma binaryGLBound :
    BoundExists fun q => ∀ {r} {k : ℕ} {x : GL (Fin 2) R},
      WithinBound r k s → WithinBound r x t → WithinBound r (gl k x) q := by
  start_ticket
  intro r k x hk hx
  exact unit (binaryMat hk hx.val) (binaryMat hk hx.unitInv.val)

lemma binaryGL {x : GL (Fin 2) R} (hk : WithinBound r k s) (hx : WithinBound r x t) :
    WithinBound r (gl k x) ((binaryGLBound (R := R) (s := s) (t := t)).bill) :=
  binaryGLBound.pay hk hx

variable [Algebra ℚ R] [BoundedScalars R]

lemma binaryFormBound :
    BoundExists fun q => ∀ {r} {k : ℕ} {x : GL (Fin 2) R},
      WithinBound r k s → WithinBound r x t → WithinBound r (form k x) q := by
  start_ticket
  intro r k x hk hx
  apply WithinBound.unit
  · rw [form_val]
    apply WithinBound.mat; intro i j
    rw [mass, diagonal_mul]
    exact (hk.fiberCard _).castNat.mul ((binaryMat hk hx.val).entry _ _)
  · change WithinBound _ ((form k x)⁻¹).val _
    rw [form_inv_val]
    apply WithinBound.mat; intro i j
    rw [mul_diagonal, massDen]
    exact ((binaryMat hk hx.unitInv.val).entry _ _).mul
      (BoundedScalars.rat.run (hk.fiberCard _).castNat.inv)

lemma binaryForm {x : GL (Fin 2) R} (hk : WithinBound r k s) (hx : WithinBound r x t) :
    WithinBound r (form k x) ((binaryFormBound (R := R) (s := s) (t := t)).bill) :=
  binaryFormBound.pay hk hx

end WithinBound

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds
