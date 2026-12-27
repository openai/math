module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Omit

/-!
# Stability and omission for child systems

Parallel Station.Stable; the low scalar tests of the child systems
are the input to the same trimming argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat

open Stars
variable {n : Node} {C : P4.Context}

namespace Station

section
variable (X : Station n) (c : Child) (D : Sheet C)

lemma testsC (ℓ : ℝ) : Tests12 (X.systemC c D) ℓ (X.seat.bw D) :=
  ⟨X.subdivisionC c D, X.shrinkC c D,
   X.insert_trim (D.venueC c n) (D.testsVC n X.A c).1 (D.testsVC n X.A c).2.2 ℓ⟩

lemma stableC : Stable (X.systemC c D) (n.base C.model.axes) (Real.log 2) (X.seat.bw D) :=
  ⟨n.stage _, X.regularC c D, (X.testsC c D _).insert⟩

lemma plump_of_topC (hx : X.seat.K = ⊤) : PlumpTest (X.systemC c D) D.width :=
  X.plump_trim (D.venueC c n) (D.testsVC n X.A c).1 (D.testsVC n X.A c).2.2 hx

lemma tests_fullC (hx : X.seat.full = true) (ℓ : ℝ) : Tests12 (X.systemC c D) ℓ D.width := by
  rw [← X.seat.bw_full D hx]
  exact X.testsC c D ℓ

lemma stable_fullC (hx : X.seat.full = true) :
    Stable (X.systemC c D) (n.base C.model.axes) (Real.log 2) D.width := by
  rw [← X.seat.bw_full D hx]
  exact X.stableC c D

lemma plumpC (hx : X.seat.full = true) : PlumpTest (X.systemC c D) D.width :=
  X.plump_of_topC c D (X.seat.full_top hx)

lemma stableProC :
    Stable (X.systemC c D ⋙ Pro.const) (n.base C.model.axes) (Real.log 2) (X.seat.bw D) :=
  (X.stableC c D).post _

lemma stablePro_fullC (hx : X.seat.full = true) :
    Stable (X.systemC c D ⋙ Pro.const) (n.base C.model.axes) (Real.log 2) D.width :=
  (X.stable_fullC c D hx).post _

lemma isIso_omitC {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (i : ℤ) (hi : i+1 < I.card) :
    IsIso (HomologicalComplex.homologyMap (X.omitC c D h) i) :=
  (X.limitC c D).isIso_faceRes_H (X.stableProC c D) (-1) h hJ i (by omega)

lemma mono_omitC {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (i : ℤ) (hi : i+1 ≤ I.card) :
    Mono (HomologicalComplex.homologyMap (X.omitC c D h) i) :=
  (X.limitC c D).mono_faceRes_H (X.stableProC c D) (-1) h hJ i (by omega)

end

variable {S : Finset Nat.Primes}

section
variable (X : Station (Node.glob S)) (c : Child) (D : Sheet C)

lemma testsYC (ℓ : ℝ) : Tests12 (X.systemYC c D) ℓ (X.seat.bw D) :=
  ⟨X.subdivisionYC c D, X.shrinkYC c D,
   X.insert_trim (D.venueYC c S) (D.testsYC S X.A c).1 (D.testsYC S X.A c).2.2 ℓ⟩

lemma stableYC : Stable (X.systemYC c D) ((Node.glob S).base C.model.axes) (Real.log 2) (X.seat.bw D) :=
  ⟨(Node.glob S).stage _, X.regularYC c D, (X.testsYC c D _).insert⟩

lemma plumpY_of_topC (hx : X.seat.K = ⊤) : PlumpTest (X.systemYC c D) D.width :=
  X.plump_trim (D.venueYC c S) (D.testsYC S X.A c).1 (D.testsYC S X.A c).2.2 hx

lemma testsY_fullC (hx : X.seat.full = true) (ℓ : ℝ) : Tests12 (X.systemYC c D) ℓ D.width := by
  rw [← X.seat.bw_full D hx]
  exact X.testsYC c D ℓ

lemma stableY_fullC (hx : X.seat.full = true) :
    Stable (X.systemYC c D) ((Node.glob S).base C.model.axes) (Real.log 2) D.width := by
  rw [← X.seat.bw_full D hx]
  exact X.stableYC c D

lemma plumpYC (hx : X.seat.full = true) : PlumpTest (X.systemYC c D) D.width :=
  X.plumpY_of_topC c D (X.seat.full_top hx)

lemma stableProYC :
    Stable (X.systemYC c D ⋙ Pro.const) ((Node.glob S).base C.model.axes) (Real.log 2) (X.seat.bw D) :=
  (X.stableYC c D).post _

lemma stableProY_fullC (hx : X.seat.full = true) :
    Stable (X.systemYC c D ⋙ Pro.const) ((Node.glob S).base C.model.axes) (Real.log 2) D.width :=
  (X.stableY_fullC c D hx).post _

lemma isIso_omitYC {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (i : ℤ) (hi : i+1 < I.card) :
    IsIso (HomologicalComplex.homologyMap (X.omitYC c D h) i) :=
  (X.limitYC c D).isIso_faceRes_H (X.stableProYC c D) (-1) h hJ i (by omega)

lemma mono_omitYC {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (i : ℤ) (hi : i+1 ≤ I.card) :
    Mono (HomologicalComplex.homologyMap (X.omitYC c D h) i) :=
  (X.limitYC c D).mono_faceRes_H (X.stableProYC c D) (-1) h hJ i (by omega)

end

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
