module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.ComplexY
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Omit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

section

variable {p : Spokes → Prop} {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    {X : Subtype p ⥤ A} {bw : ℝ → ℝ} {ℓ : ℝ}

lemma PlumpTest.post (h : PlumpTest X bw)
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    PlumpTest (X ⋙ F) bw := by
  intro J e he i hi
  refine HomologicalComplex.ExactAt.of_iso ?_ ((cubeFr J).cochainIso F (e.diagram X))
  rw [HomologicalComplex.exactAt_iff]
  exact ((HomologicalComplex.exactAt_iff ..).mp (h e he i hi)).map F

end

variable {n : Node} {C : P4.Context}

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} (s : Seat n ι)

def bw (D : Sheet C) (i : ℝ) : ℝ := D.width i * s.K.index

lemma bw_pos (D : Sheet C) (i) : 0 < s.bw D i :=
  mul_pos (D.width_pos _) s.tint_cost.1

lemma bw_full (D : Sheet C) (hs : s.full = true) : s.bw D = D.width :=
  funext fun _ => by simp [bw,s.full_top hs]

end Seat

namespace Station

section
variable (X : Station n) (D : Sheet C)

lemma tests (ℓ : ℝ) : Tests12 (X.system D) ℓ (X.seat.bw D) :=
  ⟨X.subdivision D, X.shrink D,
   X.insert_trim (D.venue n) (D.subdivisionV n X.A) ((Paths.node D n).plump _) ℓ⟩

lemma stable : Stable (X.system D) (n.base C.model.axes) (Real.log 2) (X.seat.bw D) :=
  ⟨n.stage _, X.regular D, (X.tests D _).insert⟩

lemma plump_of_top (hx : X.seat.K = ⊤) : PlumpTest (X.system D) D.width :=
  X.plump_trim (D.venue n) (D.subdivisionV n X.A) ((Paths.node D n).plump _) hx

lemma tests_full (hx : X.seat.full = true) (ℓ : ℝ) : Tests12 (X.system D) ℓ D.width := by
  rw [← X.seat.bw_full D hx]
  exact X.tests D ℓ

lemma stable_full (hx : X.seat.full = true) :
    Stable (X.system D) (n.base C.model.axes) (Real.log 2) D.width := by
  rw [← X.seat.bw_full D hx]
  exact X.stable D

lemma plump (hx : X.seat.full = true) : PlumpTest (X.system D) D.width :=
  X.plump_of_top D (X.seat.full_top hx)

lemma stablePro :
    Stable (X.system D ⋙ Pro.const) (n.base C.model.axes) (Real.log 2) (X.seat.bw D) :=
  (X.stable D).post _

lemma stablePro_full (hx : X.seat.full = true) :
    Stable (X.system D ⋙ Pro.const) (n.base C.model.axes) (Real.log 2) D.width :=
  (X.stable_full D hx).post _

lemma isIso_omit {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (i : ℤ) (hi : i+1 < I.card) :
    IsIso (HomologicalComplex.homologyMap (X.omit D h) i) :=
  (X.limit D).isIso_faceRes_H (X.stablePro D) (-1) h hJ i (by omega)

lemma mono_omit {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (i : ℤ) (hi : i+1 ≤ I.card) :
    Mono (HomologicalComplex.homologyMap (X.omit D h) i) :=
  (X.limit D).mono_faceRes_H (X.stablePro D) (-1) h hJ i (by omega)

end

variable {S : Finset Nat.Primes}

section
variable (X : Station (Node.glob S)) (D : Sheet C)

lemma testsY (ℓ : ℝ) : Tests12 (X.systemY D) ℓ (X.seat.bw D) :=
  ⟨X.subdivisionY D, X.shrinkY D,
   X.insert_trim (D.venueY S) (D.subdivisionY S X.A) ((Paths.principal D S).plump _) ℓ⟩

lemma stableY : Stable (X.systemY D) ((Node.glob S).base C.model.axes) (Real.log 2) (X.seat.bw D) :=
  ⟨(Node.glob S).stage _, X.regularY D, (X.testsY D _).insert⟩

lemma plumpY_of_top (hx : X.seat.K = ⊤) : PlumpTest (X.systemY D) D.width :=
  X.plump_trim (D.venueY S) (D.subdivisionY S X.A) ((Paths.principal D S).plump _) hx

lemma testsY_full (hx : X.seat.full = true) (ℓ : ℝ) : Tests12 (X.systemY D) ℓ D.width := by
  rw [← X.seat.bw_full D hx]
  exact X.testsY D ℓ

lemma stableY_full (hx : X.seat.full = true) :
    Stable (X.systemY D) ((Node.glob S).base C.model.axes) (Real.log 2) D.width := by
  rw [← X.seat.bw_full D hx]
  exact X.stableY D

lemma plumpY (hx : X.seat.full = true) : PlumpTest (X.systemY D) D.width :=
  X.plumpY_of_top D (X.seat.full_top hx)

lemma stableProY :
    Stable (X.systemY D ⋙ Pro.const) ((Node.glob S).base C.model.axes) (Real.log 2) (X.seat.bw D) :=
  (X.stableY D).post _

lemma stableProY_full (hx : X.seat.full = true) :
    Stable (X.systemY D ⋙ Pro.const) ((Node.glob S).base C.model.axes) (Real.log 2) D.width :=
  (X.stableY_full D hx).post _

lemma isIso_omitY {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (i : ℤ) (hi : i+1 < I.card) :
    IsIso (HomologicalComplex.homologyMap (X.omitY D h) i) :=
  (X.limitY D).isIso_faceRes_H (X.stableProY D) (-1) h hJ i (by omega)

lemma mono_omitY {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (i : ℤ) (hi : i+1 ≤ I.card) :
    Mono (HomologicalComplex.homologyMap (X.omitY D h) i) :=
  (X.limitY D).mono_faceRes_H (X.stableProY D) (-1) h hJ i (by omega)

end

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
