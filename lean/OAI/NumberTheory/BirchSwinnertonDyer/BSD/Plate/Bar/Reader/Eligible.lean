module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Bar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geometric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Iteration

/-!
Suspension and eligibility of paths.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader

variable {k : Type} [Field k] {X : QP k}
    (S : Reader (QP.trivial k) X)

/-- Suspending the face cube. -/
public theorem suspension (h : S.a ≠ S.z) (d : ℕ) :
    ∃ Z : QP k, ∀ (b : k →+* Qbar) (n : ℤ), ∃ f,
      ((S.W d).realizeN b n).Hom ((Z.realizeN b (n + 2*d + 1)).twist (d+1)) f (seat b) ∧
      Function.Injective f := by
  exact RaiseCell.finish S h d

/-- Degreewise eligibility of paths. -/
public theorem eligible (h : S.a ≠ S.z) (d : ℕ) (b : k →+* Qbar) (n : ℤ) :
    ((S.W d).realizeN b n).Eligible := by
  obtain ⟨Z, hz⟩ := S.suspension h d
  obtain ⟨f, hom, inj⟩ := hz b n
  exact ((Z.realizeN_eligible b _).twist _).of_inj hom.of_seat inj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader
