module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Linked
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.QPReader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair

/-!
# Building path cords
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath Mesh
open scoped Common.Analytic

variable {k V : Type} [Field k]


namespace Bar

variable {X : QP k} [X.Linked] (S : Reader (QP.trivial k) X)
    (b : V → k →+* Qbar) (d : ℕ)


lemma Reader.trace_inj (e : k →+* ℂ) (K : Type) [Field K] :
    Function.Injective (S.trace e d K).flip := by
  have := X.connected e
  intro x y he
  exact ((S.ends e).pZero_right (d := d) (K := K) (X.finiteType_pt e)).1
    (LinearMap.ext fun u => DFunLike.congr_fun he u.1)

theorem Reader.build :
    ∃ m : Cord.Kit (geo b) (fun v => X.tPath (arch (b v)) d S.a S.z),
      ((S.W d).cord b).Pair m.cord (Cord.unit _)
        (fun v => S.trace (arch (b v)) d ℚ) := by
  let A := (S.W d).cordN b 0
  let e (v : V) : X.tPath (arch (b v)) d S.a S.z ≃ₗ[ℚ] A.dual v :=
    have := X.connected (arch (b v))
    .ofBijective _ ((S.ends (arch (b v))).pZero_right (X.finiteType_pt _))
  refine ⟨(A.dual.map (fun v => (e v).symm)).kit, ?_⟩

  apply (((A.dual.over_map (fun v => (e v).symm)).symm.uncurry.flip).pre
    ((S.W d).cord_proj b 0)).congr_apply
  exact fun v u => DFunLike.congr_fun ((S.ends (arch (b v))).pair_part ℚ u)

end Bar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
