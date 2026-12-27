module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DivisionReading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GroupModel.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddLift

/-!
# Points through a model

Boundedness and compatibility with square-zero tangents.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory
open scoped TensorProduct

variable {R K A B A' B' : Type}
  [CommRing R] [Field K] [CommRing A] [CommRing A']

namespace GS

variable (G : GS R) [G.IsSmooth]
  {I : Ideal A} [Algebra R A]

/-- Flow along an infinitesimal step. -/
def infinitesimal (hI : I^2 = ⊥) (m : I) (x : G.Lie) : G.pts A :=
  ((G.sqLog I hI).symm (m ⊗ₜ x)).val

lemma infinitesimal_nsmul (hI : I^2 = ⊥) (m : I) (n : ℕ) (x : G.Lie) :
    G.infinitesimal hI m (n • x) = n • G.infinitesimal hI m x := by
  simp [infinitesimal,TensorProduct.tmul_smul]

lemma infinitesimal_app {H : GS R} [H.IsSmooth] (u : G ⟶ H)
    (hI : I^2 = ⊥) (m : I) (x : G.Lie) :
    u.onPts A (G.infinitesimal hI m x) = H.infinitesimal hI m (u.lie x) := by
  simp only [infinitesimal, sqLog_symm_tmul]
  exact u.naturality _ _ x.val

section Path
variable (p : Nat.Primes) [FormalBase p A]

/-- Level-2 exponential in direction x. -/
@[expose] def expPath (x : G.Lie) (a : A) : G.pts A :=
  (G.bc (algebraMap _ A)).formalExp p le_rfl (a • G.lieExtend A x)

lemma expPath_sub (x : G.Lie) (a a' : A) :
    G.expPath p x (a-a') = G.expPath p x a - G.expPath p x a' := by
  rw [expPath, sub_smul,map_sub]
  rfl

lemma exp_many (x : G.Lie) (a : A) (n : ℕ) :
    G.expPath p x (n • a) = n • G.expPath p x a := by
  rw [expPath,smul_assoc,map_nsmul]
  rfl

lemma expPath_infinitesimal (x : G.Lie) (hI : I^2 = ⊥) (m : I) :
    G.expPath p x m.val = G.infinitesimal hI m (p.val ^ 2 • x) := by
  rw [infinitesimal_nsmul,expPath]
  let X := G.bc (algebraMap _ A)
  let i : DualNumber A →ₐ[A] A := {
    DualNum.evalSq A hI m with
      commutes' := RingHom.congr_fun (DualNum.evalSq_comp A hI m) }
  have e : i DualNumber.eps = m.val := by simp [i,DualNum.evalSq_apply]
  rw [← e, formalExp_tangent]
  have h : G.infinitesimal hI m x = X.infinitesimal hI m (G.lieExtend A x) :=
    (G.map_id _).symm.trans
      (G.sqExp_bc (algebraMap _ A) (.id A) rfl hI hI m m.prop x)
  rw [h,infinitesimal,sqLog_symm_tmul]

omit [Algebra R A] in
lemma map_formalExp_triangle [FormalBase p A']
    {f : R →+* A} {g : R →+* A'} (i : A →+* A') (hi : i.comp f = g)
    (z : (G.bc f).Lie) :
    G.map i hi ((G.bc f).formalExp p le_rfl z) =
      (G.bc g).formalExp p le_rfl (G.lieMap i hi z) := by
  subst g
  exact (G.bc f).map_formalExp p le_rfl i z

lemma map_expPath [Algebra R A'] [FormalBase p A']
    (i : A →ₐ[R] A') (x : G.Lie) (a : A) :
    G.mapPts i (G.expPath p x a) = G.expPath p x (i a) := by
  rw [expPath,mapPts,map_formalExp_triangle, LinearMap.map_smulₛₗ,
    show G.lieExtend A x = G.lieBaseChange (algebraMap _ _) x from rfl,
    lieMap_lieBaseChange]
  rfl
end Path

end GS

namespace GroupModel

variable [Algebra R K] {Y : GS K}
  (M : GroupModel R Y)
  [Algebra R A]

section
variable [CommRing B] [Algebra K B]
  (i : A →+* B)
  (hi : i.comp (algebraMap R _) = (algebraMap K B).comp (algebraMap R K))

lemma through_infinitesimal [Y.IsSmooth] [M.scheme.IsSmooth]
    {I : Ideal A} {J : Ideal B} (hI : I^2 = ⊥) (hJ : J^2 = ⊥)
    (m : I) (hm : i m.val ∈ J)
    (x : M.scheme.Lie) :
    M.through i hi (M.scheme.infinitesimal hI m x) =
      Y.infinitesimal hJ ⟨_,hm⟩ (M.lie x) := by
  refine (congrArg (M.generic.onPts B)
    (M.scheme.sqExp_bc (algebraMap R K) i hi hI hJ m hm x)).trans ?_
  exact (M.scheme.bc (algebraMap R K)).infinitesimal_app M.generic _ _ _

end

lemma through_bdd [M.scheme.FiniteType] [IsLocalRing A]
    [SeminormedCommRing B] [Algebra K B]
    (i : A →+* B)
    (hi : i.comp (algebraMap R _) = (algebraMap K B).comp (algebraMap R K))
    (hb : ∃ C, ∀ a, ‖i a‖ ≤ C) {ι : Type}
    (x : ι → M.scheme.pts A) :
    (fun j => M.through i hi (x j)) ∈ Y.bddFamiliesOver _ _ :=
  M.generic.app_mem_bddFamilies (f := algebraMap K B)
    (M.scheme.map_local_bddFamilies i hi hb x)

end GroupModel

namespace GS
open Hodge

lemma jetDelta_infinitesimal {p : Nat.Primes} (F : Base p) (Y : GS F) [Y.IsSmooth]
    (l : Module.Dual F Y.Lie) (m : Jet.tangentIdeal p) (x : Y.Lie)
    (hz : Y.thetaPt F (Y.infinitesimal (Jet.tangentIdeal_sq p) m x) = 0) :
    Y.jetDelta F l (Y.infinitesimal (Jet.tangentIdeal_sq p) m x)
      = algebraMap _ _ (l x) * m.val := by
  rw [jetDelta_eq F Y l hz]
  exact (congrArg Subtype.val (Y.sqCoord_exp (Jet.tangentIdeal_sq p) l m x)).trans
    (Algebra.smul_def (l x) m.val)

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
