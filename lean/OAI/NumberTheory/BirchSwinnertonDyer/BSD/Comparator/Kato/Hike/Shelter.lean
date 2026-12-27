module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Moor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GroupModel.Model

/-!
# Points of the model and their Tate coordinates

We work over a finite extension K where we have a suitable group model of E.
A point of the model over the integers of H/K gives a point of E. In
particular the p-adic Tate module of model points over Cp maps to the Tate
module of E, giving coordinates for model torsion towers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike
open Common Hodge _root_.CategoryTheory CategoryTheory
open scoped LocalIntAlgebra

variable {p : Nat.Primes} (E : EC ℚ) (K : Base p)

abbrev Stratum := E.toGS.bc (algebraMap ℚ K)
abbrev Post := GroupModel (LocalInt K) (Stratum E K)

section
variable {H J : Type} [NontriviallyNormedField H] [IsUltrametricDist H] [NormedAlgebra K H]
    [NontriviallyNormedField J] [IsUltrametricDist J] [NormedAlgebra K J]

variable {E K}

variable (H) in
/-- Model points give points on the generic fiber. -/
def pass (M : Post E K) : M.scheme.pts (LocalInt H) →+ (Stratum E K).pts H :=
  M.through (algebraMap _ _) rfl

lemma pass_move (M : Post E K)
    (a : LocalInt H →ₐ[LocalInt K] LocalInt J)
    (b : H →ₐ[K] J)
    (hb : b.toRingHom.comp (algebraMap _ _) =
      (algebraMap (LocalInt J) J).comp a.toRingHom) (x) :
    (Stratum E K).mapPts b (pass H M x) = pass J M (M.scheme.mapPts a x) := by
  exact M.through_map (algebraMap (LocalInt H) H) rfl (algebraMap (LocalInt J) J) rfl a b hb x

end

section
variable {H J : Type} [Field H] [Algebra K H] [CharZero H]
    [Field J] [Algebra K J] [CharZero J]

variable (H) in
/-- Rebase to the original rational curve's points. -/
def peak : (Stratum E K).pts H →+ E.pts H :=
  E.map (.id H) (f := (algebraMap K H).comp (algebraMap ℚ K)) (Subsingleton.elim ..)

lemma peak_map (b : H →ₐ[K] J) (x) :
    E.mapPts b.toRingHom.toRatAlgHom (peak E K H x) =
      peak E K J ((Stratum E K).mapPts b x) :=
  (E.map_map (.id H) (Subsingleton.elim ..) _ (Subsingleton.elim ..) x).trans
    (E.map_map _ (Subsingleton.elim ..) (.id J) (Subsingleton.elim ..) x).symm
end

abbrev tunnel := E.tpCofIsoOver p K.orientation.toRatAlgHom

variable {E K} (M : Post E K)

lemma tpCp_coords (t n) :
    (Stratum E K).tpCp K (M.onTp t) n = pass (Cp p) M (t n) :=
  congrArg (fun x : Tate p _ => x n) (M.tpCp_onTp t)

/-- Tate coordinates of an integral tower over Cp. -/
def code : M.scheme.intTate K →ₗ[ℤ_[p]] E.cofShape → ℤ_[p] :=
  (tunnel E K).inv.hom.comp M.onTp

def digit (i : E.cofShape) : Module.Dual ℤ_[p] (M.scheme.intTate K) :=
  LinearMap.proj i ∘ₗ code M

lemma decode (t) : (tunnel E K).hom (code M t) = M.onTp t :=
  congrArg (fun f => f (M.onTp t)) (tunnel E K).inv_hom_id

abbrev beam (p : Nat.Primes) :=
  ((algebraMap (PadicAlgCl p) (Cp p)).comp
    (ratPlace p).prolong.toRingHom).toRatAlgHom

lemma peak_pass (t : M.scheme.intTate K) (n) :
    peak E K _ (pass (Cp p) M (t n)) =
      E.mapPts (beam p) (E.tateCofEquiv p (code M t) n) := by
  rw [← tpCp_coords M t, ← decode, tunnel, GS.tpCofIsoOver_apply, GS.tpCp_apply,
    GS.resTp_apply]
  have h : K.closCp.toRingHom.comp K.orientation = (beam p).toRingHom := by
    ext x
    change algebraMap _ (Cp p) (K.clos (K.clos.symm _)) = _
    rw [K.clos.apply_symm_apply]
    rfl
  refine (E.map_map (f := (algebraMap K (AlgebraicClosure K)).comp (algebraMap ℚ K))
    K.closCp.toRingHom (Subsingleton.elim ..) (.id _) (Subsingleton.elim ..) _).trans
      (E.map_map_eq (hi := Subsingleton.elim ..) (hj := Subsingleton.elim ..) h _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike
