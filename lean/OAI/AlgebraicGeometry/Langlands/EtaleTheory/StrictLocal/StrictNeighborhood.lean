module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictPoint
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Localize.Localization
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # A strict stalk gives Zariski-local sections of étale charts -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open CategoryTheory NumberTheory.Langlands.AG Space Localize

variable {R K : Type} [CommRing R] [Field K]

public lemma through_open [AffineLimitLaw]
    (z : R →+* K) [(RingHom.ker z).IsPrime]
    [StrictLocal (Localization.AtPrime (RingHom.ker z))]
    {U : Spc} {u : U ⟶ spec R} (hu : Etale u)
    (t : spec K ⟶ U) (ht : t ≫ u = sp z) :
    ∃ (i : Idx (RingHom.ker z).primeCompl)
      (g : _ ⟶ U) (x : spec K ⟶ _),
      g ≫ u = b i ∧ x ≫ g = t := by
  let P := RingHom.ker z
  let T := Localization.AtPrime P
  have hz (s : P.primeCompl) : IsUnit (z s) := isUnit_iff_ne_zero.mpr s.2
  let q : T →+* K := IsLocalization.lift hz
  have ez (a) : q (algebraMap R T a) = z a := IsLocalization.lift_eq hz a
  have : IsLocalHom q := by
    constructor
    intro a ha
    obtain ⟨⟨r,s⟩,hs⟩ := IsLocalization.surj P.primeCompl a
    have mem : r ∉ P := by
      have : IsUnit (z r) := by
        rw [← ez, ← hs, map_mul]
        exact ha.mul ((ez s).symm ▸ hz s)
      exact this.ne_zero
    exact isUnit_of_dvd_unit ⟨_,hs.symm⟩
      (IsLocalization.map_units T (⟨r,mem⟩ : P.primeCompl))
  obtain ⟨i⟩ := (inferInstance : Nonempty (Idx P.primeCompl))
  obtain ⟨w,h,h'⟩ := lift q hu t (proj T i ≫ b i)
    (by rw [ht, cone, ← sp_comp]; exact congrArg sp (RingHom.ext ez).symm)
  obtain ⟨j,a,g,rfl,hg⟩ := ((lim _ T).law.approx_lfp
    hu.smooth.locallyFinitePresentation).lift w (b i) h'
  exact ⟨j,g,sp q ≫ proj T j,hg.trans (comm a),h⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal
