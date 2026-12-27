module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GaloisDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch

/-!
# Paths over ℚ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace TruncPath

open scoped Analytic

abbrev Ω := AlgebraicClosure ℚ

variable (X : Sch ℚ) (R : Type*) [CommRing R] (d : ℕ) (a b : X.pts ℚ) (e : Ω →+* ℂ)

abbrev baseEmb : Ω →+* ℂ := qbarComplex.toRingHom
abbrev incQ : ℚ →+* ℂ := baseEmb.comp (algebraMap _ _)

abbrev cx := X.geometric incQ a

abbrev RatArc := SectArc X a b incQ

abbrev RatP := SectP X R d a b incQ

abbrev base := X.bc (algebraMap ℚ Ω)

abbrev basept : (base X).pts Ω := X.extend ℚ Ω a

def sect (X : Sch ℚ) (e : Ω →+* ℂ) : X.pt incQ ≃ₜ (base X).pt e where
  toEquiv := X.transport (Subsingleton.elim incQ (e.comp (algebraMap ℚ Ω)))
  continuous_toFun := X.continuous_map (.id ℂ) _ continuous_id
  continuous_invFun := X.continuous_map (.id ℂ) _ continuous_id

theorem sect_basept :
    sect X e (cx X a) = (base X).geometric e (basept X a) := by
  change X.map _ _ (X.map _ _ _) = X.map e _ (X.map _ _ _)
  rw [X.map_map,X.map_map]; exact X.map_congr (Subsingleton.elim _ _) _

def ratSect : RatP X R d a b ≃ₗ[R] SectP (base X) R d (basept X a) (basept X b) e :=
  mapEquiv (sect X e) (sect_basept X a e) (sect_basept X b e)



def emb (g : GalAbs ℚ) : Ω →+* ℂ := (qbarComplex.comp g.toAlgHom).toRingHom

/-- Action on the ℚ-scheme path module. Uses the fixed embedding `qbarComplex`. -/
def galQ (ℓ : ℕ) [Fact ℓ.Prime] (g : GalAbs ℚ) : Module.End ℚ_[ℓ] (RatP X ℚ_[ℓ] d a b) :=
  (ratSect X _ d a b (emb g)).symm.toLinearMap.comp
    ((gal (base X) d _ _ ℓ _ _).comp (ratSect X _ d a b baseEmb).toLinearMap)

section
variable {R d} (S : Type*) [CommRing S] [Algebra R S]

theorem extend_ratSect (v : RatP X R d a b) :
    extend S (ratSect X R d a b e v) = ratSect X S d a b e (extend S v) :=
  extend_mapTo ..

theorem extend_ratSect_symm (v : SectP (base X) R d (basept X a) (basept X b) e) :
    extend S ((ratSect X R d a b e).symm v) = (ratSect X S d a b e).symm (extend S v) :=
  extend_mapTo ..

end

end TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
