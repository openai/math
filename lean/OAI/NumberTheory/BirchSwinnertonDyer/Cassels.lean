module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.PlaceIndex
public import OAI.NumberTheory.BirchSwinnertonDyer.CasselsGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Cassels
public import OAI.NumberTheory.BirchSwinnertonDyer.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.Sel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.CasselsPairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Bridge.Charge

/-!
# Comparing Cassels–Tate pairing
-/

set_option autoImplicit false
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSDSpec.Abelian

namespace BSD.Common.Biext
variable {K : Type} [Field K] [NumberField K]
variable [Places K] {A B : AV K} (P : Biext A.toGS B.toGS) (C : Completions K)

theorem spec_isPairing (c : Sel A.spec C ⊤ →+ Sel B.spec C ⊤ →+ QModZ) :
    P.spec.IsPairing C c ↔
      ∀ x y, c x y = P.ct (Sel.toSha _ C x) (Sel.toSha _ C y) := by
  exact Bridge.pairing_iff P C c

@[expose]
def specPairing : Sel A.spec C ⊤ →+ Sel B.spec C ⊤ →+ QModZ :=
  (QModZ.dual (Sel.toSha _ C).toAddMonoidHom).comp (P.ct.comp (Sel.toSha _ C).toAddMonoidHom)

lemma specPairing_ok : P.spec.IsPairing C (P.specPairing C) :=
  (P.spec_isPairing ..).mpr (fun _ _ => rfl)

end BSD.Common.Biext

namespace BSDSpec.Abelian
open BSD.Common

theorem casselsOk : CasselsOk := by
  intro K _ _ X Y hX hY P C
  let := Places.canonical K
  let A := hX.av
  let B := hY.av
  obtain ⟨P,rfl⟩ := Biext.spec_surjective (G := A.toGS) (H := B.toGS) P
  constructor
  · refine ⟨P.specPairing C,P.specPairing_ok C,fun c hc => ?_⟩
    exact AddMonoidHom.ext fun x => AddMonoidHom.ext fun y =>
      (P.spec_isPairing C c).mp hc x y
  · intro h c hc y hy n hn
    have : NeZero n := ⟨hn.ne'⟩
    have hz := (P.spec_isPairing C c).mp hc
    obtain ⟨z,e⟩ := (P.spec_isDuality.mp h).divisible (Sel.toSha B.toGS C y) (
      (Sel.toSha A.toGS C).surjective.forall.mpr (fun w =>
        (hz w y).symm.trans (hy w))) n
    obtain ⟨z,rfl⟩ := (Sel.toSha B.toGS C).surjective z
    exact ⟨z,(Sel.toSha B.toGS C).injective ((map_nsmul ..).trans e)⟩

end BSDSpec.Abelian

namespace BSD.Common.Biext.Bridge

open GS
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {G H : GS K} [G.LocallyFiniteType] [H.LocallyFiniteType] {P : Biext G H}
  {x : G.galPts.Z1} {y : H.galPts.Z1} (F : P.Bridge x y)

lemma spec_closed : P.spec.IsClosed (atZ x) (atZ y) F.app :=
  ⟨F.lc,fun σ τ => Prod.ext (F.fst σ τ) (F.snd σ τ), F.closed⟩

lemma spec_gauge_iff (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (t : G.pts (AlgebraicClosure L)) (w : GalAbs L → QModZ) (a : Lˣ) :
    P.spec.Gauge (atZ x) (atZ y) F.app (algebraMap K L)
        j.toRingHom j.comp_algebraMap (GalAbs.restrict j) t a
        (fun σ τ => Br.carry (w σ) (w τ)) ↔
    F.Gauge j t w a := by
  exact F.gauge_spec j t w a

variable [NumberField K] [Places K]

lemma spec_charge (C : Completions K)
    (hx : CRep.H1.mk x ∈ G.sha) (hy : CRep.H1.mk y ∈ H.sha) (v : Place K) :
    P.spec.Charge (atZ x) (atZ y) F.app C (placeEquivIndex v) (F.cost v) := by
  exact (F.charge_iff C hx hy v _).mpr rfl

end BSD.Common.Biext.Bridge

end OAI.NumberTheory.BirchSwinnertonDyer
