module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelJoin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.ModelExtendImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace ModelExtension

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

lemma rigidity :
    ∃ d : RigidDomain R, ∀ (G : GS R) [G.IsSmooth]
      [(G.bc (algebraMap R K)).IsAV], d.good G := by
  exact rigid_domain K

variable (G : GS R) [G.IsSmooth] [G.FiniteType]
variable [(G.bc (algebraMap R K)).IsAV]

/-- Clearing denominators in a section on the generic fiber. -/
lemma section_model (L : LineBundle G.space) (s : (L.bc (algebraMap R K)).Section) :
    ∃ r : R, r ≠ 0 ∧ ∃ t : L.Section, t.bc (algebraMap R K) = (algebraMap R K r) • s := by
  exact section_clear K G L s

lemma injective [G.GeomConnected] : Function.Injective (G.space.bcCls (algebraMap R K)) := by
  exact connected_injective K G

variable (H : GS R) [H.IsSmooth] [H.FiniteType]
variable [(H.bc (algebraMap R K)).IsAV]

/-- The generic fiber determines a bi-primitive class uniquely. -/
lemma unique (P Q : Biext G H)
    (h : (P.bc (algebraMap R K)).line.cl = (Q.bc (algebraMap R K)).line.cl) :
    P.line.cl = Q.line.cl := by
  exact unique_impl K G H P Q h

/-- Extension of biextensions if one factor has geometrically connected fibers. -/
lemma extend [H.GeomConnected]
    (P : Biext (G.bc (algebraMap R K)) (H.bc (algebraMap R K))) :
    ∃ Q : Biext G H, (Q.bc (algebraMap R K)).line.cl = P.line.cl := by
  exact extend_impl K G H P

variable [G.GeomConnected] [H.GeomConnected]

lemma biPrimitive (p)
    (hp : (G.bc (algebraMap R K)).BiPrimitive (H.bc (algebraMap R K))
      ((G.space.prod H.space).bcCls (algebraMap R K) p)) :
    G.BiPrimitive H p := by
  obtain ⟨P,h⟩ := (Biext.exists_iff _).mpr hp
  obtain ⟨Q,k⟩ := extend K G H P
  have : ((G.prod H).bc (algebraMap R K)).IsAV :=
    inferInstanceAs (((G.bc (algebraMap R K)).prod (H.bc (algebraMap R K))).IsAV)
  have e : Q.line.cl = p := injective K (G.prod H) (k.trans h)
  exact e ▸ Q.biPrimitive

lemma exists_of_line (L : LineBundle (G.space.prod H.space))
    (h : (G.bc (algebraMap R K)).BiPrimitive (H.bc (algebraMap R K)) (L.bc (algebraMap R K)).cl) :
    ∃ P : Biext G H, P.line = L := by
  obtain ⟨d,g⟩ := rigidity (R := R) K
  exact d.exists_of_line (g G) (g H) L (biPrimitive K G H L.cl h)

end ModelExtension
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
