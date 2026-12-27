module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GPencilData.GeoBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FullSeries

/-!
# Divisibility in geometric pencils

Geometric pencils give full linear series.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Common Common.LineBundle
open scoped PowerSeries

namespace GPencilData

variable {X : Curve (AlgebraicClosure ℚ)} {L : LineBundle X.toSch}
  {x y : L.Section} (G : GPencilData X L x y)

local notation "𝕂" => AlgebraicClosure ℚ


/-- Write a section in the graded pencil. -/
def uSec (d : ℕ) : (L^d).Section →ₗ[𝕂] G.P.USec :=
  G.P.uEquiv.symm.toLinearMap ∘ₗ G.P.inflate d ∘ₗ (G.sections d).symm.toLinearMap

variable {d : ℕ}

theorem uni_uSec (s : (L^d).Section) :
    (G.uSec d s).uni = G.P.inflate d ((G.sections d).symm s) :=
  G.P.uEquiv.apply_symm_apply _

theorem uSec_injective (d : ℕ) : Function.Injective (G.uSec d) :=
  G.P.uEquiv.symm.injective.comp ((G.P.inflate_injective d).comp (G.sections d).symm.injective)

theorem pure_uSec (s : (L^d).Section) :
    (G.uSec d s).Pure (fun _ => d) := by
  rw [← Sec.pure_uni_iff, uni_uSec]
  exact G.P.pure_inflate _ _

theorem exists_uSec {s : G.P.USec} (hs : s.Pure (fun _ => d)) :
    ∃ t, G.uSec d t = s := by
  refine ⟨G.sections d (fun m => s.uni m.1), Sec.uni_injective _ ?_⟩
  rw [uni_uSec, LinearEquiv.symm_apply_apply]
  exact G.P.inflate_of_pure _ ((Sec.pure_uni_iff ..).mpr hs)

theorem uExpansion_uSec (p : X.pts 𝕂) (s : (L^d).Section) :
    G.P.uExpansion (G.points p) (G.uSec d s) = G.taylor p d s := by
  rw [Pencil.uExpansion_apply, uni_uSec, ← G.taylor_sections, LinearEquiv.apply_symm_apply]


theorem order_uSec (p : X.pts 𝕂) (s : (L^d).Section) :
    (G.P.uExpansion (G.points p) (G.uSec d s)).order = s.order p := by
  rw [uExpansion_uSec, G.order_eq]

theorem uSec_gmul {m n : ℕ} (s : (L^m).Section) (t : (L^n).Section) :
    G.uSec (m+n) (s.gmul t) = G.uSec m s * G.uSec n t := by
  obtain ⟨r,hr⟩ := G.exists_uSec (d := m+n) ((G.pure_uSec s).mul (G.pure_uSec t))
  rw [← hr]
  let p := G.points.symm Classical.ofNonempty
  apply congrArg
  apply G.taylor_injective p
  nth_rw 2 [← uExpansion_uSec]
  rw [hr, map_mul, uExpansion_uSec, uExpansion_uSec]
  exact Total.read_gmul ⟨(G.param p).arc,G.frame p⟩ s t

theorem isFull : G.P.IsFull := by
  intro n m s t hs ht _ h
  rw [add_comm] at ht
  obtain ⟨s,rfl⟩ := G.exists_uSec hs
  obtain ⟨t,rfl⟩ := G.exists_uSec ht
  let e := Iso.powAdd L m n
  obtain ⟨u,hu⟩ := Section.divides (s := s) (e.symm.sections t) fun p => by
    rw [Iso.order_sections, ← G.order_uSec, ← G.order_uSec]
    exact h _
  have ht : t = s.gmul u := by
    change t = e.sections _
    rw [← hu, Iso.symm_sections, LinearEquiv.apply_symm_apply]
  exact ⟨_, G.pure_uSec u, by rw [ht, uSec_gmul, mul_comm]⟩

end GPencilData

theorem Pencil.IsGeom.isFull {P : Pencil} (h : P.IsGeom) : P.IsFull := by
  obtain ⟨G,rfl⟩ := h
  exact G.isFull

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
