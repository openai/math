module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cadence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Wire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvSub

/-!
# Comparison for smooth-logarithmic theory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf.Sub

variable {X : Type} [TopologicalSpace X] {A : Sheaf X} (s : A.Sub)

theorem memη {x} : A.η.Γ x ∈ s.RΓ ↔ x ∈ s.Γ := by
  rw [← comap_η_Γ (s := s)]
  rfl

theorem qi_η_restrict (h : s.sheaf.η.Γ.QI) :
    (A.η.Γ.restrict s.Γ s.RΓ (fun _ => s.memη.mpr)).QI := by
  have q := s.ΓComparison.qi_of_bijective s.ΓComparison_bijective
  apply q.comp_right_iff.mp
  rw [show (A.η.Γ.restrict s.Γ s.RΓ (fun _ => s.memη.mpr)).comp s.ΓComparison = s.RΓComparison.comp s.sheaf.η.Γ
    from DG.Hom.ext fun x => Subtype.ext (s.ι.RΓ_η x).symm]
  exact (s.RΓComparison.qi_of_bijective s.RΓComparison_bijective).comp h

theorem qi_η_via (h : s.sheaf.η.Γ.QI)
    {C : DG} (f : C.Hom A.Γ) (b : Function.Bijective f)
    {t : C.Sub} (e : ∀ x, f x ∈ s.Γ ↔ x ∈ t) (m) :
    ((A.η.Γ.comp f).restrict t s.RΓ m).QI := by
  have b' : Function.Bijective (f.restrict t s.Γ (fun x => (e x).mpr)) := by
    constructor
    · exact fun _ _ p => Subtype.ext (b.1 (congrArg Subtype.val p))
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := b.2 y
      exact ⟨⟨x,(e x).mp hy⟩,rfl⟩
  rw [show ((A.η.Γ.comp f).restrict t s.RΓ m) =
    (A.η.Γ.restrict s.Γ s.RΓ (fun _ => s.memη.mpr)).comp (f.restrict _ _ (fun x => (e x).mpr))
    from DG.Hom.ext fun _ => Subtype.ext rfl]
  exact (s.qi_η_restrict h).comp (DG.Hom.qi_of_bijective _ b')

end Sheaf.Sub

namespace SNC

open BSD.Common CategoryTheory Filter Set _root_.Topology Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

namespace Cadence

@[instance_reducible] def leads (p : ℤ) : (Cadence r).Sub where
  obj K := (K.wire r p).RΓ
  pull_mem {_ _} u {_} := (wire_pull r u p).RΓ _

theorem cast_leads (p) : (cast r).Respects (LogF r p) (leads r p) :=
  fun K a ha => (K.wire r p).memη.mpr ((K.castAir_mem r a).mpr ha)

theorem cast_along (D : Dia (SNC R)) (p) :
    ((LogF r p).eval D).Along ((leads r p).eval D) ((cast r).ev D) := by
  apply (cast_leads r p).ev_along D (fun _ => cast_qi _ _)
  intro i
  let K := D.X i
  exact (K.wire r p).qi_η_via
    ((K.dome r).qi_η_of_pair _ (K.wireAction_one r p))
    (K.castAir r) (Breeze.cast_bijective K r) (K.castAir_mem r) (cast_leads r p K)

end Cadence

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
