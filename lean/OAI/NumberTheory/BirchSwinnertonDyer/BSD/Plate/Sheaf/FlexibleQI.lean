module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.FlexibleEdge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.Fiber

/-!
# QI on flexible sections

Flexibility under change of differential, products, shifts, fiber.
Sections over a set in a cohort preserve quasi-isomorphisms of flexible objects.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B C : Sheaf X} {P : Set X → Prop} {U V : Set X}

theorem flexibleAt_asGraded : FlexibleAt P A.asGraded i ↔ FlexibleAt P A i := by
  constructor
  · intro h
    apply flexibleAt_of_lift
    intro U p t dt
    obtain ⟨s,_,e⟩ := h p _ ((A.ΓOnGraded U).deg₀ dt)
    obtain ⟨w,rfl⟩ := A.ΓGraded_bijective.2 s
    exact ⟨w, (A.restrict U).ΓGraded_bijective.1 e⟩
  · intro h
    apply flexibleAt_of_lift
    intro U p t dt
    obtain ⟨w,dw,rfl⟩ := (A.ΓOnGraded U).lift_deg dt ((A.restrict U).ΓGraded_bijective.2 t)
    obtain ⟨s,_,e⟩ := h p w (dw.cast (sub_zero _))
    exact ⟨A.ΓGraded s,congrArg (A.ΓOnGraded U) e⟩

theorem flexible_asGraded : Flexible P A.asGraded ↔ Flexible P A := by
  simp only [flexible_iff, flexibleAt_asGraded]

theorem Flexible.asGraded (ha : Flexible P A) : Flexible P A.asGraded :=
  flexible_asGraded.mpr ha

theorem FlexibleAt.prod (ha : FlexibleAt P A i) (hb : FlexibleAt P B i) :
    FlexibleAt P (A.prod B) i := by
  apply flexibleAt_of_lift
  intro U p t dt
  obtain ⟨a,_,ea⟩ := ha p _ (((A.fst B).on U).deg₀ dt)
  obtain ⟨b,_,eb⟩ := hb p _ (((A.snd B).on U).deg₀ dt)
  refine ⟨A.prodΓ B (a,b),Γ.ext fun z => ?_⟩
  have ea' := DFunLike.congr_fun ea z
  have eb' := DFunLike.congr_fun eb z
  rw [res_apply,prodΓ_apply]
  exact Prod.ext ea' eb'

theorem Flexible.prod (ha : Flexible P A) (hb : Flexible P B) :
    Flexible P (A.prod B) :=
  flexible_iff.mpr fun i => (ha.deg i).prod (hb.deg i)

theorem FlexibleAt.raise {k} (ha : FlexibleAt P A i) (e : i + j = k) :
    FlexibleAt P (A.raise j) k :=
  ha.retract (A.lower j) (A.raiser j) (A.raiser_lower j) (by omega)

theorem Flexible.raise (ha : Flexible P A) (i) :
    Flexible P (A.raise i) :=
  ha.of_bijective _ (A.bijective_raiser i)

theorem FlexibleAt.twist (ha : FlexibleAt P A i) (δ h) :
    FlexibleAt P (A.twist δ h) i := by
  rwa [← flexibleAt_asGraded, twist_asGraded, flexibleAt_asGraded]

theorem Flexible.twist (ha : Flexible P A) (δ h) :
    Flexible P (A.twist δ h) := by
  rwa [← flexible_asGraded, twist_asGraded, flexible_asGraded]

theorem Map.fiber_asGraded (u : A.Hom B) :
    u.Fiber.asGraded = (A.prod (B.raise 1)).asGraded := rfl

theorem FlexibleAt.fiber (ha : FlexibleAt P A i) (hb : FlexibleAt P B (i-1))
    (u : A.Hom B) : FlexibleAt P u.Fiber i := by
  rw [← flexibleAt_asGraded, u.fiber_asGraded, flexibleAt_asGraded]
  exact ha.prod (hb.raise (by omega))

theorem Flexible.fiber (ha : Flexible P A) (hb : Flexible P B)
    (u : A.Hom B) : Flexible P u.Fiber :=
  flexible_iff.mpr fun i => (ha.deg i).fiber (hb.deg _) u

namespace Map

theorem qi_fromRaise {f : CMap Y X} {D : Sheaf Y} (u : A.Map f D i) :
    u.fromRaise.QI ↔ u.QI :=
  forall_congr' fun y => (u y).qi_fromRaise

variable {u : A.Hom B i}

theorem Bijective.on (h : u.Bijective) (U : Set X) :
    Function.Bijective (u.on U) :=
  (show (u.pull (.subtype U)).Bijective from fun _ => h _).Γ

theorem QI.on (h : u.QI) (c : Cohort P) (ha : Flexible P A) (hb : Flexible P B)
    (p : P U) : (u.on U).QI := by
  have g := u.fromRaise.qi_iff_fiber_acyclic.mp (u.qi_fromRaise.mpr h)
  have q := (u.fromRaise.qi_on_iff_fiber U).mpr
    (g.ΓOn c ((ha.raise i).fiber hb _) p)
  have := q.composeLeft (DG.Hom.qi_of_bijective _ ((A.bijective_raiser i).on U))
  exact this

theorem QI.Γ (h : u.QI) (c : Cohort P) (ha : Flexible P A) (hb : Flexible P B) :
    u.Γ.QI := by
  have g := u.fromRaise.qi_iff_fiber_acyclic.mp (u.qi_fromRaise.mpr h)
  have q := u.fromRaise.qi_Γ_iff_fiber.mpr
    (g.Γ c ((ha.raise i).fiber hb _))
  have := q.composeLeft (DG.Hom.qi_of_bijective _ (A.bijective_raiser i).Γ)
  exact this

theorem QI.Γ_flabby (h : u.QI) (ha : A.Flabby) (hb : B.Flabby) : u.Γ.QI :=
  h.Γ Cohort.opens ha hb

theorem QI.Γ_soft [RegularSpace X] [ParacompactSpace X]
    (h : u.QI) (ha : A.Soft) (hb : B.Soft) : u.Γ.QI :=
  h.Γ Cohort.closed ha hb

end Map

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
