module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Effacement

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open Sing

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  {M : Type} [AddCommGroup M]

private lemma ev {p : E → X} (v : Vertical p M) (x a) :
    v.V.evR x (v.toR a) = (v.V.stalk x).id (v.ev x a) :=
  v.V.evR_η x (v.pack a)

/-- Relative classes on a bundle die over some finite cover.

The conclusion allows any bundle mapping to the given one over said cover;
in particular the pullback bundle itself. -/
theorem bundle (h : Erases X) (he : Nice E) {p : E → X} (hp : IsBundle p)
    (hf : ∀ x, Finite (Betti (p ⁻¹' {x}) M))
    (x : X) (a : Co E M) (ha : RelCycle (res (p ⁻¹' {x}) M) a) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (q : Y → X) (y : Y),
      IsFiniteCover q ∧ q y = x ∧
      ∀ {F : Type} [TopologicalSpace F], Nice F →
        ∀ {r : F → Y} (_ : IsBundle r) {g : F → E} (hg : Continuous g),
          p ∘ g = q ∘ r →
          RelBoundary (res (r ⁻¹' {y}) M) (pull hg M a) := by
  have := h.nice.lc
  obtain ⟨v,_⟩ := Vertical.model he ⟨p,hp.continuous⟩ M
  -- Lift to relative cycle for restriction to stalk instead of to fiber.
  obtain ⟨b,hb,e⟩ := ha.lift (v.onto x) (res_surjective _ _)
    (DG.id _) _ (fun c => (v.fiber_ev x c).symm)
    (DG.Hom.qi_of_bijective _ Function.bijective_id) (v.fiber_qi hp x)
  change RelBoundary _ (a - b) at e
  -- Now apply sheaf effacement.
  obtain ⟨Y,_,q,y,hq,rfl,kill⟩ := (effacement h (v.habitable hp hf) x _
    (hb.map _ _ (ev v x))).witness
  refine ⟨Y,_,q,y,hq,rfl,?_⟩
  intro F _ hF r hr g hg sq
  obtain ⟨w,hw⟩ := Vertical.model hF ⟨r,hr.continuous⟩ M
  obtain ⟨u,nat⟩ := v.natural w q hg sq
  have k := kill u
  rw [Vertical.toR,DG.Hom.comp_apply,Sheaf.Map.RΓ_η,nat] at k
  -- Reflect vanishing back to singular cochains.
  have c : RelCycle (w.ev y) (pull hg M b) :=
    hb.map _ (u y) (fun z => DFunLike.congr_fun (nat z).symm y)
  have d := RelBoundary.reflect c (w.onto y) _ _ (ev w y)
    hw (DG.Hom.qi_of_bijective _ Function.bijective_id) k
  have d' : RelBoundary (res (r ⁻¹' {y}) M) (pull hg M b) :=
    d.map (DG.id _) _ (fun z => (w.fiber_ev y z).symm)
  refine d'.of_error ?_
  rw [← map_sub]
  have m : Set.MapsTo g (r ⁻¹' {y}) (p ⁻¹' {q y}) :=
    fun z hz => (congrFun sq z).trans (congrArg q hz)
  exact e.map _ _ (res_pull hg m)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
