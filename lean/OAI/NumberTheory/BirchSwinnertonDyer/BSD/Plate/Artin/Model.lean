module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Dies
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Sheaf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.PushMaps

/-!
# Model for fibered cochains by direct image
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open Sing Set Function Filter _root_.Topology Topology

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  {M : Type} [AddCommGroup M]

abbrev Vertical.toR {p : E → X} (v : Vertical p M) : (Co E M).Hom v.V.RΓ :=
  v.V.η.Γ.comp v.pack

private lemma germ_surj {A : Sheaf X} (h : A.Flabby) (x : X) :
    Surjective (A.eval x) := by
  intro a
  obtain ⟨U,o,xU,s,rfl⟩ := A.realize_open a
  obtain ⟨t,rfl⟩ := h o s
  exact ⟨t,rfl⟩

/-- The pushforward realizes the specification and gives derived QI. -/
lemma Vertical.model (he : Nice E) (p : CMap E X) (M : Type) [AddCommGroup M] :
    ∃ v : Vertical p M, v.toR.QI := by
  have := he.mt
  let A := CoSheaf E M
  let pack := ((A.fromPush p).Γ.inverse₀ (A.fromPush_bijective_Γ p)).comp (CoSheaf.toΓ E M)
  have b : Bijective pack :=
    (DG.Hom.bijective_inverse _ _).comp (CoSheaf.toΓ_bijective E M)
  have f : (A.push p).Flabby := by
    intro U o s
    obtain ⟨t,ht⟩ := CoSheaf.res_surjective _ M ((A.fromPush p).ΓOn (mapsTo_preimage p U) s)
    obtain ⟨u,rfl⟩ := (A.fromPush_bijective_Γ p).2 t
    exact ⟨u,(A.fromPush_bijective_ΓOn p o).1 ht⟩
  refine ⟨⟨_,pack,fun x => (germ_surj f x).comp b.2,?_⟩,
    (flab f).comp (DG.Hom.qi_of_bijective _ b)⟩
  intro x a
  have e (U : Set X) :
      (A.fromPush p).ΓOn (mapsTo_preimage p U) ((A.push p).res U (pack a)) =
      CoSheaf.toΓOn (p ⁻¹' U) M a :=
    congrArg (A.res (p ⁻¹' U)) ((A.fromPush p).Γ.apply_inverse
      (A.fromPush_bijective_Γ p) (CoSheaf.toΓ E M a))
  constructor
  · intro h
    obtain ⟨U,hU,o,xU⟩ := mem_nhds_iff.mp (((pack a).good x).eq_zero h)
    have z : (A.push p).res U (pack a) = 0 :=
      Sheaf.Γ.ext fun y => hU y.property
    exact ⟨U,o.mem_nhds xU,
      by rw [← CoSheaf.toSub_toΓOn,← e,z,map_zero,map_zero]⟩
  · rintro ⟨W,hx,h⟩
    obtain ⟨U,hU,o,xU⟩ := mem_nhds_iff.mp hx
    have z : (A.push p).res U (pack a) = 0 := by
      apply (A.fromPush_bijective_ΓOn p o).1
      rw [e,map_zero]
      apply (CoSheaf.toSub_bijective (o.preimage p.continuous) M).1
      rw [CoSheaf.toSub_toΓOn,← sub_res (preimage_mono hU),h,map_zero,map_zero]
    exact DFunLike.congr_fun z ⟨x,xU⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
