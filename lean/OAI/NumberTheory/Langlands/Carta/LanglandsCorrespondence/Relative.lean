module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Geometry
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
import OAI.NumberTheory.Langlands.MapBar

/-!
# Relative compatibility

Use a motion arc above the field map. This directly gives both Mackey
conditions. Also check that conjugation via the arc accounts for the
change of markings. For producing local lifts use `Place.mapBar`, as in
`GlobalLanglandsGroup.LocMackey.Square`.
-/

public noncomputable section

set_option autoImplicit false

open NumberField

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

open Langlands

open Langlands.LocalWeil Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasLoc K] [LocMackey K]
  {E : Type} [Field E] [NumberField E] (κ : ClosureHom ℚ E)

section

variable {K ι κ} (a : MotionArc K ι κ)

private lemma relative_fin (v : FinPlace F) :
    RelativeFinite (scene K ι) (scene K κ) a.f.base a.map v := by
  constructor
  · exact ⟨fun w => Place.mapBar _ (congrArg Place.finite w.2),
      fun _ => (Place.mapBar_isometry _ _).continuous, fun _ => Place.map_algebraMap _ _⟩
  · rintro ⟨l, c, e⟩
    obtain ⟨r, m⟩ := LocMackey.fin a v Subtype.val Subtype.val_injective (by simp) l c e
    refine ⟨fun w => LocalWeil.map (l w) (c w), r, ?_, m⟩
    intro w g x
    rw [toGalois_map]
    exact (l w).bar_galMap _ _

private lemma relative_inf (v : InfinitePlace F) :
    RelativeInfinite (scene K ι) (scene K κ) a.f.base a.map v := by
  unfold RelativeInfinite
  intro S
  let l (w : S) : ClosureHom v.Comp w.val.Comp :=
    Place.mapBar _ (congrArg Place.infinite w.2)
  have c w : Continuous (l w).base := (Place.mapBar_isometry _ _).continuous
  have e w (x) : (l w).base (algebraMap F _ x) = algebraMap E _ (a.f.base x) :=
    Place.map_algebraMap _ _ x
  obtain ⟨r, m⟩ := LocMackey.inf a v Subtype.val Subtype.val_injective (by simp) l c e
  refine ⟨fun w => LocalWeil.map (l w) (c w), r, ?_, m⟩
  intro w
  refine ⟨fun h => map_j _ _ ((arch_degree w.val).1.mp h), (l w).archTwist,
    ((l w).isometry_archTwist (c w)).continuous, ?_, ?_⟩
  · intro x
    rw [ClosureHom.archTwist_archEmb, e]
  · intro z
    rw [map_ofComplex]
    exact congrArg _ (Units.ext ((l w).coe_archTwistUnits z))

private lemma relative_arc :
    Relative (placed K ι) (placed K κ) a.f.base := by
  refine ⟨(1, a.k), a.map, ?_, a.subtype_map, a.map_fst, relative_fin a, relative_inf a⟩
  intro x
  change GalCompact.gal K a.k (κ.emb κ.finite (a.f.base x)) = ι.emb ι.finite x
  apply ι.bar.injective
  apply a.f.bar.injective
  have eqn (z) : a.f.bar (ι.bar (GalCompact.gal K a.k z)) = κ.bar z :=
    congrArg (fun t => t.bar z) a.eq
  rw [eqn, κ.bar_emb, ι.bar_emb, a.f.commutes]

end

lemma relative (f : F →+* E) :
    Relative (placed K ι) (placed K κ) f := by
  obtain ⟨a, ha⟩ := MotionArc.exists_arc K ι κ (.of f)
  have g : a.f.base = f := congrArg ClosureHom.base ha
  rw [← g]
  exact relative_arc a

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
