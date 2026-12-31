module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CommonCurve
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelBuild
public import OAI.NumberTheory.Langlands.ComponentArtin

import OAI.NumberTheory.Langlands.Proper
import OAI.NumberTheory.Langlands.FinPlace.Residue
public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughParam
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowField
import OAI.NumberTheory.Langlands.ProlongExists

/-!
# The common cover (`fc:main:cover`)

The headline statement `CommonCover`.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open _root_.Topology Tower _root_.NumberField

section
variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [FullLocal K] {F : Type} [Field F] [NumberField F]

/-- The local description of the stabilizer `x.DF ι`. -/
structure CommonLocal (ι : ClosureHom ℚ F) : Prop where
  times (x : PlacePt K) (t) : t ∈ (x.place ι).times ↔ ∃ z ∈ x.DF ι, z.1.toAdd = t
  above (x : PlacePt K) (v : Place F) : x.place ι = v → ∃ P : Prolong K ι v, P.pt = x
  infinite (v : InfinitePlace F) (P : Prolong K ι v) :
    Set.range P.locInf = P.D ∧ IsClosedEmbedding P.locInf
  finite (v : FinPlace F) (P : Prolong K ι v) :
    Function.Surjective P.toWeil ∧
    (∀ z : P.D, z.val.1.toAdd =
      (LocalWeil.degree _ (P.toWeil z)).toAdd * Real.log v.q) ∧
    Set.range P.locFin = P.D ∧
    IsClosedEmbedding P.locW ∧
    IsCompact {w | (P.locW w).1 = 1} ∧
    Function.Surjective P.proj ∧
    (∀ p h, P.toWeil ⟨P.locFin p,h⟩ = P.proj p.1)

variable {B : Base} [B.Valid] [HaveStabilizers]

/-- Conclusions about the curve of a given tower, once set up.

* Automorphisms, compact points (use also `CommonCurve.relative_labels`,
  `pin_stabilizer`), quotient assertions;
* Group structure/time/central section: definitionally the product;
  compactness in `GalCompact T.K`, second countability in setup;
  profinite quotient, topology;
* Local groups. -/
structure CommonAt (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    [(Level.full : T.Level).ground.OrbitRules] : Prop extends T.CommonCurve where
  profinite :
    ∃ e : (T.K ⧸ Subgroup.connectedComponentOfOne T.K) ≃ₜ* AbsGal ℚ,
      ∀ k, e (k : T.K) = GalCompact.gal T.K k
  topology : IsClosedEmbedding
    (fun z : TimeGroup T.K => fun i : LevelObject B.P => T.proj i.m z)
  places {E : Type} [Field E] [NumberField E] (ι : ClosureHom ℚ E) :
    CommonLocal T.K ι

end

/-- `fc:main:cover`. -/
structure CommonCover : Prop where
  arithmetic : ∃ B : Base, B.Valid
  field (B : Base) [B.Valid] : IsAlgClosed B.k ∧ CharZero B.k
  levels (B : Base) [B.Valid] : ∃ T : Tower B, T.Valid
  [stabilizers : HaveStabilizers]
  curve {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    ∃ (_ : SecondCountableTopology T.K) (_ : (Level.full : T.Level).ground.OrbitRules),
      CommonAt T

private theorem commonLocal (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [StabProjection K] [FullLocal K] [FullLocalBasic K]
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    CommonLocal K ι where
  times x := x.place_times ι
  above x v := Prolong.exists_pt ι v x
  infinite _ P := ⟨P.range_locInf, P.locInf_isClosedEmbedding⟩
  finite v P := by
    refine ⟨P.toWeil_surjective, fun z => ?_, P.range_locFin, P.locW_isClosedEmbedding,
      ?_, P.proj_surjective, fun p _ => (P.toWeil_eq_iff ..).mpr (P.gal_locFin p)⟩
    · rw [← v.resCard_comp, ← LocalWeil.ntime_apply_na, P.ntime_toWeil]
      rfl
    · exact (isProperMap_fst_of_compactSpace.comp
        P.locW_isClosedEmbedding.isProperMap).isCompact_preimage isCompact_singleton

theorem common_of [HaveBase] [HaveTower] [LieQuotientSeparationAPI]
    [HaveScalarClosure] [HaveCurve] [EnoughParam]
    (cover : HaveCoverClauses)
    (components : ∀ (B : Base) [B.Valid] (T : Tower B) [T.Valid], ComponentArtin T.K) :
    CommonCover where
  arithmetic := HaveBase.valid
  field _ := ⟨by infer_instance, by infer_instance⟩
  levels := HaveTower.valid
  stabilizers := by infer_instance
  curve {B} _ T _ := by
    have := components B T
    exact ⟨inferInstance, inferInstance, {
      toCommonCurve := T.commonCurve_of cover
      profinite := ⟨ComponentArtin.equiv T.K, fun _ => rfl⟩
      topology := T.limit.1
      places := commonLocal T.K
    }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
