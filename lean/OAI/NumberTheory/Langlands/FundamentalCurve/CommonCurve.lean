module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.OrbitsPlaceLabel
public import OAI.NumberTheory.Langlands.FundamentalCurve.RecoveryCoverAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.StageSheaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Functions
import OAI.NumberTheory.Langlands.FundamentalCurve.Constant
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.PlacePt.PointTopology

/-!
# Compact-place points and motions of the common cover

`Tower.CommonCurve`: part of `fc:main:cover` and some of its illustration
(time periods and inertia).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks
open Sites

theorem ClosedPoints.minimal_cell {k : Type} [CommRing k] {G : Ground} {D : Display k}
    [G.Places] [G.OrbitRules] {M : Marks G.Pt D} {T : G.Z → DisplayMap D D}
    (h : M.ClosedPoints T) (v) : MinimalInvariant T (M.patch (G.cell v)) := by
  obtain ⟨x,hx⟩ := G.cell_nonempty v
  refine (h.minimal _).mpr ⟨v,rfl,fun w hw => ?_⟩
  have hx' : G.place x = w := (h.member w x).mp (hw.ge.trans ((h.member v x).mpr hx))
  exact hx'.symm.trans hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Sites _root_.CategoryTheory Display Context

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]

local notation "L" => Level.full (T := T)

/-- The common cover. -/
abbrev cover : T.commonCurve.site.Sh := T.commonCurve.object true (free _ 1)

/-- The left action by endomorphisms. -/
abbrev coverMotion : TimeGroup T.K →* End T.cover := T.commonCurve.objectAction true

/-- Motion by `z` as map of presentations. -/
abbrev coverTurn (z : (L).ground.Z) : DisplayMap T.commonSite T.commonSite :=
  T.commonCurve.turnOne true z

/-- Compact-place point of the cover, by definition a closed point in a
minimal nonempty invariant closed locus. Represented by open complement. -/
def CompactPoint (U : Patch T.commonSite) :=
  IsCoatom U ∧ ∃ V, MinimalInvariant T.coverTurn V ∧ V ≤ U

variable [B.Valid] [T.Valid] [HaveStabilizers]

abbrev pin (x : PlacePt T.K) : Patch T.commonSite :=
  (L).line.patch {x}

/-- Frame/site, action, compact points and quotients clauses
of `fc:main:cover`. -/
structure CommonCurve [(L).ground.OrbitRules] : Prop extends T.CoverClauses where
  ringed : Presheaf.IsSheaf T.commonCurve.site.J
    (T.commonCurve.site.pullBase (functionsBase B.k))
  aut : Function.Bijective T.coverMotion
  pin_injective : Function.Injective T.pin
  compactPoint_iff (U) : T.CompactPoint U ↔ ∃ x, U = T.pin x
  smul_pin (z : TimeGroup T.K) (x) :
    (T.pin x).restrict (T.coverTurn z⁻¹) = T.pin (z • x)
  rational (x : PlacePt T.K) :
    (L).ground.place x = Place.ratEquiv x.rational
  points :
    T.commonLines.ClosedPoints T.coverTurn

theorem commonCurve_of [HaveCurve] (hc : HaveCoverClauses) :
    T.CommonCurve := by
  have : (L).CurveFacts := inferInstance
  have vp := (L).curveClosedPoints true true
  refine {
    toCoverClauses := hc B T
    ringed := Display.isSheaf_functions _
    aut := (L).curveRules.objectAction_bijective _ _ ((L).curveRigid _)
    pin_injective := ?_
    compactPoint_iff := ?_
    smul_pin := fun z x => vp.equivariant x z
    rational := fun x => x.asCompactPt.label_eq_rational
    points := vp }
  · intro x y e
    by_contra h
    have g : T.pin x ⊔ T.pin y = ⊤ := vp.disjoint x y h
    rw [e, sup_idem] at g
    exact (vp.point y).1 g
  intro U
  constructor
  · rintro ⟨hu,V,hv,le⟩
    obtain ⟨v,rfl⟩ := ((vp.minimal V).mp hv).exists
    obtain ⟨x,_,e⟩ := vp.all_points v _ hu le
    exact ⟨x,e⟩
  · rintro ⟨x,rfl⟩
    exact ⟨vp.point x, _, vp.minimal_cell _, (vp.member _ x).mpr rfl⟩

namespace CommonCurve

variable {T} [(Level.full (T := T)).ground.OrbitRules]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  (h : T.CommonCurve)

local notation "φ" => ZF.subtype T.K ι

include h

/-- Place labeling of the relative compact orbits.
`fc:main:cover`, indexing clause. -/
theorem relative_labels :
    Function.Surjective (fun x : PlacePt T.K => x.place ι) ∧
    (∀ x : PlacePt T.K, (x.place ι).restrict (algebraMap ℚ F) =
      Place.ratEquiv.symm ((L).ground.place x)) ∧
    ∀ x y : PlacePt T.K, x.place ι = y.place ι ↔
      ∃ z, (T.pin x).restrict (T.coverTurn (φ z)⁻¹) = T.pin y := by
  refine ⟨PlacePt.place_surjective T.K ι, fun x => ?_, fun x y => ?_⟩
  · rw [x.restrict_rational, h.rational, Equiv.symm_apply_apply]
  · simp only [h.smul_pin, h.pin_injective.eq_iff]
    exact x.place_eq_place ..

theorem pin_stabilizer (x : PlacePt T.K) (z : ZF T.K ι) :
    (T.pin x).restrict (T.coverTurn (φ z)⁻¹) = T.pin x ↔ z ∈ x.DF ι := by
  rw [h.smul_pin, h.pin_injective.eq_iff]
  rfl

open _root_.Topology

omit [B.R.NeutralTensor] [SecondCountableTopology T.K] [(Level.full (T := T)).ground.OrbitRules] h in
/-- The relative compact orbits, with their given topology, are homogeneous. -/
theorem orbit_quotient (x : PlacePt T.K) :
    IsCompact (placeFiber T.K ι (x.place ι)) ∧
    IsQuotientMap (fun z => (⟨φ z • x, x.place_smul ι z⟩ : placeFiber T.K ι (x.place ι))) := by
  refine ⟨isCompact_placeFiber .., IsOpenMap.isQuotientMap ?_ ?_ ?_⟩
  · apply IsOpenMap.subtype_mk
    exact x.isOpenMap_orbit.comp (ZF.subtype_isOpenEmbedding T.K ι).isOpenMap
  · exact ((φ).continuous.smul continuous_const).subtype_mk _
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (x.place_eq_place ι y).mp (Eq.symm hy)
    exact ⟨z,rfl⟩

/-- Inertia at any geometric test on such a closed point is the whole
stabilizer. (Tag occurrences; tag injective on inertia by
`CoverClauses.inertia`.) -/
theorem tags (X : (T.zfCurve ι).Test) (hx : Geometric X.base)
    (x : PlacePt T.K)
    (e : T.commonLines.OnPoint x ((T.zfCover ι).up X)) (z) :
    (∃ f : X ⟶ X, (T.commonCurve.unaryAct (φ).toMonoidHom).proj.map f = 𝟙 _
        ∧ (T.zfCover ι).tag f = z) ↔ z ∈ x.DF ι := by
  rw [h.inertia.equation _ X hx z, x.mem_DF, x.mem_D]
  refine ⟨?_, fun p => .inr ⟨x,e,p⟩⟩
  rintro (r|⟨y,v,u⟩)
  · change φ z = 1 at r
    rw [r, one_smul]
  exact h.inertia.disjoint hx v e ▸ u

/-- The period at any geometric test on a compact point.
`fc:main:cover`, flow illustration. -/
theorem returns (X : (T.kfCurve ι).Test) (hx : Geometric X.base)
    (x : PlacePt T.K) (e : T.commonLines.OnPoint x ((T.kfCover ι).up X))
    (t : ℝ) :
    T.commonCurve.RunningReturn (φ).toMonoidHom X (.ofAdd t) ↔
      t ∈ (x.place ι).times := by
  rw [(h.flow ι).return_iff, x.place_times]
  let Y := (T.commonCurve.toFullQuot (φ).toMonoidHom).obj X
  have key := h.tags ι Y hx x e
  constructor
  · rintro ⟨f,m,g⟩
    exact ⟨_, (key _).mp ⟨f,m,rfl⟩, congrArg Multiplicative.toAdd g⟩
  · rintro ⟨z,v,g⟩
    obtain ⟨f,m,rfl⟩ := (key z).mpr v
    exact ⟨f,m, congrArg Multiplicative.ofAdd g⟩

end CommonCurve
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
