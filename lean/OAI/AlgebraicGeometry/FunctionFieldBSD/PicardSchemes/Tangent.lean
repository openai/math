module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Morph
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.TanSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.OCoh
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.SquareZero
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.SpCut
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
import OAI.RingTheory.LocalAlgebra.Factorial
import Mathlib.RingTheory.DualNumber
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# Tangent space of Pic⁰

The line deformation kernel is both the tangent space by
representability and H¹(O) by the units sequence. Compatibility
with dual-number scaling and functoriality.
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
variable {A D : AGp (Sp k)} {D' : AGp (Sp K)} {P : Lines X (over D.alg)}

open DualNumber
namespace TangentProof

private lemma ann_eps {B : Type} [CommRing B] (f : k[ε] →+* B) (hf : f.Flat) (b : B) :
    f ε * b = 0 ↔ f ε ∣ b := by
  constructor
  · intro h
    have colon : (⊥ : Ideal k[ε]).colon {ε} ≤ Ideal.span {ε} := by
      intro a ha
      rw [Ideal.mem_span_singleton, ← fst_eq_zero_iff_eps_dvd]
      have hh : a * ε = 0 := Submodule.mem_colon_singleton.mp ha
      simpa using congrArg TrivSqZeroExt.snd hh
    have := Ideal.map_mono colon (OAI.RingTheory.LocalAlgebra.mem_map_colon_of_flat hf
      (by rw [show f ε * b = 0 from h]; exact zero_mem _))
    rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
  · rintro ⟨z,rfl⟩
    simp [← mul_assoc, ← map_mul]

private abbrev s (k : Type) [Field k] : (Sp k).pt k := Sp.pt (.id k)
private abbrev S (k : Type) [Field k] : Over (Sp k) := Over.mk (s k).hom
private abbrev E (k : Type) [Field k] : Over (Sp k) := Over.mk (thick (s k)).hom

private lemma sid : (S k).hom = 𝟙 (Sp k) := Sp.map_id
private lemma eh : (E k).hom = Sp.map (algebraMap k k[ε]) :=
  show Sp.map (algebraMap k k[ε]) ≫ (S k).hom = _ by rw [sid, Category.comp_id]

private abbrev iota (k : Type) [Field k] : S k ⟶ E k :=
  Over.homMk (Sp.map (red k)) (congrArg Scheme.pt.hom (thick_red _))

private abbrev scale (a : k) : E k ⟶ E k :=
  Over.homMk (Sp.map (dualScale a)) (congrArg Scheme.pt.hom (thick_dualScale ..))

private local instance : Unique (Sp k[ε]) := by
  have hu (x : k[ε]) : IsNilpotent x ↔ ¬IsUnit x := by
    rw [TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simp
  have := (((Ring.krullDimLE_zero_and_isLocalRing_tfae k[ε]).out 1 3 rfl rfl).mpr hu).1
  have : Subsingleton (Sp k[ε]) := Ring.KrullDimLE.subsingleton_primeSpectrum k[ε]
  exact uniqueOfSubsingleton (Sp.map (red k) default)

private local instance : IsClosedImmersion (Sp.map (red k)) :=
  IsClosedImmersion.spec_of_surjective _ red_surjective

private local instance : Surjective (Sp.map (red k)) :=
  ⟨Function.surjective_to_subsingleton _⟩

private abbrev q (X : SchFT k) := pullback.fst X.π (E k).hom
private abbrev p (X : SchFT k) : pullback X.π (E k).hom ⟶ Sp k[ε] := pullback.snd X.π (E k).hom

private abbrev e (X : SchFT k) := (p X).spSections ε
private lemma ee (X : SchFT k) : e X * e X = 0 := by simp [e, ← map_mul]

private def deform (X : SchFT k) : X.X.OH 1 →+ Lines X (E k) :=
  (nilClass (e X) (ee X)).comp ((q X).pullO 1)

private lemma deform_exact (X : SchFT k) :
    Function.Injective (deform X) ∧
    Function.Exact (deform X) (specializeLine X (iota k)) := by
  have redE : Sp.map (red k) ≫ (E k).hom = 𝟙 _ := (Over.w (iota k)).trans sid
  let z := pullback.lift (𝟙 X.X) (X.π ≫ Sp.map (red k))
    (show _ ≫ X.π = _ ≫ (E k).hom by rw [Category.assoc, redE, Category.comp_id]; simp)
  have zq : z ≫ q X = 𝟙 _ := pullback.lift_fst ..
  have pb : IsPullback z X.π (p X) (Sp.map (red k)) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd ..) (IsPullback.of_hasPullback ..)
    rw [zq, redE]
    exact .of_horiz_isIso (by simp)
  have : Surjective z := MorphismProperty.of_isPullback pb.flip inferInstance
  have : IsClosedImmersion z := MorphismProperty.of_isPullback pb.flip inferInstance
  have ker (x : X.X) (b) : z.mapOs x b = 0 ↔ e X (z x) () ∣ b := by
    have kred : RingHom.ker (red k) = Ideal.span {ε} :=
      Ideal.ext fun _ => fst_eq_zero_iff_eps_dvd.trans Ideal.mem_span_singleton.symm
    rw [← RingHom.mem_ker, ← z.stalk_ker, OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.stalk_pullback_ker pb,
      kred, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    rfl
  obtain ⟨inj,hex⟩ := nil_exact (q X) z zq _ (ee X) ker
    (fun y b => ann_eps _ ((p X).flat_spStalk y) b)
  refine ⟨inj,fun L => ?_⟩
  have eq : changeParam X (iota k) = pullback.fst X.π (S k).hom ≫ z := by
    apply pullback.hom_ext
    · rw [changeParam_fst, Category.assoc, zq, Category.comp_id]
    · rw [changeParam_snd, Category.assoc, pb.w, ← Category.assoc, pullback.condition,
        sid]
      exact (Category.comp_id _).symm =≫ _
  have : IsIso (S k).hom := by
    rw [sid]
    exact (Iso.refl (Sp k)).isIso_hom
  change (changeParam X (iota k)).picMap L = 0 ↔ _
  rw [eq, Scheme.Hom.comp_picMap, AddMonoidHom.comp_apply, map_eq_zero_iff]
  · exact hex L
  exact (viaIso (asIso (pullback.fst X.π (S k).hom))).injective

private lemma deform_natural (f : Y ⟶ X) (a : X.X.OH 1) :
    restrictLine f (deform X a) = deform Y (f.hom.pullO 1 a) := by
  have he : (restrictObj f (E k)).map𝒪.sections (e X) = e Y := by
    unfold e
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_spSections, restrictObj_snd]
  unfold restrictLine deform
  rw [AddMonoidHom.comp_apply, nilClass_map _ _ (ee Y) he, AddMonoidHom.comp_apply]
  congr 1
  rw [← AddMonoidHom.comp_apply, ← Scheme.Hom.pullO_comp, restrictObj_fst,
    Scheme.Hom.pullO_comp]
  rfl

private lemma deform_scale (a : k) (b : X.X.OH 1) :
    letI := X.π.osc
    specializeLine X (scale a) (deform X b) = deform X (a • b) := by
  let w := changeParam X (scale a)
  let u := q X ≫ X.π
  let := X.π.osc
  let := u.osc
  have sc : dualScale a ε = ε * algebraMap k k[ε] a := by
    ext <;> simp
  have he : w.map𝒪.sections (e X) = e X * u.spSections a := by
    have wu : w ≫ p X = p X ≫ Sp.map (dualScale a) := changeParam_snd ..
    unfold e u
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_spSections, wu,
      Scheme.Hom.spSections_comp_map, RingHom.comp_apply, sc, map_mul,
      pullback.condition.trans ((p X) ≫= eh), Scheme.Hom.spSections_comp_map]
    rfl
  let d := w.map𝒪.sections (e X)
  have sq : d * d = 0 := by unfold d; rw [← map_mul, ee, map_zero]
  have commute : w.pullO 1 ((q X).pullO 1 b) = (q X).pullO 1 b := by
    rw [← AddMonoidHom.comp_apply, ← Scheme.Hom.pullO_comp, changeParam_fst]
  unfold deform specializeLine
  rw [AddMonoidHom.comp_apply, nilClass_map w _ sq rfl, commute, AddMonoidHom.comp_apply,
    Scheme.Hom.pullO_smul (show q X ≫ X.π = u from rfl), nilClass_smul u a _ sq he]

/-! ## Tangent space -/

private lemma based_neutral {L : Lines X (E k)}
    (h : specializeLine X (iota k) L = 0) (x : star k ⟶ X) :
    Neutral X L ∧ Based X x L := by
  refine ⟨?_,(Sp k[ε]).pic_subsingleton.elim _ _⟩
  intro Ω _ _ j t
  have lift : ∃ u, u ≫ iota k = t := by
    obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced (X := Sp Ω) t.left (Sp.map (red k))
      (fun _ _ => (Sp.map (red k)).surjective _)
    change g ≫ (iota k).left = t.left at hg
    refine ⟨Over.homMk g ?_, ?_⟩
    · rw [← Over.w (iota k), ← Category.assoc, hg, Over.w]
    · ext : 1
      exact hg
  obtain ⟨u,rfl⟩ := lift
  rw [← specializeLine_specializeLine, h, map_zero]
  exact algTrivial_zero

private def evPt (r : RepresentsZero X x D P) {R : Type} [CommRing R] (t : (Sp k).pt R) :
    D.pt t →+ Lines X (Over.mk t.hom) :=
  (r.evaluate _).comp Sec.toPt.symm.toAddMonoidHom

variable (r : RepresentsZero X x D P)

private lemma evPt_inj {R : Type} [CommRing R] (t : (Sp k).pt R) :
    Function.Injective (evPt r t) :=
  (r.evaluate_injective _).comp Sec.toPt.symm.injective

private lemma evPt_red (a : D.pt (thick (s k))) :
    specializeLine X (iota k) (evPt r _ a) = evPt r _ (D.redDual (s k) a) :=
  r.specialize_evaluate (iota k) (Sec.toPt.symm a)

private lemma exists_v {L : Lines X (E k)} (h : specializeLine X (iota k) L = 0) :
    ∃ v : D.ratLie, evPt r _ v.dualPt = L := by
  obtain ⟨a,rfl⟩ := (r.mem_range_evaluate L).mpr (based_neutral h x)
  obtain ⟨b,rfl⟩ := (Sec.toPt (q := thick (s k))).symm.surjective a
  have hb : D.redDual (s k) b = 0 := (evPt_inj r _) (by
    rw [← evPt_red, map_zero]; exact h)
  obtain ⟨v,rfl⟩ := exists_dualPt b hb
  exact ⟨v,rfl⟩

private lemma exists_d (v : D.ratLie) : ∃ y, deform X y = evPt r _ v.dualPt :=
  (deform_exact X).2 _ |>.mp (by rw [evPt_red, redDual_dualPt, map_zero])

private def d (v : D.ratLie) := (exists_d r v).choose

private lemma d_spec (v : D.ratLie) : deform X (d r v) = evPt r _ v.dualPt :=
  (exists_d r v).choose_spec

private lemma d_bijective : Function.Bijective (d r) := by
  constructor
  · intro v w h
    apply dualPt_injective
    apply evPt_inj r
    rw [← d_spec, ← d_spec, h]
  · intro y
    obtain ⟨v,h⟩ := exists_v r ((deform_exact X).2 (deform X y) |>.mpr ⟨y,rfl⟩)
    exact ⟨v,(deform_exact X).1 ((d_spec r v).trans h)⟩

private lemma d_add (v w : D.ratLie) : d r (v + w) = d r v + d r w := by
  apply (deform_exact X).1
  rw [d_spec, map_add, d_spec, d_spec, dualPt_add, map_add]

private lemma d_smul (a : k) (v : D.ratLie) :
    letI := X.π.osc
    d r (a • v) = a • d r v := by
  let := X.π.osc
  apply (deform_exact X).1
  rw [d_spec, ← deform_scale, d_spec, dualPt_smul]
  exact (r.specialize_evaluate (scale a) (Sec.toPt.symm v.dualPt)).symm

end TangentProof

open TangentProof

/-- The tangent space is naturally H¹(O). -/
public def RepresentsZero.tangent (r : RepresentsZero X x D P) :
    letI := X.π.osc
    D.ratLie ≃ₗ[k] X.X.OH 1 :=
  letI := X.π.osc
  { Equiv.ofBijective (d r) (d_bijective r) with
    map_add' := d_add r
    map_smul' := d_smul r }

public lemma Compatible.tangent {f : Y ⟶ X} {y : star k ⟶ Y} {g : D ⟶ A} {Q}
    (h : Compatible f g P Q) (r : RepresentsZero X x D P) (r' : RepresentsZero Y y A Q)
    (v : D.ratLie) :
    r'.tangent (g.d _ v) = f.hom.pullO 1 (r.tangent v) := by
  apply (deform_exact Y).1
  change deform Y (d r' (g.d _ v)) = deform Y (f.hom.pullO 1 (d r v))
  rw [d_spec, ← deform_natural, d_spec, dualPt_d]
  have ksec : Sec.toPt.symm (g.pt _ v.dualPt) = Sec.map g (Sec.toPt.symm v.dualPt) := by
    apply Sec.toPt.injective
    rw [Sec.toPt_map, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact (congrArg (r'.evaluate (E k)) ksec).trans
    (h.evaluate r r' (E k) (Sec.toPt.symm v.dualPt))

public instance : Tangent where
  h {_k} _ {X} _ _ _ r :=
    letI := X.π.osc
    r.tangent.finrank_eq

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
