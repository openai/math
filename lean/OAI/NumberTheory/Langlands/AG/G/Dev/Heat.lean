module

public import OAI.NumberTheory.Langlands.AG.G.Dev.BeadFr
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.QC.Push
import OAI.NumberTheory.Langlands.AG.FrobAlg.Algebra
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.AffineDescent

/-!
# Frobenius geometric inputs for support localization

In particular we use the calculation of `QC.exists_frobPush_stalk`,
retaining its naturality.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.G.Dev

open Space

variable {k : Type} [Field k] {X : Space k} {i : ℤ} {x : X.Pt} {M N P : QC X}

open ModuleCat (restrictScalars)
variable {A B : CommAlgCat.{0} k}

private def pack {R : Type} [CommRing R] {S T : ModuleCat.{0} R} (f : S →ₗ[R] T) : S ⟶ T :=
  ModuleCat.ofHom f

private lemma shift (x : X A) (i : A ⟶ B) (hi : Function.Bijective i)
    (r : A →+* A) :
    Nonempty (QC.ev x ⋙ restrictScalars r ≅
      QC.ev (X.map i x) ⋙ restrictScalars (i.hom.toRingHom.comp r)) := by
  let u : QC.ev x ⋙ restrictScalars r ⟶
      QC.ev (X.map i x) ⋙ restrictScalars (i.hom.toRingHom.comp r) := {
    app := fun M => pack {
      toFun := M.mapL i rfl
      map_add' := map_add (M.mapL i rfl)
      map_smul' := fun a y => (M.mapL i rfl).map_smulₛₗ (r a) y }
    naturality := fun M N f => by
      ext y
      exact (f.naturality i rfl y).symm }
  have : IsIso i := (ConcreteCategory.isIso_iff_bijective _).mpr hi
  have h (M) : IsIso (u.app M) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (M.map (x := x) i rfl)
    exact Function.bijective_iff_has_inverse.mpr ⟨M.map (inv i)
      (by rw [← X.map_comp, IsIso.hom_inv_id, X.map_id]), fun _ => by simp, fun _ => by simp⟩
  have := NatIso.isIso_of_isIso_app u
  exact ⟨asIso u⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

-- Following QC.Push (`exists_frobPush` and `exists_frobPush_stalk`)
private lemma fev (ha : Affine (X.rootProjHom p)) (x : X A)
    (sq : IsPullback ((ofPoint x).baseChange (rootTwist p)) ((Spec A).rootProjHom p)
      (X.rootProjHom p) (ofPoint x)) :
    Nonempty (QC.frobPush p X ⋙ QC.ev x ≅ QC.ev x ⋙ restrictScalars (pfrob A p)) := by
  let B := restrictAlg (pfrob k p) A
  have sq' : IsPullback (rootSpec p A).inv (Spec.map (relFrobAlg p A)) ((Spec A).rootProjHom p)
      (𝟙 _) := by
    refine .of_horiz_isIso ⟨Space.hom_ext (fun C f => CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))⟩
    exact (map_pow f.hom a p).symm
  have sq'' := sq'.paste_horiz sq
  rw [Category.id_comp] at sq''
  have := ha.hasPush
  have := QC.isIso_pushEvMap ha sq''
  refine ⟨(Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (asIso (QC.pushEvMap sq'')) ≪≫ ?_⟩
  exact (shift x ((rootSpec p A).inv.app (𝟙 B)) Function.bijective_id (pfrob A p)).some.symm

private lemma at_stalk [IsScheme X] (ha : Affine (X.rootProjHom p))
    (x : X.Pt) :
    Nonempty (QC.frobPush p X ⋙ St x ≅ St x ⋙ restrictScalars (pfrob (stalk x) p)) := by
  apply fev p ha
  refine isPullback_of_app (rootProjHom_nat p _) (fun _ _ _ h _ => app_injective (ofStalk x) h)
    (fun A y z e => ?_)
  change X (rootAlg p A) at y
  change X.map (rootProj p A) y = X.map z (stalkPoint x) at e
  have h (q) : point y q ≤ x := by
    erw [← primeMap_rootProj p A q, ← point_map, e, point_map]
    exact (isStalk x).le _
  obtain ⟨a, rfl⟩ := (isStalk x).lift y h
  exact ⟨a, rfl, stalk_ext ((X.map_comp ..).trans e)⟩

variable [FTSep X]

private lemma degree (x : X.Pt) [ZeroCast (IsLocalRing.ResidueField (stalk x)) p] :
    FrobAlg.degree (pfrob (IsLocalRing.ResidueField (stalk x)) p) =
    p ^ (iDim x).toNat := by
  let f : IsLocalRing.ResidueField (stalk x) →+* residue x :=
    Ideal.Quotient.lift _ (special x).hom.toRingHom
      (fun a h => (special_eq_zero _ _).mpr h)
  have hf : f.Finite := RingHom.Finite.of_surjective _ (fun b => by
    obtain ⟨a,rfl⟩ := special_surjective x b
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩)
  have ft := (FTSep.finiteType X).locallyFiniteType
  have := ft.residue_essFiniteType x
  have e := ft.locallyFiniteExpansion.dimCl_eq_trdeg x
  have ht := ft.locallyFiniteExpansion.dimCl_lt_top x
  rw [iDim, Int.toNat_natCast, e]
  exact (FrobAlg.degree_finite p hf).symm.trans (FrobAlg.degree_field p k _ (e ▸ ht))

private lemma size (x : X.Pt) (hm : M.stalkLength x = 1) :
    Nonempty (At x ((QC.frobPush p X).obj M) ≅
      SimpleStalk.copies _ (p ^ (iDim x).toNat)) := by
  have : ZeroCast (IsLocalRing.ResidueField (stalk x)) p := by
    constructor
    rw [← map_natCast (algebraMap k (IsLocalRing.ResidueField (stalk x))),
      ZeroCast.eq_zero, map_zero]
  have hf := finiteMap_rootProjHom p (FTSep.finiteType X).locallyFiniteType
  obtain ⟨e⟩ := at_stalk p hf.affine x
  obtain ⟨j⟩ := SimpleStalk.restrict_iso (pfrob (stalk x) p)
    (pfrob (IsLocalRing.ResidueField (stalk x)) p)
    (RingHom.ext fun a => map_pow (IsLocalRing.residue (stalk x)) a p) (pow_pos (Fact.out : p.Prime).pos _)
    (degree p x) hm
  exact ⟨e.app M ≪≫ j⟩

variable [GLengthAPI k]

lemma coh {s : Set X.Pt} (hm : M.CohOn s) :
    ((QC.frobPush p X).obj M).CohOn s := by
  have h := (FTSep.finiteType X).locallyFiniteType
  have hfin := hm.finite.frobPush p h
  refine ⟨hfin, fun x hx => hm.support ?_⟩
  by_contra hz
  refine (GLengthAPI.length_zero hfin x).mp ?_ hx
  obtain ⟨e⟩ := at_stalk p (finiteMap_rootProjHom p h).affine x
  apply at_zero.mp
  apply IsZero.of_iso _ (e.app M)
  exact (restrictScalars (pfrob (stalk x) p)).map_isZero (at_zero.mpr ((GLengthAPI.length_zero hm.finite x).mpr hz))

public theorem ember [Fact (ringChar k).Prime] [PerfectRing k (ringChar k)]
    [GBasic k] : ∃ F : QC X ⥤ QC X, Ember F := by
  let q := ringChar k
  let F := QC.frobPush q X
  have hf := finiteMap_rootProjHom q (FTSep.finiteType X).locallyFiniteType
  have hl := QC.frobPush_preservesFiniteLimits q hf.affine
  have hr := QC.frobPush_preservesFiniteColimits q hf.affine
  refine ⟨F, hl, hr, coh q, ?_, fun x => ⟨pfrob _ q, fun _ => rfl, at_stalk q hf.affine x⟩,
    fun x {_} h => size q x h⟩
  intro s M hm
  have h : IsFr (fr s) := by
    have add : K0.IsAdditive (QC.CohOn s) (fun M => cl s (F.obj M)) :=
      ⟨fun _ _ e => cl_iso _ (F.mapIso e),
        fun hs _ hn _ => rel ((SEPair.of hs).map F) (coh q hn)⟩
    obtain ⟨L,hL⟩ := K0.exists_lift add
    apply Classical.epsilon_spec
    refine ⟨L, ?_⟩
    intro q' _ _ _
    have := ZeroCast.charP k q'
    obtain rfl : q = q' := ringChar.eq k q'
    exact fun {_} hm => hL _ hm
  exact h q hm

end OAI.NumberTheory.Langlands.AG.G.Dev
