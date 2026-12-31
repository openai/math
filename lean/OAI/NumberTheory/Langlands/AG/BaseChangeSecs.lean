module

public import OAI.NumberTheory.Langlands.AG.QC.BaseChange
public import OAI.NumberTheory.Langlands.AG.QC.Secs
public import OAI.NumberTheory.Langlands.SpaceRebase
public import OAI.NumberTheory.Langlands.AG.Presentation
public import Mathlib.RingTheory.RingHom.Flat
public import OAI.NumberTheory.Langlands.AG.QC.SecModel
import OAI.NumberTheory.Langlands.AG.SecFlat

/-!
# Sections after changing base ring

Explicit flat base change at two different base rings. Via Rebase this
reduces to flat base change along an affine square within one category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k l : Type} [CommRing k] [CommRing l] (σ : k →+* l)
    {X : Space k} {U : Space l} {M N : QC X}

namespace QC

def Sec.baseChange (s : M.Sec) : ((QC.baseChange σ).obj M).Sec where
  eval x := s.eval x
  naturality φ h := s.naturality (restrictMap σ φ) h

def Sec.baseChangeL (M : QC X) : M.Sec →ₛₗ[σ] ((QC.baseChange σ).obj M).Sec where
  toFun := Sec.baseChange σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Sec.baseChange_map (s : M.Sec) (f : M ⟶ N) :
    (s.map f).baseChange σ = (s.baseChange σ).map ((QC.baseChange σ).map f) := rfl

lemma Sec.baseChange_pull (s : M.Sec) {Y : Space k} (f : Y ⟶ X) :
    (s.pull f).baseChange σ = (s.baseChange σ).pull (f.baseChange σ) := rfl

variable [HasPush (toPt X)] [HasPush (toPt (X.baseChange σ))]

/-- The small sections comparison. -/
def baseChangeSecs (M : QC X) :
    (secs X).obj M →ₛₗ[σ] (secs (X.baseChange σ)).obj ((baseChange σ).obj M) :=
  (secsEquiv _).symm.toLinearMap.comp ((Sec.baseChangeL σ M).comp (secsEquiv M).toLinearMap)

lemma secsEquiv_baseChange (s : (secs X).obj M) :
    secsEquiv _ (baseChangeSecs σ M s) = (secsEquiv M s).baseChange σ :=
  (secsEquiv _).apply_symm_apply _

lemma baseChangeSecs_naturality (f : M ⟶ N) (s : (secs X).obj M) :
    (secs _).map ((baseChange σ).map f) (baseChangeSecs σ M s) =
      baseChangeSecs σ N ((secs _).map f s) := by
  apply (secsEquiv _).injective
  rw [secsEquiv_naturality, secsEquiv_baseChange, secsEquiv_baseChange, secsEquiv_naturality]
  rfl

end QC

namespace Rebase

variable {σ} {A : CommAlgCat.{0} l} {f : X ⟶ Spec (restrictAlg σ A)}
  {g : U ⟶ Spec A} (r : Rebase σ f g)

abbrev sheaf (M : QC X) := (QC.pull r.map).obj ((QC.baseChange σ).obj M)

def secMap (M : QC X) : M.Sec →+ (r.sheaf M).Sec where
  toFun s := (s.baseChange σ).pull r.map
  map_zero' := rfl
  map_add' _ _ := rfl

lemma secMap_eval (s : M.Sec) {B} (u : U B) : (r.secMap M s).eval u = s.eval (r.app u) := rfl

lemma secMap_bijective (M : QC X) : Function.Bijective (r.secMap M) := by
  constructor
  · intro s t e
    refine QC.Sec.ext fun D x => ?_
    obtain ⟨B, u, i, h⟩ := r.ess x
    rw [← s.naturality _ h, ← t.naturality _ h]
    congr 1
    rw [← r.secMap_eval, e]
    rfl
  intro s
  have ex (D) (x : X D) :
      ∃ m, ∀ (B) (u : U B) (δ : restrictAlg σ B ⟶ D)
        (e : X.map δ (r.app u) = x), M.map δ e (s.eval u) = m := by
    obtain ⟨C, v, i, h⟩ := r.ess x
    refine ⟨M.map i.hom h (s.eval v), fun B u δ e => ?_⟩
    obtain ⟨φ, hφ, he⟩ := r.lift (show X.map (δ ≫ i.inv) (r.app u) = r.app v by
      rw [map_comp, e, ← h, ← map_comp]; simp)
    have step : X.map (restrictMap σ φ) (r.app u) = r.app v := by rw [r.naturality, hφ]
    have key : M.map _ step (s.eval u) = s.eval v := s.naturality φ hφ
    erw [← key, M.map_map]
    simp only [he, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  choose m hm using ex
  have nat {D E} {x : X D} {y : X E} (φ) (h : X.map φ x = y) :
      M.map φ h (m D x) = m E y := by
    obtain ⟨B, u, i, e⟩ := r.ess x
    erw [← hm D x B u _ e, M.map_map, hm]
  refine ⟨⟨m _, nat⟩, ?_⟩
  refine QC.Sec.ext fun B u => ?_
  show m _ (r.app u) = s.eval u
  erw [← hm _ _ _ u _ (X.map_id _), M.map_id]

def secEquiv (M : QC X) : M.Sec ≃+ (r.sheaf M).Sec :=
  AddEquiv.ofBijective _ (r.secMap_bijective M)

set_option backward.isDefEq.respectTransparency.types false in
/-- A small model can be used for either category. -/
def downModel (T : QC.SecModel g (r.sheaf M)) : QC.SecModel f M where
  P := T.P
  sec := T.sec.trans (r.secEquiv M).symm
  smul a t B x := by
    let E := r.secEquiv M
    suffices E.symm (T.sec (a • t)) = QC.Sec.scale f a (E.symm (T.sec t)) from
      congrArg (fun z => z.eval x) this
    rw [AddEquiv.symm_apply_eq]
    refine QC.Sec.ext fun D u => ?_
    have h := congrArg (fun z => z.eval u) (E.apply_symm_apply (T.sec t))
    change (E.symm (T.sec t)).eval (r.app u) = (T.sec t).eval u at h
    show _ = (show _ ⟶ _ from f.app (r.app u)).hom a • (E.symm (T.sec t)).eval (r.app u)
    rw [h, r.comm]
    exact T.smul a t u

lemma downModel_sec (T : QC.SecModel g (r.sheaf M)) (t : T.P) :
    r.secMap M ((r.downModel T).sec t) = T.sec t :=
  (r.secEquiv M).apply_symm_apply _

end Rebase

namespace QC

/-- Canonical small model over the base. -/
def secsModel (M : QC X) [HasPush (toPt X)] :
    SecModel (toPt X ≫ (ptIso k).hom) M where
  P := (secs X).obj M
  sec := (secsEquiv M).toAddEquiv
  smul a t _ x := congrArg (fun z => z.eval x) ((secsEquiv M).map_smul (a : k) t)

private def over (X : Space k) :
    Rebase σ (pb.snd (toPt X ≫ (ptIso k).hom)
      (Spec.map (fromBase (restrictAlg σ (baseAlg l)))))
      (toPt (X.baseChange σ) ≫ (ptIso l).hom) where
  map := {
    app := fun {B} x => ⟨(x, restrictMap σ (fromBase B)), fromBase_unique _⟩
    naturality := fun φ _ => Subtype.ext
      (Prod.ext rfl (congrArg (restrictMap σ) (fromBase_comp φ).symm)) }
  sq := isPullback_of_app rfl
    (fun _ _ _ h _ => congrArg (fun z => z.val.1) h)
    (fun _ y _ h =>
      ⟨y.val.1, Subtype.ext (Prod.ext rfl ((congrArg (restrictMap σ) (fromBase_unique _)).trans h.symm)),
       fromBase_unique _⟩)

lemma isBC_baseChangeSecs [HasPush (toPt X)] [HasPush (toPt (X.baseChange σ))]
    (hσ : σ.Flat) (P : ShortPresentation X) (M : QC X) :
    IsBC (baseChangeSecs σ M) := by
  let φ := fromBase (restrictAlg σ (baseAlg l))
  have hφ : φ.hom.toRingHom.Flat := hσ
  let u := pb.fst (toPt X ≫ (ptIso k).hom) (Spec.map φ)
  let r := over σ X
  let N := (pull u).obj M
  let S := secsModel M
  let T := secsModel (r.sheaf N)
  let m := S.restrict (r.downModel T) (pb.isPullback _ _).w
  suffices e : baseChangeSecs σ M = m from by
    rw [e]
    exact S.isBC_restrict (r.downModel T) (pb.isPullback _ _) hφ P
  refine LinearMap.ext fun t => ?_
  apply (secsEquiv _).injective
  rw [secsEquiv_baseChange]
  show _ = T.sec (m t)
  have e : (r.downModel T).sec (m t) = (S.sec t).pull u :=
    (r.downModel T).sec.apply_symm_apply _
  have e' := congrArg (r.secMap _) e
  erw [r.downModel_sec] at e'
  exact e'.symm

end QC
end OAI.NumberTheory.Langlands.AG
