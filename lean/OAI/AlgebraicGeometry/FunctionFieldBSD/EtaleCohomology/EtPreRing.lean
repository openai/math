module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.EtPre

/-!
# Affine chart naturality in terms of ring maps
-/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OverPoint

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {X Y : Scheme.{0}} (U : EtAff X) {x : X.GeomPt}

def EtAff.ρ (t : x.Lift U.pt.hom) : U.R →+* x.O :=
  t.spanPt.toRingHom

lemma EtAff.ρ_hom (t : x.Lift U.pt.hom) :
    Sp.map (U.ρ t) = t.span :=
  congrArg Scheme.pt.hom (Sp.pt_toRingHom _)

lemma EtAff.ρ_pt (t : x.Lift U.pt.hom) :
    U.pt.map (U.ρ t) = x.locPoint :=
  Scheme.pt.ext (by change Sp.map _ ≫ _ = _; rw [U.ρ_hom,t.span_fac]; rfl)

namespace EtPre

variable {A : EtPre X} {B : EtPre Y}

lemma restricts_of_ring
    (h : ∀ (U V : EtAff X) (φ : U.R →+* V.R) (_ : U.pt.map φ = V.pt) (a : A.obj U),
      ∃ b : A.obj V, ∀ (x : X.GeomPt) (t : x.Lift U.pt.hom) (v : x.Lift V.pt.hom),
        (V.ρ v).comp φ = U.ρ t → A.germ v b = A.germ t a) :
    A.Restricts := by
  intro U V g a
  obtain ⟨b,hb⟩ := h U V (Sp.pre g.left)
    (Scheme.pt.ext (by rw [Scheme.pt.hom_map,Sp.map_pre]; exact g.w)) a
  refine ⟨b,fun x v => hb x _ v (Sp.ptEquiv.symm.injective (Scheme.pt.ext ?_))⟩
  change Sp.map _ = Sp.map _
  rw [Sp.map_comp,V.ρ_hom,Sp.map_pre,U.ρ_hom,span_res x v g]

lemma compatibleOver_of_ring {f : Y ⟶ X} {u : ∀ y, A.stalk (y.push f) →+ B.stalk y}
    (h : ∀ (U : EtAff X) (V : EtAff Y) (φ : U.R →+* V.R)
      (_ : U.pt.map φ = f.pt V.pt) (a : A.obj U),
      ∃ b : B.obj V, ∀ (y : Y.GeomPt) (t : (y.push f).Lift U.pt.hom) (v : y.Lift V.pt.hom),
        (V.ρ v).comp φ = (y.mapO f).comp (U.ρ t) → B.germ v b = u y (A.germ t a)) :
    CompatibleOver A B f u := by
  intro U V g w a
  obtain ⟨b,hb⟩ := h U V (Sp.pre g)
    (Scheme.pt.ext (by rw [Scheme.pt.hom_map,Sp.map_pre]; exact w.w)) a
  refine ⟨b,fun y v => hb y _ v (Sp.ptEquiv.symm.injective (Scheme.pt.ext ?_))⟩
  change Sp.map _ = Sp.map _
  rw [Sp.map_comp,V.ρ_hom,Sp.map_pre,Sp.map_comp,U.ρ_hom]
  exact congrArg Scheme.pt.hom (v.spanPt_map w).symm

end EtPre
end OAI.AlgebraicGeometry.FunctionFieldBSD

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

abbrev EtAff.id (R : Type) [CommRing R] : EtAff (Sp R) :=
  @EtAff.mk _ R _ ⟨𝟙 _⟩ (inferInstanceAs (Etale (𝟙 (Sp R))))

namespace EtPre

variable {X : Scheme.{0}} (A : EtPre X) (h : A.Valid)
    (U : EtAff X)

def objOfSections : (A.ab h).Sections →+ A.obj U where
  toFun s := (A.sec h U).symm ((A.ab h).sheets.mkSec _ (s.isGlobal _))
  map_zero' := map_zero (A.sec h U).symm
  map_add' _ _ := by rw [← map_add]; rfl

lemma germ_objOfSections (s : (A.ab h).Sections) (x : X.GeomPt)
    (t : x.Lift U.pt.hom) :
    A.germ t (A.objOfSections h U s) = s.app x () :=
  congrArg (·.app x t) ((A.sec h U).apply_symm_apply ((A.ab h).sheets.mkSec _ (s.isGlobal _)))

variable [IsIso U.pt.hom]
private def uniqueLift (x : X.GeomPt) : x.Lift U.pt.hom :=
  ⟨x.hom ≫ inv U.pt.hom,by simp⟩

lemma bijective_objOfSections : Function.Bijective (A.objOfSections h U) := by
  have uu (x : X.GeomPt) (t : x.Lift U.pt.hom) : t = uniqueLift U x :=
    Lift.ext ((cancel_mono U.pt.hom).mp (t.fac.trans (uniqueLift U x).fac.symm))
  constructor
  · intro s t e
    refine Sheets.Hom.ext (funext fun x => funext fun _ => ?_)
    rw [← A.germ_objOfSections h U s x (uniqueLift U x),
      ← A.germ_objOfSections h U t x (uniqueLift U x),e]
  · intro a
    have g : (A.ab h).sheets.Global (fun x => A.germ (uniqueLift U x) a) := by
      intro W
      let f : W ⟶ U.chart := ⟨W.hom ≫ inv U.pt.hom,
        show (_ ≫ _) ≫ U.pt.hom = _ from by simp⟩
      refine ((A.sec h U a).good.res f).congr (fun x t => ?_)
      change A.germ _ a = _
      exact congrArg (fun z => A.germ z a) (uu x _)
    refine ⟨(A.ab h).sheets.mkGlobal _ g,h.ext fun x t => ?_⟩
    rw [A.germ_objOfSections,uu x t]
    rfl

def sections : A.obj U ≃+ (A.ab h).Sections :=
  (AddEquiv.ofBijective _ (A.bijective_objOfSections h U)).symm

lemma sections_app (a : A.obj U) (x : X.GeomPt) (t : x.Lift U.pt.hom) :
    (A.sections h U a).app x () = A.germ t a := by
  rw [← A.germ_objOfSections h U _ x t]
  exact congrArg (A.germ t) ((A.sections h U).symm_apply_apply a)

end EtPre
end OAI.AlgebraicGeometry.FunctionFieldBSD
