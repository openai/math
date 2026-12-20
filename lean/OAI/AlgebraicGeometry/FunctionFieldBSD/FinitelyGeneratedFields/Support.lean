module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Orientation

/-!
# Functoriality of the sheaf complex computing cohomology with supports
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function
open OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

namespace Support

variable {X Y : Scheme.{0}} {S : Set X} {T : Set Y}

lemma maps_supported {A : AbSh.{_,1} (EtSite X)} {B : AbSh.{_,1} (EtSite Y)}
    (b : A.Arrow B)
    (hb : ∀ p : Y.GeomPt, (b.base p : X.GeomPt).center ∈ S → p.center ∈ T)
    (p : Y.GeomPt) {x} (hx : x ∈ Sheaf.supported A S (b.base p)) :
    b.app p x ∈ Sheaf.supported B T p := by
  obtain ⟨U,s,hs,u,rfl⟩ := hx
  refine ⟨_, b.onSection (.canonical _ U) s, fun q h v => ?_, u, rfl⟩
  rw [b.onSection_apply]
  exact (congrArg (b.app q) (hs _ (fun e => h (hb q e))
    ((Sh.Piece.canonical b.base U).app q v))).trans (map_zero _)

lemma mapsTo {A : CxSh.{_,1} (EtSite X)} {B : CxSh.{_,1} (EtSite Y)}
    (b : A.Arrow B)
    (hb : ∀ p : Y.GeomPt, (b.base p : X.GeomPt).center ∈ S → p.center ∈ T) :
    b.MapsTo (Sheaf.supportedCx A S) (Sheaf.supportedCx B T) :=
  fun p i _ hx => maps_supported (b.term i) hb p hx

variable {R R' : Type} [CommRing R] [CommRing R']
  (f : Y ⟶ X) (h : f ⁻¹' S ⊆ T) (a : R →+* R')

@[implicit_reducible]
def mor : (complex R S).Arrow (complex R' T) :=
  (CxSh.Arrow.const (EtSite.map f) (Cx.single.map 0 a.toAddMonoidHom)).god.restrict
    (mapsTo _ (fun p => @h p.center))

lemma global :
    (toGlobal R' T).comp (mor f h a).global =
      ((postCx R a).comp (pullCx R f h)).comp (toGlobal R S) :=
  (obj _ _).ι_cancel (congrArg (fun g => g.comp ((obj _ _).ι.comp (toGlobal R S)))
    (Et.rg_post_pull a.toAddMonoidHom f).symm)

variable {i : ℤ}

lemma globalH (x : H R S i) :
    (globalEquiv R' T i).symm (post a (pull f h x)) =
      (mor f h a).global.H i ((globalEquiv R S i).symm x) := by
  obtain ⟨x,rfl⟩ := (globalEquiv R S i).surjective x
  rw [AddEquiv.symm_apply_apply]
  apply (globalEquiv R' T i).injective
  rw [AddEquiv.apply_symm_apply]
  simpa only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] using!
    congrArg (fun g => g.H i x) (global f h a).symm

lemma value_map (p : Y.GeomPt) (x : H R S i) :
    value p (post a (pull f h x)) =
      ((mor f h a).H i).app p (value _ x) := by
  change (complex R' T).toH _ i ((globalEquiv R' T i).symm (post a (pull f h x))) p () = _
  rw [globalH]
  exact congrArg (fun s => s p ()) ((mor f h a).toH_onSection (.unit _ (.const _ Unit)) i _)

variable (R) in
/-- Identify cohomology with supports as hypercohomology. -/
def equiv (hs : IsClosed S) (i : ℤ) :
    H R S i ≃+ (complex R S).Rsections.H i :=
  (globalEquiv R S i).symm.trans (AddEquiv.ofBijective _
    ((show (complex R S).intoRsections.Qiso from intoCochains_qiso hs _) i))

lemma natural (hs : IsClosed S) (ht : IsClosed T) (x : H R S i) :
    equiv R' ht i (post a (pull f h x)) = (mor f h a).rg.H i (equiv R hs i x) := by
  change (complex R' T).intoRsections.H i ((globalEquiv R' T i).symm _) = _
  rw [globalH, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    CxSh.Arrow.intoRsections, Cx.Hom.comp_H]
  rfl

end Support
end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
