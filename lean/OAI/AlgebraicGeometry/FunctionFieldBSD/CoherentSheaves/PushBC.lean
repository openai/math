module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Square
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Push
import OAI.NumberTheory.Transcendence.Geo.Log.RingForms


@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X X' Y Y' : Scheme.{0}}
  {f : X ⟶ Y} {g : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y}

lemma square_le_preimage (w : a ≫ f = g ≫ b)
    {U : Y.Opens} {V : Y'.Opens} (e : V ≤ b ⁻¹ᵁ U) :
    g ⁻¹ᵁ V ≤ a ⁻¹ᵁ f ⁻¹ᵁ U := by
  intro x hx
  change (a ≫ f) x ∈ U
  rw [w]; exact e hx

private lemma commApp (f : X ⟶ Y) {V : X.Opens} {U : Y.Opens} (e : V ≤ f ⁻¹ᵁ U) :
    f.appLE _ _ e ≫ (X.secEquiv V).toCommRingCatIso.hom =
      (Y.secEquiv U).toCommRingCatIso.hom ≫ CommRingCat.ofHom (f.map𝒪.appLE e) :=
  ConcreteCategory.hom_ext _ _ (f.secEquiv_appLE e)

lemma square_pushout_app (h : IsPullback a g f b) [IsAffineHom f]
    {U : Y.Opens} {V : Y'.Opens} (e : V ≤ b ⁻¹ᵁ U)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsPushout (CommRingCat.ofHom (b.map𝒪.appLE e)) (CommRingCat.ofHom (f.map𝒪.app U))
      (CommRingCat.ofHom (g.map𝒪.app V))
      (CommRingCat.ofHom (a.map𝒪.appLE (square_le_preimage h.w e))) := by
  have hle := square_le_preimage h.w e
  have po := (isIso_pushoutSection_iff h e le_rfl (inf_eq_right.mpr hle).symm).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ hU hV (IsAffineHom.isAffine_preimage U hU))
  exact po.flip.of_iso (Y.secEquiv U).toCommRingCatIso (Y'.secEquiv V).toCommRingCatIso
    (X.secEquiv _).toCommRingCatIso (X'.secEquiv _).toCommRingCatIso
    (commApp b e) (commApp f le_rfl) (commApp g le_rfl) (commApp a hle)

variable {M : Y.Mod} {M' : Y'.Mod} {N : X.Mod} {N' : X'.Mod}

lemma square_bc (h : IsPullback a g f b) [IsAffineHom f]
    {c : Map f.map𝒪 M N} {d : Map g.map𝒪 M' N'}
    {u : Map b.map𝒪 M M'} {v : Map a.map𝒪 N N'}
    (hN : N.QC) (hc : c.IsPush) (hd : d.IsPush) (hv : v.IsBC)
    (comm : ∀ s, d.rawMap (u.rawMap s) = v.rawMap (c.rawMap s)) :
    u.IsBC := by
  have : IsAffineHom g :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) h inferInstance
  intro y
  obtain ⟨U,hU,hy,_⟩ := exists_affine (x := b y) Filter.univ_mem
  obtain ⟨V,hV,hy,e⟩ := exists_affine ((b ⁻¹ᵁ U).isOpen.mem_nhds (x := y) hy)
  change V ≤ b ⁻¹ᵁ U at e
  refine (((hc.qc hN).secModels hU).map_iff u e).mp
    ((models_iff hV.affineData).mpr ⟨(hd.qc (hv.qc hN)).secModels hV,?_⟩) y hy
  have hle := square_le_preimage h.w e
  exact (hN.isBC_appLE (IsAffineHom.isAffine_preimage _ hU)
    (IsAffineHom.isAffine_preimage _ hV) v hle (fun x _ => hv x)).restrict_pushout_bijective
      (square_pushout_app h e hU hV) (u.appLE e) (c.app U) (d.app V)
      (hc.bijective_app U) (hd.bijective_app V) (Map.square_appLE comm le_rfl le_rfl hle e)

lemma square_push (h : IsPullback a g f b) [IsAffineHom f]
    {c : Map f.map𝒪 M N} {d : Map g.map𝒪 M' N'}
    {u : Map b.map𝒪 M M'} {v : Map a.map𝒪 N N'}
    (hN : N.QC) (hc : c.IsPush) (hu : u.IsBC) (hv : v.IsBC)
    (comm : ∀ s, d.rawMap (u.rawMap s) = v.rawMap (c.rawMap s)) :
    d.IsPush := by
  have hp := N'.isPush_counit g
  let i := hp.lift d
  have e : (N'.counit g).precomp i = d := by
    ext x m; exact hp.lift_apply d x m
  rw [← e, hp.precomp_iff, ← hu.postcomp_iff]
  refine square_bc h hN hc hp hv (fun s => ?_)
  change ((N'.counit g).precomp i).rawMap (u.rawMap s) = _
  rw [e, comm]

lemma fwdBC_isBC (h : IsPullback a g f b) [IsAffineHom f]
    {v : Map a.map𝒪 N N'} (hN : N.QC) (hv : v.IsBC) :
    ((N'.isPush_counit g).squarePush (N.counit f) v h.w).IsBC :=
  square_bc h hN (N.isPush_counit f) (N'.isPush_counit g) hv
    ((N'.isPush_counit g).squarePush_raw _ _ _)

/-- Base change isomorphism. -/
def Map.IsBC.fwdBC {v : Map a.map𝒪 N N'} (hv : v.IsBC)
    (h : IsPullback a g f b) [IsAffineHom f] (hN : N.QC) :
    ((N.fwd f).pb b).Equiv (N'.fwd g) :=
  (fwdBC_isBC h hN hv).pbEquiv

lemma Map.IsBC.counit_fwdBC_unit {v : Map a.map𝒪 N N'} (hv : v.IsBC)
    (h : IsPullback a g f b) [IsAffineHom f] (hN : N.QC) (s : (N.fwd f).Raw) (x : X') :
    N'.counit g x (hv.fwdBC h hN (g x) ((N.fwd f).unit b (g x) (s (b (g x))))) =
      v x (N.counit f (a x) (s (f (a x)))) := by
  rw [fwdBC, pbEquiv_unit]
  exact congrFun ((N'.isPush_counit g).squarePush_raw (N.counit f) v h.w s) x

abbrev pbFwd (h : IsPullback a g f b) [IsAffineHom f] (hN : N.QC) :
    ((N.fwd f).pb b).Equiv ((N.pb a).fwd g) :=
  (N.isBC_unit a).fwdBC h hN

end OAI.NumberTheory.Transcendence.ModSh
