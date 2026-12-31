module

public import OAI.NumberTheory.Langlands.BlochKato.Mixed.Connection.Connecting
public import OAI.NumberTheory.Langlands.BlochKato.Mixed.WD
public import OAI.NumberTheory.Langlands.SelmerGeometric
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.GlobalMap
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.FRep.FunctorProd

/-!
# Global residue at v

For geometric extension classes, the boundary of the chosen "unit"
in WD(1) (normalized arbitrarily). Linearity via naturality under
morphisms from product coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open Connection FRep

variable [PeriodRings] [LocalWDData] [LocalWDTheory] [Fss] [GeoAPI] [BK.Geo]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y Z : FRep (QpBar p) (AbsGal F)}
  (h : X.Geometric) (g : Y.Geometric)
  (v : FinPlace F) (u : K ((1 : FRep (QpBar p) (AbsGal F)).wd v))

section
omit [Fss] [GeoAPI] [BK.Geo]
include h g

private theorem wcomp (hZ : Z.Geometric) (b : Y.Hom Z) (a : X.Hom Y) :
    X.wdMap v (b.comp a) = (Y.wdMap v b).comp (X.wdMap v a) :=
  (h.loc v).localWDMap_comp (g.loc v) (hZ.loc v) (b.restrict _) (a.restrict _)

private def evalC (x : C (X.wd v)) :
    X.Hom Y →ₗ[QpBar p] C (Y.wd v) where
  toFun f := cMap (X.wdMap v f) x
  map_add' f f' := by
    have eq : X.wdMap v (f + f') = X.wdMap v f + X.wdMap v f' :=
      (h.loc v).localWDMap_add (g.loc v) (f.restrict _) (f'.restrict _)
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    rw [eq, cMap_mkQ, cMap_mkQ, cMap_mkQ, ← map_add]
    rfl
  map_smul' a f := by
    have eq : X.wdMap v (a • f) = a • X.wdMap v f :=
      (h.loc v).localWDMap_smul (g.loc v) a (f.restrict _)
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    rw [eq, cMap_mkQ, cMap_mkQ, RingHom.id_apply, ← map_smul]
    rfl
end

private def Rel (c : X.Z1) (q : C (X.wd v)) : Prop :=
  Boundary (X.wdMap v c.incl) (c.extension.wdMap v c.proj) u q

include h

omit [BK.Geo] in
private theorem rel (c : X.Z1) (hc : c.extension.Geometric) :
    ∃ q, Rel v u c q :=
  ⟨_, boundary ((h.wdMap_shortExact hc geometric_one _ _ v).mpr c.shortExact)
    (Fss.wd hc v).semisimple u⟩

include g in
omit [Fss] [BK.Geo] in
private theorem natural {c : X.Z1} {d : Y.Z1}
    (hc : c.extension.Geometric) (hd : d.extension.Geometric)
    {x} (hx : Rel v u c x)
    (f : X.Hom Y) (hf : f.pushH1 (X.mkH1 c) = Y.mkH1 d)
    {q} (hq : Rel v u d q) :
    q = cMap (X.wdMap v f) x := by
  obtain ⟨e,ei,ep⟩ := ((f.pushZ1 c).represents_iff_mkH1_eq d).mpr hf
  let b := e.toIntertwiningMap.comp (c.extensionMap f)
  refine via hx _ (c.extension.wdMap v b) ?_ ?_ hq
  · rw [← wcomp h hc v hd, ← wcomp h g v hd]
    refine congrArg _ ?_
    ext z
    exact ei (f z)
  · rw [← wcomp hc hd v geometric_one]
    refine congrArg _ ?_
    ext z
    exact ep (c.extensionMap f z)

private theorem wellDefined (z : X.geomExt) :
    ∃ q, ∀ c, X.mkH1 c = z.val → Rel v u c q := by
  have geo {c} (ec : X.mkH1 c = z.val) : c.extension.Geometric :=
    (c.mkH1_mem_geomExt h).mp (ec.symm ▸ z.prop)
  obtain ⟨c,ec⟩ := X.mkH1_surjective z.val
  obtain ⟨q,hq⟩ := rel h v u c (geo ec)
  let f : X.Hom X := .id _
  refine ⟨cMap (X.wdMap v f) q, fun d ed => ?_⟩
  obtain ⟨q',hq'⟩ := rel h v u d (geo ed)
  rw [← natural h h v u (geo ec) (geo ed) hq f (ec.trans ed.symm) hq']
  exact hq'

private def r (z : X.geomExt) : C (X.wd v) := (wellDefined h v u z).choose

include g in
private theorem on_push (z : X.geomExt) (f : X.Hom Y) (w : Y.geomExt)
    (ew : f.pushH1 z.val = w.val) :
    r g v u w = evalC h g v (r h v u z) f := by
  obtain ⟨c,ec⟩ := X.mkH1_surjective z.val
  have hc := (c.mkH1_mem_geomExt h).mp (ec.symm ▸ z.prop)
  obtain ⟨d,ed⟩ := Y.mkH1_surjective w.val
  have hd := (d.mkH1_mem_geomExt g).mp (ed.symm ▸ w.prop)
  exact natural h g v u hc hd ((wellDefined h v u z).choose_spec c ec) f (by rw [ec,ew,ed])
    ((wellDefined g v u w).choose_spec d ed)

public def residue : X.geomExt →ₗ[QpBar p] C (X.wd v) where
  toFun := r h v u
  map_add' a b := by
    obtain ⟨z,e⟩ := (geomExt_functorial.prodEquiv X X).surjective (a,b)
    let f := X.fst X
    let g := X.snd X
    have e₁ : f.pushH1 z.val = a.val :=
      congrArg Subtype.val (congrArg Prod.fst e)
    have e₂ : g.pushH1 z.val = b.val :=
      congrArg Subtype.val (congrArg Prod.snd e)
    have hl := on_push (h.prod h) h v u z
    have e₃ : (f + g).pushH1 z.val = a.val + b.val := by
      obtain ⟨c,ec⟩ := (X.prod X).mkH1_surjective z.val
      rw [← e₁, ← e₂, ← ec]
      simp only [Hom.pushH1_mkH1, ← map_add]
      rfl
    rw [hl _ a e₁, hl _ b e₂, hl _ (a + b) e₃, map_add]
  map_smul' t a := by
    have hl := on_push h h v u a
    let f : X.Hom X := .id _
    obtain ⟨c,ec⟩ := X.mkH1_surjective a.val
    have e₁ : f.pushH1 a.val = a.val := by rw [← ec]; rfl
    have e₂ : (t • f).pushH1 a.val = t • a.val := by
      rw [← ec, ← map_smul]
      rfl
    rw [hl _ a e₁, hl _ (t • a) e₂, map_smul]
    rfl

public theorem residue_boundary (z : X.geomExt) (c : X.Z1) (ec : X.mkH1 c = z.val) :
    Boundary (X.wdMap v c.incl) (c.extension.wdMap v c.proj) u (residue h v u z) :=
  (wellDefined h v u z).choose_spec c ec

include g in
public theorem residue_push (f : X.Hom Y) (z : X.geomExt) (w : Y.geomExt)
    (ew : f.pushH1 z.val = w.val) :
    residue g v u w = cMap (X.wdMap v f) (residue h v u z) :=
  on_push h g v u z f w ew

end OAI.NumberTheory.Langlands.BlochKato.Mixed
