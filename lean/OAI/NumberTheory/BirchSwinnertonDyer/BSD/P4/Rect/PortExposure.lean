module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PortAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ExposureBounds
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StageExact

/-!
# Exposure and functoriality of the positive port
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


open SharedCat Category
attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v
variable {p : Cfg} [fl : Flooring p] {C D D' : Type*}
  [Category.{v} C] [Category.{v} D] [Category.{v} D']
  [Abelian C] [Abelian D] [Abelian D']
  {X : Raw p C} {Y : Raw p D} {Z : Raw p D'}
  {x : Valid X} {y : Valid Y} {z : Valid Z}


namespace Valid
variable (x)

def LV : x.L.diagram ⟶ x.V := x.lImpl ≫ eqToHom x.impl_eq

def RV : x.R ⟶ x.V := x.rImpl ≫ eqToHom x.impl_eq

lemma V_ses : BinarySES x.GL x.GR x.LV x.RV := by
  intro p
  unfold LV RV
  rw [← p.desc_comp]
  let e := eqToIso x.impl_eq
  exact (x.vImpl_ses p).of_iso (.refl _) (.refl _) e (by simp) (id_comp _)

lemma V_app (i) :
    BinarySES (x.GL.app i) (x.GR.app i) (x.LV.app i) (x.RV.app i) :=
  x.V_ses.map ((evaluation _ _).obj i)

end Valid

namespace Between
variable (f : Between x y)

abbrev VMap : x.V ⋙ f.t.pip ⟶ y.V := x.vmap y f.t f.link

@[reassoc] lemma LV_VMap (i) :
    f.t.pip.map (x.LV.app i) ≫ f.VMap.app i = f.LMap.app i ≫ y.LV.app i := by
  unfold VMap Valid.LV
  rw [NatTrans.comp_app,Functor.map_comp_assoc,f.impl_commutes,← assoc,
    NatTrans.comp_app,← assoc]
  congr 1
  exact NatTrans.congr_app f.exists_vImpl.choose_spec.1 i


@[reassoc] lemma RV_VMap (i) :
    f.t.pip.map (x.RV.app i) ≫ f.VMap.app i = f.RMap.app i ≫ y.RV.app i := by
  unfold VMap Valid.RV
  rw [NatTrans.comp_app,Functor.map_comp_assoc,f.impl_commutes,← assoc,
    NatTrans.comp_app,← assoc]
  congr 1
  exact NatTrans.congr_app f.exists_vImpl.choose_spec.2 i

lemma Tri.VMap {f : Between x y} {g : Between y z} {j : Between x z}
    (tr : Tri f g j) (i) :
    Arc tr.η.pip (f.VMap.app i) (g.VMap.app i) (j.VMap.app i) := by
  apply ((((x.V_app i).map f.t.pip).map g.t.pip)).port_ext
  · exact Arc.pre
      (a := x.LV.app i)
      (b := y.LV.app i)
      (c := z.LV.app i)
      (f := f.LMap.app i)
      (g := g.LMap.app i)
      (h := j.LMap.app i)
      (f' := f.VMap.app i)
      (g' := g.VMap.app i)
      (h' := j.VMap.app i)
      (η := tr.η.pip)
      (f.LV_VMap i)
      (g.LV_VMap i)
      (j.LV_VMap i)
      (tr.LMap i)
  · exact Arc.pre
      (a := x.RV.app i)
      (b := y.RV.app i)
      (c := z.RV.app i)
      (f := f.RMap.app i)
      (g := g.RMap.app i)
      (h := j.RMap.app i)
      (f' := f.VMap.app i)
      (g' := g.VMap.app i)
      (h' := j.VMap.app i)
      (η := tr.η.pip)
      (f.RV_VMap i)
      (g.RV_VMap i)
      (j.RV_VMap i)
      (tr.RMap i)

lemma RMap_iso (i) (h : f.IsoOn i) : IsIso (f.RMap.app i) := by
  have := f.AMap_iso h
  have := f.KMap_iso i h
  exact ((x.KR_RA_ses.app i).map f.t.pip).isIso_middle (y.KR_RA_ses.app i)
    (f.KMap.app i) _ (f.AMap.app i) (f.KMap_KR i) (f.RMap_RA i)

lemma VMap_iso (i) (h : f.IsoOn i) : IsIso (f.VMap.app i) := by
  have := f.GMap_iso i h
  have := f.LMap_iso i h
  have := f.RMap_iso i h
  exact ((x.V_app i).map f.t.pip).port_iso (y.V_app i)
    (f.GMap.app i) (f.LMap.app i) (f.RMap.app i)
    (f.GMap_GL i).symm (f.GMap_GR i).symm (f.LV_VMap i) (f.RV_VMap i)

end Between

section

variable {Y Z : Raw p C} {y : Valid Y} {z : Valid Z}

namespace Valid
variable (x y)

@[reassoc] lemma LV_vhom (m : X ⟶ Y) :
    x.LV ≫ x.vhom y m = x.Lhom y m ≫ y.LV :=
  NatTrans.ext (funext (x.hom y m).LV_VMap)

@[reassoc] lemma RV_vhom (m : X ⟶ Y) :
    x.RV ≫ x.vhom y m = x.Rhom y m ≫ y.RV :=
  NatTrans.ext (funext (x.hom y m).RV_VMap)
end Valid

namespace RawSeq
variable (w : RawSeq x y z)

lemma RMap : IsSES (x.Rhom y w.f) (y.Rhom z w.g) :=
  w.stage_R

section
variable {D : Type*} [Category* D] [Abelian D]
  {A B A' B' A'' B'' : D}
  (s : BinSum A B) (t : BinSum A' B') (u : BinSum A'' B'')

lemma lrSes : IsSES s.inl s.snd := by
  have : Mono s.inl := mono_of_mono_fac s.inl_fst
  refine ⟨.of_isKernel s.inl_snd (KernelFork.IsLimit.ofι' _ _
    (fun f h ↦ ⟨f ≫ s.fst, s.hom_ext (by simp) (by simp [h])⟩)),
    this, epi_of_epi_fac s.inr_snd⟩

lemma mapSes {a : A ⟶ A'} {b : B ⟶ B'} {c : A' ⟶ A''} {d : B' ⟶ B''}
    (h : IsSES a c) (k : IsSES b d) :
    IsSES (s.map t a b) (t.map u c d) :=
  (lrSes s).nine_mid (lrSes t) (lrSes u) h k
    (u.hom_ext (by simp [h.zero]) (by simp [k.zero]))
    (s.inl_map ..) (s.map_snd ..).symm
    (t.inl_map ..) (t.map_snd ..).symm

end

lemma VMap : IsSES (x.vhom y w.f) (y.vhom z w.g) := by
  have left {X Y : Raw p C} (x : Valid X) (y : Valid Y) (m : X ⟶ Y) :
      x.lr.lift x.GL x.GR ≫ x.lr.map y.lr (x.Lhom y m) (x.Rhom y m) =
        x.Ghom y m ≫ y.lr.lift y.GL y.GR := by
    have l : x.Ghom y m ≫ y.GL = x.GL ≫ x.Lhom y m :=
      NatTrans.ext (funext (x.hom y m).GMap_GL)
    have r : x.Ghom y m ≫ y.GR = x.GR ≫ x.Rhom y m :=
      NatTrans.ext (funext (x.hom y m).GMap_GR)
    rw [BinSum.lift_map,BinSum.comp_lift,l,r]
  have right {X Y : Raw p C} (x : Valid X) (y : Valid Y) (m : X ⟶ Y) :
      x.lr.desc x.LV x.RV ≫ x.vhom y m =
        x.lr.map y.lr (x.Lhom y m) (x.Rhom y m) ≫ y.lr.desc y.LV y.RV := by
    rw [BinSum.map_desc,BinSum.desc_comp,x.LV_vhom,x.RV_vhom]
  exact (x.V_ses x.lr).nine_right (y.V_ses y.lr) (z.V_ses z.lr)
    w.GMap (mapSes x.lr y.lr z.lr w.LMap w.RMap)
    (left x y w.f) (right x y w.f) (left y z w.g) (right y z w.g)

end RawSeq
end


namespace Valid
variable (x y z)

lemma vmap_id' (i : Finset ℝ) :
    (x.vmap x (Tunnel.id C) (𝟙 X)).app i = 𝟙 (x.V.obj i) := by
  let f := x.hom x (𝟙 X)
  let tr : Between.Tri f f f :=
    ⟨(Tunnel.id C).leftUnitorHom,fun _ ↦ by rfl⟩
  let e : x.V.obj i ⟶ x.V.obj i := f.VMap.app i
  have : IsIso e := f.VMap_iso i fun j _ ↦ inferInstanceAs (IsIso (𝟙 (X.obj j)))
  change e = _
  exact (cancel_mono e).mp (tr.VMap i)

lemma vmap_comp' (F : Tunnel C D) (G : Tunnel D D')
    (f : X.post F.base ⟶ Y) (g : Y.post G.base ⟶ Z)
    (a : X.post (F.base ⋙ G.base) ⟶ Z)
    (h : ∀ i, G.base.map (f.app i) ≫ g.app i = a.app i)
    (i : Finset ℝ) :
    G.pip.map ((x.vmap y F f).app i) ≫ (y.vmap z G g).app i =
      (x.vmap z (F.comp G) a).app i := by
  let tr : Between.Tri (show Between x y from ⟨F,f⟩)
      (show Between y z from ⟨G,g⟩) ⟨F.comp G,a⟩ :=
    ⟨𝟙 (F.comp G), fun j ↦ (h j).trans (id_comp _).symm⟩
  exact (tr.VMap i).w.trans (id_comp _)


lemma vmap_nat' {F G : Tunnel C D} (s : F ⟶ G)
    (f : X.post F.base ⟶ Y) (g : X.post G.base ⟶ Y)
    (h : ∀ i, s.base.app (X.obj i) ≫ g.app i = f.app i)
    (i : Finset ℝ) :
    s.pip.app (x.V.obj i) ≫ (x.vmap y G g).app i =
      (x.vmap y F f).app i := by
  let tr : Between.Tri (show Between x y from ⟨F,f⟩)
      (y.hom y (𝟙 Y)) ⟨G,g⟩ := ⟨F.rightUnitorHom ≫ s,by
    intro j
    change f.app j ≫ 𝟙 _ = (𝟙 _ ≫ s.base.app _) ≫ g.app j
    rw [comp_id,id_comp,h]⟩
  have e : (x.vmap y F f).app i ≫ (y.vmap y (Tunnel.id D) (𝟙 Y)).app i =
      (𝟙 _ ≫ s.pip.app _) ≫ (x.vmap y G g).app i :=
    tr.VMap i
  rw [vmap_id',comp_id,id_comp] at e
  exact e.symm

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
