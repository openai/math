module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.LaurentMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ReadG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.GermFace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact

/-!
# Meromorphic for morphisms of frames

Via two filtrations. The inner pole filtration commutes under
morphisms; for the outer cutoff filtration we use expansion for
a short compatibility proof.

This file also gives functoriality on the formal versions of the
meromorphic and Laurent systems.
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
variable {p : Cfg} {C D D' : Type*}
  [Category.{v} C] [Category.{v} D] [Category.{v} D']
  [Abelian C] [Abelian D] [Abelian D']
  {X : Raw p C} {Y : Raw p D} {Z : Raw p D'}
  {x : Valid X} {y : Valid Y} {z : Valid Z}

attribute [local instance_reducible] Valid.highs Valid.cuts
namespace Between
variable (f : Between x y) (s : p.Plays) (c : ℝ)

def highsMap :
    (x.highs s c ⋙ IP.const) ⋙ f.t.ip ⟶ y.highs s c ⋙ IP.const where
  app a := f.hereIP (.high s c a)
  naturality _ _ _ := f.hereIP_square (Frame.Edge.carry (le_refl s) ..)

def gcMap : f.t.ip.obj (x.gc s c) ⟶ y.gc s c :=
  (isColimitOfPreserves f.t.ip (x.gcColimit s c)).map
    (y.gcCocone s c) (f.highsMap s c)

@[reassoc] lemma highGc_Map (a) :
    f.t.ip.map (x.highGc s c a) ≫ f.gcMap s c =
      f.hereIP (.high s c a) ≫ y.highGc s c a :=
  (isColimitOfPreserves f.t.ip (x.gcColimit s c)).ι_map
    (y.gcCocone s c) (f.highsMap s c) a


lemma map_gc_ext {W} {a b : f.t.ip.obj (x.gc s c) ⟶ W}
    (h : ∀ i, f.t.ip.map (x.highGc s c i) ≫ a = f.t.ip.map (x.highGc s c i) ≫ b) :
    a = b :=
  (isColimitOfPreserves f.t.ip (x.gcColimit s c)).hom_ext h

lemma map_g_ext {W} {a b : f.t.ip.obj (x.g.obj s) ⟶ W}
    (h : ∀ i, f.t.ip.map (x.gcIn s i) ≫ a = f.t.ip.map (x.gcIn s i) ≫ b) :
    a = b :=
  (isColimitOfPreserves f.t.ip (x.gColimit s)).hom_ext h

@[reassoc] lemma gcMap_gcL :
    f.gcMap s c ≫ y.gcL s c =
      f.t.ip.map (x.gcL s c) ≫ f.lMap.app s :=
  f.map_gc_ext s c fun _ ↦ by
    rw [highGc_Map_assoc,y.highGc_gcL,← Functor.map_comp_assoc,x.highGc_gcL,f.highL_Map]

def cutsMap : x.cuts s ⋙ f.t.ip ⟶ y.cuts s where
  app := f.gcMap s
  naturality c d u := by
    let e := Aster.canSwitch_same (A := s.val) (B := s.val) rfl u.le
    change f.t.ip.map (x.gcMap le_rfl e) ≫ _ = _ ≫ y.gcMap le_rfl e
    rw [← cancel_mono (y.gcL s d),assoc,gcMap_gcL, ← Functor.map_comp_assoc,
      x.gcMap_gcL_same,assoc,y.gcMap_gcL_same,gcMap_gcL]

def gstep : f.t.ip.obj (x.g.obj s) ⟶ y.g.obj s :=
  (isColimitOfPreserves f.t.ip (x.gColimit s)).map (y.gCocone s) (f.cutsMap s)


@[reassoc] lemma gcIn_gstep :
    f.t.ip.map (x.gcIn s c) ≫ f.gstep s = f.gcMap s c ≫ y.gcIn s c :=
  (isColimitOfPreserves f.t.ip (x.gColimit s)).ι_map (y.gCocone s) (f.cutsMap s) c

@[reassoc] lemma gstep_gl :
    f.gstep s ≫ y.gl.app s = f.t.ip.map (x.gl.app s) ≫ f.lMap.app s :=
  f.map_g_ext s fun _ ↦ by
    rw [gcIn_gstep_assoc,y.gcIn_gl, ← Functor.map_comp_assoc,x.gcIn_gl,f.gcMap_gcL]

def gMap : x.g ⋙ f.t.ip ⟶ y.g where
  app := f.gstep
  naturality s t u := by
    rw [Functor.comp_map, ← cancel_mono (y.gl.app t),assoc,gstep_gl,
      ← Functor.map_comp_assoc,x.gl.naturality,Functor.map_comp_assoc,
      assoc (f.gstep _),y.gl.naturality,gstep_gl_assoc]
    exact _ ≫= f.lMap.naturality u

@[reassoc] lemma gMap_gl :
    f.gMap.app s ≫ y.gl.app s = f.t.ip.map (x.gl.app s) ≫ f.lMap.app s :=
  f.gstep_gl s

@[reassoc] lemma gcIn_Map :
    f.t.ip.map (x.gcIn s c) ≫ f.gMap.app s = f.gcMap s c ≫ y.gcIn s c :=
  f.gcIn_gstep s c

@[reassoc] lemma highG_Map (a) :
    f.t.ip.map (x.highG s c a) ≫ f.gMap.app s =
      f.hereIP (.high s c a) ≫ y.highG s c a := by
  rw [Valid.highG,Functor.map_comp_assoc,gcIn_Map,highGc_Map_assoc,← Valid.highG]


lemma gcMap_iso (h : f.IsoOn s.val.face) : IsIso (f.gcMap s c) :=
  iso_via_colim (isColimitOfPreserves f.t.ip (x.gcColimit s c)) (y.gcColimit s c)
    (f.highsMap s c) (fun i ↦ h.hereIP (.high s c i) rfl) (f.highGc_Map s c)

lemma gMap_iso (h : f.IsoOn s.val.face) : IsIso (f.gMap.app s) :=
  iso_via_colim (isColimitOfPreserves f.t.ip (x.gColimit s)) (y.gColimit s)
    (f.cutsMap s) (fun i ↦ f.gcMap_iso s i h) (f.gcIn_Map s)

lemma Tri.gMap {f : Between x y} {g : Between y z} {j : Between x z}
    (tr : Tri f g j) :
    Arc tr.η.ip (f.gMap.app s) (g.gMap.app s) (j.gMap.app s) := by
  refine (cancel_mono (z.gl.app s)).mp ?_
  exact Arc.post
      (a := x.gl.app s)
      (b := y.gl.app s)
      (c := z.gl.app s)
      (f := f.gMap.app s)
      (g := g.gMap.app s)
      (h := j.gMap.app s)
      (f' := f.lMap.app s)
      (g' := g.lMap.app s)
      (h' := j.lMap.app s)
      (η := tr.η.ip)
      (f.gMap_gl s).symm
      (g.gMap_gl s).symm
      (j.gMap_gl s).symm
      (tr.lMap s)

@[reassoc] lemma gMap_see (I) :
    f.gMap.app s ≫ y.gSee s I =
      f.t.ip.map (x.gSee s I) ≫ f.hereIP (.eye (.step s I)) := by
  refine f.map_g_ext s fun c ↦ f.map_gc_ext s c fun a ↦ ?_
  rw [gcIn_Map_assoc,y.gcIn_see,highGc_Map_assoc,y.highGc_see,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, assoc (x.highGc ..),
    x.gcIn_see,x.highGc_see]
  exact (f.hereIP_square (Frame.Edge.see s c a I)).symm


def GMap : x.G.diagram ⋙ f.t.pip ⟶ y.G.diagram :=
  faceOverIP x.G y.G f.t f.gMap

@[reassoc] lemma GMap_proj (i s h) :
    f.GMap.app i ≫ y.G.proj s h =
      f.t.pip.map (x.G.proj s h) ≫ f.t.ipPIP.up (f.gMap.app s) :=
  faceOverIP_proj x.G y.G f.t f.gMap i s h

lemma GMap_iso (i) (h : f.IsoOn i) : IsIso (f.GMap.app i) :=
  faceOverIP_iso _ _ f.t f.gMap i (fun s e ↦ f.gMap_iso s (e.symm ▸ h))

lemma Tri.GMap {f : Between x y} {g : Between y z} {j : Between x z}
    (tr : Tri f g j) (i) :
    Arc tr.η.pip (f.GMap.app i) (g.GMap.app i) (j.GMap.app i) :=
  faceOverIP_arc x.G y.G z.G _ _ _ f.gMap g.gMap j.gMap tr.η
    tr.gMap i


def LvMap (v) : (x.Lv v).diagram ⋙ f.t.pip ⟶ (y.Lv v).diagram :=
  faceOverIP (x.Lv v) (y.Lv v) f.t (f.lvMap v)

@[reassoc] lemma LvMap_proj (v) (i s h) :
    (f.LvMap v).app i ≫ (y.Lv v).proj s h =
      f.t.pip.map ((x.Lv v).proj s h) ≫ f.t.ipPIP.up ((f.lvMap v).app s) :=
  faceOverIP_proj (x.Lv v) (y.Lv v) f.t (f.lvMap v) i s h

lemma LvMap_iso (v) (i) (h : f.IsoOn i) : IsIso ((f.LvMap v).app i) :=
  faceOverIP_iso _ _ f.t (f.lvMap v) i (fun s e ↦ f.lvMap_iso v s (e.symm ▸ h))

lemma Tri.LvMap {f : Between x y} {g : Between y z} {j : Between x z}
    (tr : Tri f g j) (v) (i) :
    Arc tr.η.pip ((f.LvMap v).app i) ((g.LvMap v).app i) ((j.LvMap v).app i) :=
  faceOverIP_arc (x.Lv v) (y.Lv v) (z.Lv v) _ _ _ (f.lvMap v) (g.lvMap v) (j.lvMap v) tr.η
    (tr.lvMap v) i


def LMap : x.L.diagram ⋙ f.t.pip ⟶ y.L.diagram :=
  faceOverIP x.L y.L f.t f.lMap

@[reassoc] lemma LMap_proj (i s h) :
    f.LMap.app i ≫ y.L.proj s h =
      f.t.pip.map (x.L.proj s h) ≫ f.t.ipPIP.up (f.lMap.app s) :=
  faceOverIP_proj x.L y.L f.t f.lMap i s h

lemma LMap_iso (i) (h : f.IsoOn i) : IsIso (f.LMap.app i) :=
  faceOverIP_iso _ _ f.t f.lMap i (fun s e ↦ f.lMap_iso s (e.symm ▸ h))

lemma Tri.LMap {f : Between x y} {g : Between y z} {j : Between x z}
    (tr : Tri f g j) (i) :
    Arc tr.η.pip (f.LMap.app i) (g.LMap.app i) (j.LMap.app i) :=
  faceOverIP_arc x.L y.L z.L _ _ _ f.lMap g.lMap j.lMap tr.η
    tr.lMap i


section
variable {S U : p.Plays ⥤ IP C} {T V : p.Plays ⥤ IP D}
  (A : FaceLimit (S ⋙ Pro.const)) (B : FaceLimit (T ⋙ Pro.const))
  (A' : FaceLimit (U ⋙ Pro.const)) (B' : FaceLimit (V ⋙ Pro.const))

lemma formal_square (a : S ⟶ U) (b : T ⟶ V) (g : S ⋙ f.t.ip ⟶ T)
    (h : U ⋙ f.t.ip ⟶ V)
    (w : ∀ s, g.app s ≫ b.app s = f.t.ip.map (a.app s) ≫ h.app s)
    (i) :
    (faceOverIP A B f.t g).app i ≫ (formalMap B B' b).app i =
      f.t.pip.map ((formalMap A A' a).app i) ≫ (faceOverIP A' B' f.t h).app i := by
  refine B'.hom_ext fun s _ ↦ ?_
  rw [assoc,formalMap_proj,faceOverIP_proj_assoc,assoc (f.t.pip.map
    ((formalMap A A' a).app i)),faceOverIP_proj, ← Functor.map_comp_assoc,
    formalMap_proj,Functor.map_comp_assoc]
  exact (_ ≫= f.t.ipPIP.up_square (w s).symm).symm
end

@[reassoc] lemma GMap_GL (i) :
    f.GMap.app i ≫ y.GL.app i = f.t.pip.map (x.GL.app i) ≫ f.LMap.app i :=
  f.formal_square x.G y.G x.L y.L x.gl y.gl f.gMap f.lMap f.gMap_gl i


@[reassoc] lemma GMap_GR [fl : Flooring p] (i) :
    f.GMap.app i ≫ y.GR.app i = f.t.pip.map (x.GR.app i) ≫ f.RMap.app i :=
  (x.beamer.nat_read x.G y.beamer y.G f f.gMap.app
    (fun s I ↦ (f.gMap_see s I).symm)
    (f.GMap.app i) (fun s h ↦ (f.GMap_proj i s h).symm)).symm

@[reassoc] lemma LMap_π (i v) :
    f.LMap.app i ≫ (y.LParts.π v).app i =
      f.t.pip.map ((x.LParts.π v).app i) ≫ (f.LvMap v).app i :=
  f.formal_square x.L y.L (x.Lv v) (y.Lv v)
    (x.lParts.π v) (y.lParts.π v) f.lMap (f.lvMap v)
    (fun s ↦ f.lMap_π v s) i

@[reassoc] lemma LvMap_ι (i v) :
    (f.LvMap v).app i ≫ (y.LParts.ι v).app i =
      f.t.pip.map ((x.LParts.ι v).app i) ≫ f.LMap.app i :=
  f.formal_square (x.Lv v) (y.Lv v) x.L y.L
    (x.lParts.ι v) (y.lParts.ι v) (f.lvMap v) f.lMap
    (fun s ↦ (f.ι_lMap v s).symm) i

end Between

variable {Y Z : Raw p C} {y : Valid Y} {z : Valid Z}
namespace Valid
variable (x y)

abbrev ghom (f : X ⟶ Y) : x.g ⟶ y.g := (x.hom y f).gMap

abbrev Ghom (f : X ⟶ Y) : x.G.diagram ⟶ y.G.diagram :=
  (x.hom y f).GMap

lemma Ghom_eq (f : X ⟶ Y) :
    x.Ghom y f = formalMap x.G y.G (x.ghom y f) :=
  faceOverIP_id x.G y.G (x.ghom y f)


abbrev Lvhom (f : X ⟶ Y) (v) : (x.Lv v).diagram ⟶ (y.Lv v).diagram :=
  (x.hom y f).LvMap v

lemma Lvhom_eq (f : X ⟶ Y) (v) :
    x.Lvhom y f v = formalMap (x.Lv v) (y.Lv v) (x.lvhom y f v) :=
  faceOverIP_id (x.Lv v) (y.Lv v) (x.lvhom y f v)


abbrev Lhom (f : X ⟶ Y) : x.L.diagram ⟶ y.L.diagram :=
  (x.hom y f).LMap

lemma Lhom_eq (f : X ⟶ Y) :
    x.Lhom y f = formalMap x.L y.L (x.lhom y f) :=
  faceOverIP_id x.L y.L (x.lhom y f)

end Valid

lemma stars_ses {S T U : p.Plays ⥤ IP C}
    (A : FaceLimit (S ⋙ Pro.const)) (B : FaceLimit (T ⋙ Pro.const))
    (D : FaceLimit (U ⋙ Pro.const))
    (s : StarTests X S) (t : StarTests Y T) (u : StarTests Z U)
    {a : S ⟶ T} {b : T ⟶ U} (h : IsSES a b) :
    IsSES (formalMap A B a) (formalMap B D b) :=
  A.isSES B D (s.post Pro.const).regular (t.post Pro.const).toSubdivision
    (u.post Pro.const).toSubdivision (.of_app fun i ↦ (h.app i).map Pro.const)

namespace RawSeq
variable (w : RawSeq x y z)

lemma gcMap (s c) : IsSES (w.a.gcMap s c) (w.b.gcMap s c) :=
  IsSES.of_isColimit (x.gcColimit s c) (y.gcColimit s c) (z.gcColimit s c)
    (w.a.highsMap s c) (w.b.highsMap s c)
    (fun a ↦ by
      let i : Frame p := .high s c a
      change IsSES ((x.hom y w.f).hereIP i) ((y.hom z w.g).hereIP i)
      rw [x.hom_hereIP,y.hom_hereIP]
      exact (w.exact i).map IP.const)
    (w.a.highGc_Map s c) (w.b.highGc_Map s c)

lemma gMap : IsSES (x.ghom y w.f) (y.ghom z w.g) :=
  .of_app fun s ↦ IsSES.of_isColimit (x.gColimit s) (y.gColimit s) (z.gColimit s)
    (w.a.cutsMap s) (w.b.cutsMap s) (w.gcMap s) (w.a.gcIn_Map s) (w.b.gcIn_Map s)

lemma GMap : IsSES (x.Ghom y w.f) (y.Ghom z w.g) := by
  rw [Valid.Ghom_eq, Valid.Ghom_eq]
  exact stars_ses x.G y.G z.G x.g_tests y.g_tests z.g_tests
    w.gMap


lemma LvMap (v) : IsSES (x.Lvhom y w.f v) (y.Lvhom z w.g v) := by
  rw [Valid.Lvhom_eq, Valid.Lvhom_eq]
  exact stars_ses (x.Lv v) (y.Lv v) (z.Lv v) (x.lv_tests v) (y.lv_tests v) (z.lv_tests v)
    (w.lvMap v)


lemma LMap : IsSES (x.Lhom y w.f) (y.Lhom z w.g) := by
  rw [Valid.Lhom_eq, Valid.Lhom_eq]
  exact stars_ses x.L y.L z.L x.l_tests y.l_tests z.l_tests
    w.lMap

end RawSeq
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
