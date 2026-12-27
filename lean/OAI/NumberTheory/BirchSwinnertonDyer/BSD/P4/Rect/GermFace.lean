module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.GermStars
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StarTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.GermTests

/-!
# Step germ formal faces

* `Valid.k_tests`, `Valid.z_tests` (proofs: GermTests).
* Uppercase `K`, `Z`: formal face limits.
* Maps along links `KMap`, `ZMap`.

Also generic helpers to induce maps on formal faces given star maps
along the tunnels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat P3.Stars

attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v
variable {p : Cfg}
  {C D D' : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} D']
  [Abelian C] [Abelian D] [Abelian D']
  {X : Raw p C} {Y : Raw p D} {W : Raw p D'}
  {x : Valid X} {y : Valid Y} {w : Valid W}
  {s t u : p.Plays} {a b c : ℝ}

/-! ## Functoriality helpers -/

section

variable {S : p.Plays ⥤ PIP C} {S' : p.Plays ⥤ PIP D} {S'' : p.Plays ⥤ PIP D'}
  (F : FaceLimit S) (F' : FaceLimit S') (F'' : FaceLimit S'')
  (T : Tunnel C D) (U : Tunnel D D') (V : Tunnel C D')
  (m : S ⋙ T.pip ⟶ S') (n : S' ⋙ U.pip ⟶ S'') (o : S ⋙ V.pip ⟶ S'')

/-- Extend maps on stars over the tunnel to formal face limits. -/
def faceOver : F.diagram ⋙ T.pip ⟶ F'.diagram :=
  (F.post T.pip).map F' m

@[reassoc]
lemma faceOver_proj (i s h) :
    (faceOver F F' T m).app i ≫ F'.proj s h =
      T.pip.map (F.proj s h) ≫ m.app s :=
  (F.post T.pip).map_app_proj F' m i s h


lemma faceOver_iso (i) (h : ∀ s, s.val.face = i → IsIso (m.app s)) :
    IsIso ((faceOver F F' T m).app i) :=
  (F.post T.pip).map_isIso_face F' m i h

lemma faceOver_arc (η : T.comp U ⟶ V)
    (a : ∀ s, Arc η.pip (m.app s) (n.app s) (o.app s)) (i) :
    Arc η.pip ((faceOver F F' T m).app i) ((faceOver F' F'' U n).app i)
      ((faceOver F F'' V o).app i) := by
  unfold Arc
  refine F''.hom_ext fun s h => ?_
  exact (a s).post
    (a := F.proj s h.ge) (b := F'.proj s h.ge) (c := F''.proj s h.ge)
    (f := (faceOver F F' T m).app i) (g := (faceOver F' F'' U n).app i)
    (h := (faceOver F F'' V o).app i)
    (η := η.pip) (f' := m.app s) (g' := n.app s) (h' := o.app s)
    (faceOver_proj F F' T m i s h.ge).symm
    (faceOver_proj F' F'' U n i s h.ge).symm
    (faceOver_proj F F'' V o i s h.ge).symm

variable {S' : p.Plays ⥤ PIP C} (F' : FaceLimit S')

lemma faceOver_id (m : S ⟶ S') :
    faceOver F F' (Tunnel.id _) m = F.map F' m := by
  apply NatTrans.ext
  funext i
  refine F'.hom_ext fun s h => ?_
  exact (faceOver_proj F F' (Tunnel.id _) m i s h.ge).trans
    (F.map_app_proj F' m i s h.ge).symm

end
section

variable {S : p.Plays ⥤ IP C} {S' : p.Plays ⥤ IP D} {S'' : p.Plays ⥤ IP D'}
  (F : FaceLimit (S ⋙ Pro.const)) (F' : FaceLimit (S' ⋙ Pro.const))
  (F'' : FaceLimit (S'' ⋙ Pro.const))
  (T : Tunnel C D) (U : Tunnel D D') (V : Tunnel C D')
  (m : S ⋙ T.ip ⟶ S') (n : S' ⋙ U.ip ⟶ S'') (o : S ⋙ V.ip ⟶ S'')


def overIP : (S ⋙ Pro.const) ⋙ T.pip ⟶ S' ⋙ Pro.const where
  app s := T.ipPIP.up (m.app s)
  naturality _ _ e := T.ipPIP.up_square (m.naturality e)

/-- Extend maps on IP stars over the tunnel to formal faces. -/
def faceOverIP : F.diagram ⋙ T.pip ⟶ F'.diagram :=
  faceOver F F' T (overIP T m)

@[reassoc]
lemma faceOverIP_proj (i s h) :
    (faceOverIP F F' T m).app i ≫ F'.proj s h =
      T.pip.map (F.proj s h) ≫ T.ipPIP.up (m.app s) :=
  faceOver_proj F F' T (overIP T m) i s h

lemma faceOverIP_iso (i) (h : ∀ s, s.val.face = i → IsIso (m.app s)) :
    IsIso ((faceOverIP F F' T m).app i) := by
  apply faceOver_iso
  intro s e
  have := h s e
  change IsIso (T.ipPIP.up (m.app s))
  infer_instance

lemma faceOverIP_arc (η : T.comp U ⟶ V)
    (a : ∀ s, Arc η.ip (m.app s) (n.app s) (o.app s)) (i) :
    Arc η.pip ((faceOverIP F F' T m).app i) ((faceOverIP F' F'' U n).app i)
      ((faceOverIP F F'' V o).app i) :=
  faceOver_arc F F' F'' T U V (overIP T m) (overIP U n) (overIP V o) η
    (fun s => Tunnel.arc_ipPIP η (a s)) i


variable {S' : p.Plays ⥤ IP C} (F' : FaceLimit (S' ⋙ Pro.const))

lemma faceOverIP_id (m : S ⟶ S') :
    faceOverIP F F' (Tunnel.id _) m =
      F.map F' (Functor.whiskerRight m Pro.const) := by
  have h : overIP (Tunnel.id _) m = Functor.whiskerRight m Pro.const := by
    apply NatTrans.ext
    funext s
    exact Tunnel.id_up_ipPIP (m.app s)
  rw [faceOverIP, h]
  exact faceOver_id F F' (Functor.whiskerRight m Pro.const)

end

/-! ## The formal faces -/

namespace Valid

variable (x)

lemma k_tests : StarTests X x.k := by
  exact x.k_tests_impl

lemma z_tests : StarTests X x.z := by
  exact x.z_tests_impl

def K : FaceLimit x.k :=
  FaceLimit.chosen p.stage.domain x.k_tests.toSubdivision

def Z : FaceLimit (x.z ⋙ Pro.const) :=
  FaceLimit.chosen p.stage.domain (x.z_tests.post Pro.const).toSubdivision

end Valid

namespace Between

variable (f : Between x y)

def KMap : x.K.diagram ⋙ f.t.pip ⟶ y.K.diagram :=
  faceOver x.K y.K f.t f.kMap

@[reassoc]
lemma KMap_proj (i s h) :
    f.KMap.app i ≫ y.K.proj s h =
      f.t.pip.map (x.K.proj s h) ≫ f.kMap.app s :=
  faceOver_proj x.K y.K f.t f.kMap i s h

lemma KMap_iso (i) (h : f.IsoOn i) : IsIso (f.KMap.app i) :=
  faceOver_iso x.K y.K f.t f.kMap i (fun s e => f.kMap_iso s (e.symm ▸ h))

def ZMap : x.Z.diagram ⋙ f.t.pip ⟶ y.Z.diagram :=
  faceOverIP x.Z y.Z f.t f.zMap


@[reassoc]
lemma ZMap_proj (i s h) :
    f.ZMap.app i ≫ y.Z.proj s h =
      f.t.pip.map (x.Z.proj s h) ≫ f.t.ipPIP.up (f.zMap.app s) :=
  faceOverIP_proj x.Z y.Z f.t f.zMap i s h

variable {f} {g : Between y w} {j : Between x w}

lemma Tri.KMap (r : Tri f g j) (i) :
    Arc r.η.pip (f.KMap.app i) (g.KMap.app i) (j.KMap.app i) :=
  faceOver_arc x.K y.K w.K _ _ _ f.kMap g.kMap j.kMap r.η r.kMap i

lemma Tri.ZMap (r : Tri f g j) (i) :
    Arc r.η.pip (f.ZMap.app i) (g.ZMap.app i) (j.ZMap.app i) :=
  faceOverIP_arc x.Z y.Z w.Z _ _ _ f.zMap g.zMap j.zMap r.η r.zMap i

end Between

variable {Y W : Raw p C} {y : Valid Y} {w : Valid W}

namespace Valid

variable (x y)

abbrev Khom (f : X ⟶ Y) : x.K.diagram ⟶ y.K.diagram :=
  (x.hom y f).KMap

abbrev Zhom (f : X ⟶ Y) : x.Z.diagram ⟶ y.Z.diagram :=
  (x.hom y f).ZMap

lemma Khom_eq (f : X ⟶ Y) :
    x.Khom y f = x.K.map y.K (x.khom y f) :=
  faceOver_id x.K y.K (x.khom y f)

lemma Zhom_eq (f : X ⟶ Y) :
    x.Zhom y f = x.Z.map y.Z (Functor.whiskerRight (x.zhom y f) Pro.const) :=
  faceOverIP_id x.Z y.Z (x.zhom y f)


@[reassoc]
lemma Khom_proj (f : X ⟶ Y) (i s h) :
    (x.Khom y f).app i ≫ y.K.proj s h =
      x.K.proj s h ≫ (x.khom y f).app s :=
  (x.hom y f).KMap_proj ..

@[reassoc]
lemma Zhom_proj (f : X ⟶ Y) (i s h) :
    (x.Zhom y f).app i ≫ y.Z.proj s h =
      x.Z.proj s h ≫ Pro.const.map ((x.zhom y f).app s) := by
  rw [Zhom_eq]
  exact x.Z.map_app_proj y.Z (Functor.whiskerRight (x.zhom y f) Pro.const) i s h

end Valid

lemma RawSeq.KMap (r : RawSeq x y w) : IsSES (x.Khom y r.f) (y.Khom w r.g) := by
  rw [Valid.Khom_eq, Valid.Khom_eq]
  exact x.K.isSES y.K w.K x.k_tests.regular y.k_tests.toSubdivision
    w.k_tests.toSubdivision r.kMap

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
