module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StarTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Meromorphic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StarBoundsImpl

/-!
# Star tests and formal faces

The tests transfer to the meromorphic and Laurent systems in
ind-pro, and to finite slabs of step systems at a fixed root.

Here is where the finite rates and common cube stages are essential:
the step and Laurent tests must hold on the nose at *any* fixed
slab/band, even with no rate specified.

See `StarBoundsImpl` (also `SpotBounds`, `StripBounds`).
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Wide SharedCat Filter
universe v
variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} {r : Rate p}
namespace Valid
variable (x : Valid X) {s t u : p.Plays}


theorem slice_tests (q : Spot p) (I : Slab) :
    StarTests X (x.sight.slice q I) := by
  exact x.slice_tests_impl q I

theorem g_tests : StarTests X x.g := by
  exact x.g_tests_impl

theorem lv_tests (v) : StarTests X (x.lv v) := by
  exact x.lv_tests_impl v

theorem l_tests : StarTests X x.l := by
  exact x.l_tests_impl

end Valid

variable {S : p.Plays ⥤ IP C}

/-- Formal stars of an ind-pro system meeting the tests.
Projective equations with arbitrary targets can be tested after
projection to the same face; see `FaceLimit`. -/
def StarTests.formal (h : StarTests X S) :
    FaceLimit (S ⋙ Pro.const) :=
  FaceLimit.chosen p.stage.domain (h.post Pro.const).toSubdivision

variable (x : Valid X)

namespace Valid

def G := x.g_tests.formal
def Lv (v) := (x.lv_tests v).formal
def L := x.l_tests.formal

def GL : x.G.diagram ⟶ x.L.diagram :=
  x.G.map x.L (Functor.whiskerRight x.gl Pro.const)


end Valid

variable {T U : p.Plays ⥤ IP C} (F : FaceLimit (S ⋙ Pro.const))
    (H : FaceLimit (T ⋙ Pro.const)) (K : FaceLimit (U ⋙ Pro.const))

def formalMap (m : S ⟶ T) :=
  F.map H (Functor.whiskerRight m Pro.const)

@[reassoc]
lemma formalMap_proj (m : S ⟶ T) (s i h) :
    (formalMap F H m).app s ≫ H.proj i h = F.proj i h ≫ Pro.const.map (m.app i) :=
  F.map_app_proj ..

lemma formalMap_id : formalMap F F (𝟙 _) = 𝟙 _ := by
  ext s : 2
  refine F.hom_ext fun i _ ↦ ?_
  erw [formalMap_proj,NatTrans.id_app,NatTrans.id_app,
    Pro.const.map_id, Category.comp_id,Category.id_comp]

@[reassoc]
lemma formalMap_comp (m : S ⟶ T) (n : T ⟶ U) :
    formalMap F H m ≫ formalMap H K n = formalMap F K (m ≫ n) := by
  ext s : 2
  refine K.hom_ext fun i _ ↦ ?_
  rw [NatTrans.comp_app,Category.assoc,formalMap_proj,formalMap_proj,formalMap_proj_assoc,
    NatTrans.comp_app,Pro.const.map_comp]

lemma formalMap_zero : formalMap F H 0 = 0 := by
  ext s : 2
  refine H.hom_ext fun i _ ↦ ?_
  rw [formalMap_proj]
  simp

lemma formalMap_app_mono (m : S ⟶ T) (s)
    (h : ∀ i, i.val.face = s → Mono (m.app i)) :
    Mono ((formalMap F H m).app s) :=
  ⟨fun _ _ e ↦ F.hom_ext fun i eqn ↦ by
    have := h i eqn
    rw [← cancel_mono (Pro.const.map (m.app i)),Category.assoc,
      Category.assoc,← formalMap_proj F H]
    simp only [← Category.assoc, e]⟩


/-- Finite direct sums on formal faces. -/
def formalParts {I : Type} [Finite I] {Y : I → p.Plays ⥤ IP C}
    (B : ∀ i, FaceLimit (Y i ⋙ Pro.const)) (P : Parts Y S) :
    Parts (fun i ↦ (B i).diagram) F.diagram :=
  Parts.ofMono
    (fun i ↦ formalMap (B i) F (P.ι i))
    (fun i ↦ formalMap F (B i) (P.π i))
    (fun i ↦ by rw [formalMap_comp,P.ι_π,formalMap_id])
    (fun e ↦ by rw [formalMap_comp,P.ι_π_ne e,formalMap_zero])
    Parts.Sparse.finite
    (fun f g h ↦ by
      ext s : 2
      refine F.hom_ext fun i _ ↦ ?_
      apply (P.map ((evaluation _ _).obj i ⋙ Pro.const)).π_ext
      intro j
      change (_ ≫ F.proj i _) ≫ Pro.const.map ((P.π j).app i) = _
      have e := NatTrans.congr_app (h j) s
      rw [NatTrans.comp_app,NatTrans.comp_app] at e
      rw [Category.assoc,← formalMap_proj F (B j),← Category.assoc,e,
        Category.assoc,formalMap_proj,← Category.assoc]
      rfl)


def formalProj {s} (i) (h : s ⊆ i.val.face) :
    F.diagram.obj s ⟶ Pro.const.obj (S.obj i) :=
  F.proj i h

namespace Valid

def LParts : Parts (fun v ↦ (x.Lv v).diagram) x.L.diagram :=
  formalParts x.L x.Lv x.lParts

def GLv (v) : x.G.diagram ⟶ (x.Lv v).diagram :=
  formalMap x.G (x.Lv v) (x.glv v)

lemma GLv_eq (v) : x.GLv v = x.GL ≫ x.LParts.π v :=
  (formalMap_comp x.G x.L (x.Lv v) x.gl (x.lParts.π v)).symm

@[reassoc] lemma GL_proj (s i h) :
    x.GL.app s ≫ x.L.proj i h =
      x.G.proj i h ≫ Pro.const.map (x.gl.app i) :=
  formalMap_proj ..

@[reassoc] lemma GLv_proj (v s i h) :
    (x.GLv v).app s ≫ (x.Lv v).proj i h =
      x.G.proj i h ≫ Pro.const.map ((x.glv v).app i) :=
  formalMap_proj ..

instance GL_mono_app (s) : Mono (x.GL.app s) :=
  formalMap_app_mono _ _ _ _ fun _ _ ↦ x.gl_app_mono _

instance GLv_mono_app (v s) : Mono ((x.GLv v).app s) :=
  formalMap_app_mono _ _ _ _ fun _ _ ↦ x.glv_app_mono v _

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
