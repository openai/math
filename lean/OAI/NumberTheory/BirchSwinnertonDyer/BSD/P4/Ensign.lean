module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Brush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.API

/-!
# Marked comparison through the bundle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Canvas

open SharedCat Rect

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Paint

variable {C : Type*} [Category* C] [Abelian C]
    {p : Cfg} [fl : Flooring p] {M : Type} [Finite M] {s : Set ℝ} (X : Paint p M s C)

/-- The unaugmented port cohomology. -/
@[instance_reducible]
def output (n : ℤ) := (X.sketch.marked s).K.homology n

def sign (m : M) : X.sketch.base ⟶ X.output 1 :=
  X.sketch.slot m ≫ (X.sketch.marked s).paint

lemma sign_lower (m : M) :
    X.sign m ≫ (X.sketch.marked s).K.lowerι 1 = X.sketch.markLift s m := by
  erw [sign, Category.assoc, Marked.paint_lower, Sketch.slot_col]

end Paint
end BSD.P4.Canvas

namespace BSD.P4.Basin
open scoped BSD.P4.Rect.TopWeight

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

open Canvas _root_.HomologicalComplex HomologicalComplex

variable {M : Type} [Finite M] (W : Swatch p M) (m : M)

def waveSew (q : ℤ) :
    (B.bundle J y).cone.homology q ≅ (B.cloth J y).homology q :=
  asIso (homologyMap ((B.stitching J p).line y).sew q)

@[reassoc] lemma waveSew_nat (f : Y ⟶ Z) (q) :
    homologyMap (B.bundleMap J y z f).map q ≫ (B.waveSew J z q).hom =
      (B.waveSew J y q).hom ≫ homologyMap (B.clothMap J y z f) q := by
  unfold waveSew
  rw [asIso_hom, asIso_hom, ← homologyMap_comp, ← homologyMap_comp,
    Stitch.sew_nat _ _ ((B.stitching J p).map y z f)]

local instance : (B.cloth J y).IsStrictlyGE 1 :=
  (CochainComplex.isStrictlyGE_iff ..).mpr fun n hn =>
    FaceBig.below _ _ n (by omega)

def note (n) :
    (B.cloth J y).homology 1 ⟶ (B.fabric J y).obj {B.axis n} :=
  (B.cloth J y).lowerι 1 ≫ B.seamPoint J y n

lemma note_ext {A} (f g : A ⟶ (B.cloth J y).homology 1)
    (h : ∀ n, f ≫ B.note J y n = g ≫ B.note J y n) : f = g := by
  rw [← cancel_mono ((B.cloth J y).lowerι 1)]
  refine FaceBig.ν_ext _ _ (fun i hi => ?_)
  obtain ⟨n,rfl⟩ := hi
  rw [assoc, assoc]
  exact h n

@[reassoc] lemma note_nat (f : Y ⟶ Z) (n) :
    homologyMap (B.clothMap J y z f) 1 ≫ B.note J z n =
      B.note J y n ≫ (B.fabricMap J y z f).app {B.axis n} := by
  rw [note, CochainComplex.map_lowerι_assoc, note, assoc]
  exact congrArg (_ ≫ ·) (FaceBig.map_ν ..)

@[reassoc] lemma note_wave (f : Y ⟶ Z) (n) :
    homologyMap (B.bundleMap J y z f).map 1 ≫ (B.waveSew J z 1).hom ≫ B.note J z n =
      (B.waveSew J y 1).hom ≫ B.note J y n ≫ (B.fabricMap J y z f).app {B.axis n} := by
  rw [waveSew_nat_assoc, note_nat]

def sounding (q : ℤ) :
    (B.bundle J W.main).cone.homology q ≅ (B.seaPaint J W).output q :=
  B.waveSew J W.main q

local notation "λ₀" => W.mark m
local notation "X₀" => B.seaPaint J W
local notation "e₀" => W.extra m

def Signed (x : Pro.const.obj (B.wickLamp J) ⟶ (B.bundle J W.main).cone.homology 1) : Prop :=
  x ≫ homologyMap (B.bundleMap J W.main e₀ (λ₀).ι).map 1 =
    (B.leaf J λ₀ e₀).cl


omit [Finite M] in
lemma note_leaf (n) :
    (B.leaf J λ₀ e₀).cl ≫ (B.waveSew J e₀ 1).hom ≫ B.note J e₀ n =
      B.signet J W m n ≫ (B.fabricMap J W.main e₀ (λ₀).ι).app {B.axis n} := by
  rw [Trine.Leaf.cl, waveSew, asIso_hom, ← assoc, CochainComplex.classOf_map,
    note, CochainComplex.classOf_lowerι_assoc, assoc]
  exact B.signet_sew ..


def soundingMark : Pro.const.obj (B.wickLamp J) ⟶ (B.cloth J W.main).homology 1 :=
  B.seaWax J W ≫ (X₀).sign m

lemma soundingMark_note (n) : B.soundingMark J W m ≫ B.note J W.main n = B.signet J W m n := by
  rw [soundingMark, note, signet, assoc]
  refine congrArg (_ ≫ ·) ((assoc ..).symm.trans ?_)
  exact ((X₀).sign_lower m =≫ _).trans
    ((X₀).sketch.markLift_ν (Set.range B.axis) m _ (Set.mem_range_self n))

theorem sounding_signed
    (x : Pro.const.obj (B.wickLamp J) ⟶ (B.bundle J W.main).cone.homology 1)
    (hx : B.Signed J W m x) :
    x ≫ (B.sounding J W 1).hom = B.seaWax J W ≫ (X₀).sign m := by
  change x ≫ (B.waveSew J W.main 1).hom = B.soundingMark J W m
  apply B.note_ext
  intro n
  have := B.signet_mono J W m n
  unfold Signed at hx
  rw [soundingMark_note, ← cancel_mono ((B.fabricMap J W.main e₀ (λ₀).ι).app _),
    assoc, assoc, ← note_wave, ← assoc, hx, note_leaf]

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
