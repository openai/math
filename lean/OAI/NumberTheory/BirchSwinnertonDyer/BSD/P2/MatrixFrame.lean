module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatrixMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.IsProjectiveFrame.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarWide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rule
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Window

/-!
# From a scalar frame to matrix sheaves

The scalar core provides wide diagrams ("point" and "family").
A frame hypothesis says each such diagram is a projective frame
for the zero margins, so gives a matrix sheaf `mat` (`fmat`).
The atlas is only chosen at the level of these sheaves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P2
open Log SharedCat

variable {A I : Type} {P S R : Type*} [Ring R]
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
variable [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
variable [Controls P] [Controls S]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable (W : ScalarCore (WideLayout A S hr) L M)

section Wide

variable [Finite I]

/-- Given an axis window, a wide twist inflates to a scalar point. -/
theorem Twist.Wide.on (B : AxBlock A I) {D : Twist I P S} (h : D.Wide)
    (hr : 0 ≤ mass r) :
    (WideLayout A S hr).On B.s (D.inflate r B.k) :=
  let e := Twist.live_inflate_subset r B.k D
  ⟨⟨(Set.finite_range B.k).subset e, h.inflate _ hr⟩, e.trans B.range_subset⟩

@[instance_reducible]
def AxBlock.wideWindow (B : AxBlock A I) (hr : 0 ≤ mass r) :
    WideTwist P S (0 : I → ℝ) ⥤ (WideLayout A S hr).At B.s :=
  @Monotone.functor _ _ _ _ (fun D => ⟨_, Twist.Wide.on B D.property hr⟩)
    (fun _ _ h => Twist.inflate_mono r B.k h)

/-- Scalar wide diagram for one axis window. -/
@[instance_reducible]
def ScalarCore.wide (B : AxBlock A I) :
    WideTwist P S (0 : I → ℝ) ⥤ RawOver (M B.s) :=
  B.wideWindow hr ⋙ W.localDiagram B.s

theorem ScalarCore.wide_obj (B : AxBlock A I) (D) :
    (W.wide B).obj D = W.here (Twist.Wide.on B D.property hr) := rfl

theorem ScalarCore.wide_map (B : AxBlock A I) {D E} (f : D ⟶ E) :
    (W.wide B).map f =
      W.hereMap (Twist.Wide.on B D.property hr) (Twist.Wide.on B E.property hr)
        (Twist.inflate_mono r B.k f.le) := rfl

variable [ControlsMass P] [ControlsMass S] [ControlsFlip S]
variable {ι : Type} (b : Budget ι)

/-- Given family windows, a wide twist gives a fitting family for the
scalar system. -/
theorem Twist.Wide.window (B : ι → AxBlock A I)
    {D : Twist I (Ctrl b.u P) (Ctrl b.u S)} (h : D.Wide)
    (hr : 0 ≤ mass r) :
    (WideLayout A S hr).Fits b (fun i => (B i).s)
      (fun i => (D.eval i).inflate r (B i).k) :=
  (Twist.Wide.fits_wide (b := b) (fun i => (B i).k) hr h).enlarge (fun i => (B i).range_subset)

@[instance_reducible]
def AxBlock.fwideWindow (B : ι → AxBlock A I) (hr : 0 ≤ mass r) :
    WideTwist (Ctrl b.u P) (Ctrl b.u S) (0 : I → Ctrl b.u ℝ) ⥤
      (WideLayout A S hr).Window b (fun i => (B i).s) :=
  @Monotone.functor _ _ _ _ (fun D => ⟨_, Twist.Wide.window b B D.property hr⟩)
    (fun _ _ h i => Twist.inflate_mono r (B i).k (Twist.le_iff_eval.mp h i))

/-- Scalar wide diagram for family windows. -/
@[instance_reducible]
def ScalarCore.fwide (B : ι → AxBlock A I) :
    WideTwist (Ctrl b.u P) (Ctrl b.u S) (0 : I → Ctrl b.u ℝ) ⥤
      VP L b (fun i => M (B i).s) :=
  AxBlock.fwideWindow b B hr ⋙ W.diagram b (fun i => (B i).s)

theorem ScalarCore.fwide_obj (B : ι → AxBlock A I) (D) :
    (W.fwide b B).obj D = W.obj (Twist.Wide.window b B D.property hr) := rfl

theorem ScalarCore.fwide_map (B : ι → AxBlock A I) {D E} (f : D ⟶ E) :
    (W.fwide b B).map f =
      W.map (Twist.Wide.window b B D.property hr) (Twist.Wide.window b B E.property hr)
        (fun i => Twist.inflate_mono r (B i).k (Twist.le_iff_eval.mp f.le i)) := rfl

end Wide

namespace ScalarCore

variable [IsOrderedAddMonoid P] [Apart P]
variable [ControlsMass P] [ControlsMass S] [ControlsFlip S]

/-- Minimal frame property needed for matrix sheaves. -/
class Framed : Prop where
  point : ∀ {I : Type} [Finite I] (B : AxBlock A I),
    IsProjectiveFrame 0 0 ⊥ (W.wide B)
  family : ∀ {I ι : Type} [Finite I] (b : Budget ι) (B : ι → AxBlock A I),
    IsProjectiveFrame 0 0 ⊥ (W.fwide b B)

section Good

variable [Edges S] [Triangles S] [GuardSite P S]
variable [∀ {ι : Type} (u : ι → ℝ), Edges (Ctrl u S)]
variable [∀ {ι : Type} (u : ι → ℝ), Triangles (Ctrl u S)]
variable [∀ {ι : Type} (u : ι → ℝ), GuardSite (Ctrl u P) (Ctrl u S)]

/-- Frame property, including the full propagation rule. -/
class GoodFrame : Prop where
  point : ∀ {I : Type} [Finite I] (B : AxBlock A I),
    IsProjectiveFrame 0 0 FrameRule (W.wide B)
  family : ∀ {I ι : Type} [Finite I] (b : Budget ι) (B : ι → AxBlock A I),
    IsProjectiveFrame 0 0 FrameRule (W.fwide b B)

variable [W.GoodFrame]

theorem isProjectiveFrame [Finite I] (B : AxBlock A I) :
    IsProjectiveFrame 0 0 FrameRule (W.wide B) :=
  GoodFrame.point (W := W) B

theorem fisProjectiveFrame [Finite I] {ι : Type} (b : Budget ι) (B : ι → AxBlock A I) :
    IsProjectiveFrame 0 0 FrameRule (W.fwide b B) :=
  GoodFrame.family (W := W) b B

instance (priority := low) : W.Framed where
  point B :=
    let ⟨R,h,k⟩ := W.isProjectiveFrame B
    ⟨R, h.weaken_rules (fun _ _ _ hh => False.elim hh), k⟩
  family b B :=
    let ⟨R,h,k⟩ := W.fisProjectiveFrame b B
    ⟨R, h.weaken_rules (fun _ _ _ hh => False.elim hh), k⟩

end Good


variable [Finite I]

theorem isProjectiveFrame_min [W.Framed] (B : AxBlock A I) :
    IsProjectiveFrame 0 0 ⊥ (W.wide B) :=
  Framed.point (W := W) B

theorem fisProjectiveFrame_min [W.Framed] {ι : Type} (b : Budget ι) (B : ι → AxBlock A I) :
    IsProjectiveFrame 0 0 ⊥ (W.fwide b B) :=
  Framed.family (W := W) b B

variable [AtlasOf P]

section Point

variable (B : AxBlock A I)

/-- The point matrix sheaf. -/
@[instance_reducible]
def mat : Sh I (Twist I P S) (Obj (RawOver (M B.s))) :=
  (atlas P).matrix 0 (W.wide B)

variable [SeamSite S]

section

variable [W.Framed]

theorem isSheaf : ((atlas P).rays I S).IsSheaf (W.mat B) :=
  (W.isProjectiveFrame_min B).isSheaf_matrix (atlas P)

/-- On wide twists the sections recover the original diagram. -/
@[instance_reducible]
def wideΓ :
    includePred (Twist.WideWith 0) ⋙ Γ (W.mat B) ≅ W.wide B ⋙ reps _ :=
  (W.isProjectiveFrame_min B).wideMatrix (atlas P)

variable {D E : Twist I P S}

/-- Wide sections at a twist. -/
@[instance_reducible]
def wideIso (h : D.Wide) :
    (Γ (W.mat B)).obj D ≅ (reps _).obj ((W.wide B).obj ⟨D,h⟩) :=
  (W.wideΓ B).app ⟨D,h⟩

@[reassoc]
theorem wideIso_naturality (h : D.Wide) (k : E.Wide) (i : D ≤ E) :
    (Γ (W.mat B)).map (homOfLE i) ≫ (W.wideIso B k).hom =
      (W.wideIso B h).hom ≫ (reps _).map
        ((W.wide B).map (homOfLE (show (⟨D,h⟩ : WideTwist _ _ 0) ≤ ⟨E,k⟩ from i))) :=
  (W.wideΓ B).hom.naturality (homOfLE (show (⟨D,h⟩ : WideTwist _ _ 0) ≤ ⟨E,k⟩ from i))

variable [LinearOrder I]

theorem isPMat : IsPMat ((atlas P).rays I S) (W.mat B) :=
  (W.isProjectiveFrame_min B).isPMat_matrix (atlas P)

theorem frame_min : IsFrame 0 0 ⊥ (RΓ (W.mat B)) :=
  (W.isProjectiveFrame_min B).frame_matrix (atlas P)

theorem conc (h : D.Wide) : Concentrated (W.mat B) D :=
  (W.frame_min B).toInertia.concentrated h

end

variable [LinearOrder I]
variable [Edges S] [Triangles S] [GuardSite P S]
variable [∀ {ι : Type} (u : ι → ℝ), Edges (Ctrl u S)]
variable [∀ {ι : Type} (u : ι → ℝ), Triangles (Ctrl u S)]
variable [∀ {ι : Type} (u : ι → ℝ), GuardSite (Ctrl u P) (Ctrl u S)]

theorem frame [W.GoodFrame] : IsFrame 0 0 FrameRule (RΓ (W.mat B)) :=
  (W.isProjectiveFrame B).frame_matrix (atlas P)

end Point


section Family

variable [ControlsAtlas P]
variable {ι : Type} (b : Budget ι)
variable (B : ι → AxBlock A I)

/-- The family matrix sheaf. -/
@[instance_reducible]
def fmat : Sh I (Twist I (Ctrl b.u P) (Ctrl b.u S)) (Obj (VP L b (fun i => M (B i).s))) :=
  (atlas (Ctrl b.u P)).matrix 0 (W.fwide b B)

variable [SeamSite (Ctrl b.u S)]

section

variable [W.Framed]

theorem fisSheaf : ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S)).IsSheaf (W.fmat b B) :=
  (W.fisProjectiveFrame_min b B).isSheaf_matrix (atlas (Ctrl b.u P))

/-- On wide twists the sections recover the original diagram. -/
@[instance_reducible]
def fwideΓ :
    includePred (Twist.WideWith 0) ⋙ Γ (W.fmat b B) ≅ W.fwide b B ⋙ reps _ :=
  (W.fisProjectiveFrame_min b B).wideMatrix (atlas (Ctrl b.u P))

variable {D E : Twist I (Ctrl b.u P) (Ctrl b.u S)}

/-- Wide sections at a twist. -/
@[instance_reducible]
def fwideIso (h : D.Wide) :
    (Γ (W.fmat b B)).obj D ≅ (reps _).obj ((W.fwide b B).obj ⟨D,h⟩) :=
  (W.fwideΓ b B).app ⟨D,h⟩

@[reassoc]
theorem fwideIso_naturality (h : D.Wide) (k : E.Wide) (i : D ≤ E) :
    (Γ (W.fmat b B)).map (homOfLE i) ≫ (W.fwideIso b B k).hom =
      (W.fwideIso b B h).hom ≫ (reps _).map
        ((W.fwide b B).map (homOfLE (show (⟨D,h⟩ : WideTwist _ _ 0) ≤ ⟨E,k⟩ from i))) :=
  (W.fwideΓ b B).hom.naturality (homOfLE (show (⟨D,h⟩ : WideTwist _ _ 0) ≤ ⟨E,k⟩ from i))

variable [LinearOrder I]

theorem fisPMat : IsPMat ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S)) (W.fmat b B) :=
  (W.fisProjectiveFrame_min b B).isPMat_matrix (atlas (Ctrl b.u P))

theorem fframe_min : IsFrame 0 0 ⊥ (RΓ (W.fmat b B)) :=
  (W.fisProjectiveFrame_min b B).frame_matrix (atlas (Ctrl b.u P))

theorem fconc (h : D.Wide) : Concentrated (W.fmat b B) D :=
  (W.fframe_min b B).toInertia.concentrated h

end

variable [LinearOrder I]
variable [Edges S] [Triangles S] [GuardSite P S]
variable [∀ {ι : Type} (u : ι → ℝ), Edges (Ctrl u S)]
variable [∀ {ι : Type} (u : ι → ℝ), Triangles (Ctrl u S)]
variable [∀ {ι : Type} (u : ι → ℝ), GuardSite (Ctrl u P) (Ctrl u S)]

theorem fframe [W.GoodFrame] : IsFrame 0 0 FrameRule (RΓ (W.fmat b B)) :=
  (W.fisProjectiveFrame b B).frame_matrix (atlas (Ctrl b.u P))

end Family

end ScalarCore

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
