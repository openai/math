module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Shift
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ProjectiveBundle

/-!
# Specialization across a proper arc
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open Function

variable {A K L : Type} [CommRing A] [Field K] [Field L]

/-- A rim: two fibres in one proper family. -/
structure Rim (s : A →+* K) (t : A →+* L)
    (X : Over (spec K)) (Y : Over (spec L)) where
  P : Over (spec A)
  proper : Proper P.hom
  x : Change s P X
  y : Change t P Y

variable {s : A →+* K} {t : A →+* L}
    {X X' : Over (spec K)} {Y Y' : Over (spec L)}

namespace Rim

def apex (s : A →+* K) (t : A →+* L) : Rim s t (apex K) (apex L) :=
  ⟨HTheory.apex A, Proper.of_isIso (𝟙 _), Change.apex _,Change.apex _⟩

variable (a : Rim s t X Y) (b : Rim s t X' Y')

def box : Rim s t (Box X X') (Box Y Y') :=
  ⟨Box _ _, ((b.proper.base (boxSq a.P b.P).flip).comp a.proper),
    a.x.box b.x, a.y.box b.y⟩

structure Good (d : ℕ) : Prop where
  left : SPD X d
  right : SPD Y d
  window : Nonempty (Window a.P d)

abbrev Vx (V : QC a.P.left) := (QC.pull a.x.top).obj V
abbrev Vy (V : QC a.P.left) := (QC.pull a.y.top).obj V

structure Lifts (V : QC Y.left) (r : ℕ) where
  W : QC a.P.left
  rank : W.HasRank r
  iso : a.Vy W ≅ V

end Rim


variable [Concrete] {ℓ : ℕ} [Fact ℓ.Prime]

structure Arch (s : A →+* K) (t : A →+* L) (w : Mu.Wheel (spec L) ℓ) where
  z : Mu.Wheel (spec A) ℓ
  pull : z.pull (sp t) = w
  ws : PreservesWindows s
  wt : PreservesWindows t
  full {P : Over (spec A)} (h : Proper P.hom) {X} (x : Change s P X) (i) :
    Bijective (RAdic.pull etale ℓ x.top i)

namespace Arch

section

variable {R : Type} [Field R] {U V : GAlg R}
    (f : U.Hom V) (h : ∀ i, Bijective (f i))

def flip : V.Hom U where
  f i := (LinearEquiv.ofBijective _ (h i)).symm.toLinearMap
  map_one := (LinearEquiv.symm_apply_eq _).mpr f.map_one.symm
  map_cup {i j k} e x y := by
    apply (LinearEquiv.symm_apply_eq _).mpr
    change _ = f.f k _
    rw [f.map_cup]
    exact congrArg₂ (V.cup e · ·) ((LinearEquiv.ofBijective _ (h i)).apply_symm_apply _).symm
      ((LinearEquiv.ofBijective _ (h j)).apply_symm_apply _).symm

end


variable {w : Mu.Wheel (spec L) ℓ} (g : Arch s t w)
  (a : Rim s t X Y) (b : Rim s t X' Y')

abbrev theoryLeft := theory (g.z.pull (sp s))

def reach : GAlg.Semi (.id ℚ_[ℓ]) (g.theoryLeft.H X) ((theory w).H Y) :=
  .of ((RAdic.pull etale ℓ a.y.top).comp (flip _ (g.full a.proper a.x)))

lemma eq (i u) :
    g.reach a i (RAdic.pull etale ℓ a.x.top i u) =
      RAdic.pull etale ℓ a.y.top i u :=
  congrArg (RAdic.pull etale ℓ a.y.top i)
    ((LinearEquiv.ofBijective _ (g.full a.proper a.x i)).symm_apply_apply _)

lemma natural (p : b.P.left ⟶ a.P.left)
    {f : X'.left ⟶ X.left} {h : Y'.left ⟶ Y.left}
    (ef : f ≫ a.x.top = b.x.top ≫ p)
    (eh : h ≫ a.y.top = b.y.top ≫ p) (i u) :
    RAdic.pull etale ℓ h i (g.reach a i u) =
      g.reach b i (RAdic.pull etale ℓ f i u) := by
  obtain ⟨x,rfl⟩ := (g.full a.proper a.x i).2 u
  rw [g.eq a i x, ← real_square ef i x,g.eq]
  exact (real_square eh i x).symm


lemma square (p : b.P.left ⟶ a.P.left)
    {f : X' ⟶ X} {h : Y' ⟶ Y}
    (ef : f.left ≫ a.x.top = b.x.top ≫ p)
    (eh : h.left ≫ a.y.top = b.y.top ≫ p) :
    (g.reach a).Square (g.reach b)
      (g.theoryLeft.pull f) ((theory w).pull h) :=
  fun i u => (g.natural a b p ef eh i u).symm

lemma c (l : Pic a.P.left) :
    g.reach a _ (g.theoryLeft.c X (Pic.pull a.x.top l)) =
      (theory w).c Y (Pic.pull a.y.top l) := by
  have x := real_pic g.z a.x a.proper l
  have y := real_pic g.z a.y a.proper l
  rw [g.pull] at y
  exact (congrArg (g.reach a 2) x.symm).trans ((g.eq ..).trans y)

variable [ProjectiveFacts K]
  (hl : g.theoryLeft.Numerical) (hr : (theory w).Numerical)
include hl hr

lemma integral {d} (ha : a.Good d) :
    ScaleIntegral g.theoryLeft (theory w) (g.reach a) d 1 := by
  obtain ⟨p⟩ := ha.window
  obtain ⟨m,lm,x⟩ := p.change a.x
  obtain ⟨n,ln,y⟩ := p.change a.y
  obtain ⟨e,he⟩ := x g.ws
  obtain ⟨j,hj⟩ := y g.wt
  rw [← one_pow d]
  refine ScaleIntegral.of_front hl hr ha.left ha.right
    (p := m.front) (p' := n.front) (e.symm.trans j) ?_
    (g.reach (Rim.apex s t)) ?_

  · have h := g.c a p.line
    rw [lm,ln] at h
    exact h.trans (one_smul ..).symm
  · intro u
    have h := he (e.symm u)
    erw [Equiv.apply_symm_apply] at h
    exact g.square a (Rim.apex s t) _ h (hj (e.symm u))

variable [ProjectiveFacts L]

lemma tensor {d d'} (ha : a.Good d) (hb : b.Good d') :
    TensorTransport g.theoryLeft (theory w)
      (g.reach a) (g.reach b) (g.reach (a.box b)) :=
  ⟨hl.pairing ha.left hb.left,hr.pairing ha.right hb.right,
    g.square a (a.box b) leftProj.left rfl rfl,
    g.square b (a.box b) rightProj.left rfl rfl⟩


variable [Grass.API]

lemma ch (hx : SP X) (hy : SP Y)
    {V : QC Y.left} {r} (hv : V.HasRank r) (v : a.Lifts V r) (n : ℕ) :
    g.reach a _ (g.theoryLeft.ch X (a.Vx v.W) r n) =
      (theory w).ch Y V r n := by
  obtain ⟨_,sx,px⟩ := projSquare a.x.top (V := v.W) (.refl _)
  obtain ⟨_,sy,py⟩ := projSquare a.y.top v.iso
  let b : Rim s t (PB X (a.Vx v.W)) (PB Y V) :=
    ⟨Over.mk (Grass.π v.W 1 ≫ a.P.hom),
      (Grass.proper_π v.rank.isBundle.isFinite 1).comp a.proper,
      ⟨_,sx.paste_vert a.x.sq⟩, ⟨_,sy.paste_vert a.y.sq⟩⟩
  have h := g.c b (ProjB.O1 v.W).cls
  refine (ch_transport (hl.bundles.hasPower hx (v.rank.pull _))
    (hr.bundles.hasPower hy hv)
    (g.square a b _ sx.w.symm sy.w.symm)
    one_ne_zero ?_ n).trans (by simp)
  rw [one_smul]
  change Pic.pull b.x.top _ = _ at px
  change Pic.pull b.y.top _ = _ at py
  rw [px,py] at h
  exact h

end Arch

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
