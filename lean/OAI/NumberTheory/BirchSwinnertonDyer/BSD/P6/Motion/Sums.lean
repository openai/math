module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.EdgeKit

/-!
# Batch sums and rank approximation in an edge kit

Two further properties of `EdgeKit`, respectively:

* `Sums`: squares for families of moderate size give a square for
  their sum. As usual the squares hypothesis is required *jointly*
  in the family index.
* `Thorough`: equivariance via rank approximation with parameter
  enlargement.

Both are formulated on free shapes (`G.raw`) and immediately imply
the corresponding property on projectives (`G.edge`). The properties
are not needed to talk about whether an individual object/map has an
action, only as extra hypotheses on the kits under consideration.

In the batch property we impose a relation hypothesis on the matrices:
the ordinary (non-edge) sides of the final square should already be arrows,
related (mod precision) to the sum of the corresponding ordinary (non-edge) sides
in the family. Particularly simple is exact precision, where one
has equality of the matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {I D : Type}

/-- Summing over a finite set varying with row. -/
def sigmaSum (β : I → Type) [∀ i, Fintype (β i)]
    (m n : I × D → Log.Shape)
    (a : MF (fun _ => End W) (fun x => m (row (Sigma.fst (β := β)) x))
      (fun x => n (row Sigma.fst x))) :
    MF (fun _ => End W) m n :=
  fun x => ∑ j : β x.1, a (⟨x.1, j⟩, x.2)

namespace Base
variable (A : Base W I) (β : I → Type)

abbrev sig := A.pull (Sigma.fst (β := β))

abbrev sigRaw : A.FCat D ⥤ (A.sig β).FCat D := ((A.changePull _).reindex D).fmat

abbrev sigProj : A.Cat D ⥤ (A.sig β).Cat D := ((A.changePull _).reindex D).functor

variable [∀ i, Fintype (β i)]

def IsSumRaw {X Y : A.FCat D} (f : X ⟶ Y)
    (g : (A.sigRaw β).obj X ⟶ (A.sigRaw β).obj Y) : Prop :=
  (A.arch D).ctrl.Rel f.mat (sigmaSum β Y.n X.n g.mat)

def IsSum {X Y : A.Cat D} (f : X ⟶ Y)
    (g : (A.sigProj β).obj X ⟶ (A.sigProj β).obj Y) : Prop :=
  (A.arch D).ctrl.Rel f.mat (sigmaSum β Y.n X.n g.mat)

end Base

namespace EdgeKit
variable (G : EdgeKit W D)

/-- Pull edges to sigma-grouped rows. -/
abbrev sigRaw {A : Base W I} (β : I → Type) :
    Bimod.Map (G.raw A) (G.raw (A.sig β)) (A.sigRaw β) :=
  G.pullRaw (A.changePull Sigma.fst)

abbrev sig {A : Base W I} (β : I → Type) :
    Bimod.Map (G.edge A) (G.edge (A.sig β)) (A.sigProj β) :=
  G.pull (A.changePull Sigma.fst)

structure Sums : Prop where
  raw {I : Type} {A : Base W I} (β : I → Type) [∀ i, Fintype (β i)]
    (hβ : Moderate A.u (fun i => Fintype.card (β i)))
    {X Y X' Y'} {a : (G.raw A).Hom X X'} {b : (G.raw A).Hom Y Y'}
    {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : (A.sigRaw β).obj X ⟶ (A.sigRaw β).obj Y}
    {g' : (A.sigRaw β).obj X' ⟶ (A.sigRaw β).obj Y'}
    (h : A.IsSumRaw β f g) (h' : A.IsSumRaw β f' g')
    (s : (G.raw (A.sig β)).Square ((G.sigRaw β).edge a) ((G.sigRaw β).edge b) g g') :
    (G.raw A).Square a b f f'

namespace Sums
variable {G} (hs : G.Sums) {A : Base W I} (β : I → Type) [∀ i, Fintype (β i)]
variable (hβ : Moderate A.u (fun i => Fintype.card (β i)))
include hs hβ

theorem square {X Y X' Y'} {a : (G.edge A).Hom X X'} {b : (G.edge A).Hom Y Y'}
    {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : (A.sigProj β).obj X ⟶ (A.sigProj β).obj Y}
    {g' : (A.sigProj β).obj X' ⟶ (A.sigProj β).obj Y'}
    (h : A.IsSum β f g) (h' : A.IsSum β f' g')
    (s : (G.edge (A.sig β)).Square ((G.sig β).edge a) ((G.sig β).edge b) g g') :
    (G.edge A).Square a b f f' := by
  exact Subtype.ext (hs.raw β hβ (a := a.val) (b := b.val) (f := Log.Proj.frame f)
    (f' := Log.Proj.frame f') (g := Log.Proj.frame g) (g' := Log.Proj.frame g') h h'
    (congrArg Subtype.val s))

theorem equivar {X Y} {a : (G.edge A).Hom X X} {b : (G.edge A).Hom Y Y}
    {f : X ⟶ Y} {g : (A.sigProj β).obj X ⟶ (A.sigProj β).obj Y}
    (h : A.IsSum β f g)
    (s : (G.edge (A.sig β)).Equivar g ((G.sig β).edge a) ((G.sig β).edge b)) :
    (G.edge A).Equivar f a b :=
  hs.square β hβ h h s
omit hs hβ in
private theorem isSumRaw_zero (X : A.FCat D) :
    A.IsSumRaw β (0 : X ⟶ X) 0 := by
  unfold Base.IsSumRaw
  have h : sigmaSum (W := W) β X.n X.n 0 = 0 := by
    ext; simp [sigmaSum]
  rw [FMat.Hom.zero_mat (X := (A.sigRaw β).obj X), h, ← FMat.Hom.zero_mat (X := X) (Y := X)]
  exact .refl (0 : X ⟶ X).good

theorem pre_raw {X Y Z} (a : (G.raw A).Hom Y Z)
    {f : X ⟶ Y} {g : (A.sigRaw β).obj X ⟶ (A.sigRaw β).obj Y}
    (h : A.IsSumRaw β f g)
    (s : (G.raw (A.sig β)).pre g ((G.sigRaw β).edge a) = 0) :
    (G.raw A).pre f a = 0 := by
  have t := hs.raw β hβ (a := 0) (b := a) h (isSumRaw_zero β Z)
    (by simp [Bimod.Square, s])
  simpa using t.symm

theorem post_raw {X Y Z} (a : (G.raw A).Hom X Y)
    {f : Y ⟶ Z} {g : (A.sigRaw β).obj Y ⟶ (A.sigRaw β).obj Z}
    (h : A.IsSumRaw β f g)
    (s : (G.raw (A.sig β)).post ((G.sigRaw β).edge a) g = 0) :
    (G.raw A).post a f = 0 := by
  have t := hs.raw β hβ (a := a) (b := 0) (isSumRaw_zero β X) h
    (by simp [Bimod.Square, s])
  simpa [Bimod.Square] using t

/-- Detection via a resolution of the identity on the source
(using **joint** vanishing, as always). -/
theorem pre {X Y} (a : (G.edge A).Hom X Y)
    {g : (A.sigProj β).obj X ⟶ (A.sigProj β).obj X}
    (h : A.IsSum β (𝟙 X) g)
    (s : (G.edge (A.sig β)).pre g ((G.sig β).edge a) = 0) :
    a = 0 := by
  rw [← (G.edge A).id_pre a]
  exact Subtype.ext (hs.pre_raw β hβ a.val (f := Log.Proj.frame (𝟙 X))
    (g := Log.Proj.frame g) h (congrArg Subtype.val s))

/-- Detection via a resolution of the identity on the target. -/
theorem post {X Y} (a : (G.edge A).Hom X Y)
    {g : (A.sigProj β).obj Y ⟶ (A.sigProj β).obj Y}
    (h : A.IsSum β (𝟙 Y) g)
    (s : (G.edge (A.sig β)).post ((G.sig β).edge a) g = 0) :
    a = 0 := by
  rw [← (G.edge A).post_id a]
  exact Subtype.ext (hs.post_raw β hβ a.val (f := Log.Proj.frame (𝟙 Y))
    (g := Log.Proj.frame g) h (congrArg Subtype.val s))

end Sums

/-- Intended: rank after realization. -/
abbrev RankFunc (W : C) := ∀ {m n : Log.Shape}, Matrix m n (End W) → ℝ

/-- Rank-error criterion for equivariance.

`B` enlarges the parameter to include a natural-number allowance.
It must use the same precision. Over `B` one may present the given
arrow as equivariant plus an arrow of rank ≤ exp(poly(|u|)−c k).
Then the original arrow already intertwines the actions.
-/
structure Thorough (σ : RankFunc W) : Prop where
  raw {I : Type} {A : Base W I} {X Y}
    {a : (G.raw A).Hom X X} {b : (G.raw A).Hom Y Y} (f : X ⟶ Y)
    (B : Base W (I × ℕ)) (r : A.Change Prod.fst B)
    (hpoly : Poly (fun x : I × ℕ => |A.u x.1| + x.2) B.u)
    (hprec : B.prec = fun x => A.prec x.1)
    (hstrict : B.strict = A.strict)
    {g : (r.reindex D).fmat.obj X ⟶ (r.reindex D).fmat.obj Y}
    (heq : (G.raw B).Equivar g ((G.pullRaw r).edge a) ((G.pullRaw r).edge b))
    (P : Growth) {c : ℝ} (hc : 0 < c)
    (hσ : ∀ i k d, σ (f.mat (i, d) - g.mat ((i,k), d)) ≤
      Real.exp (P |A.u i| - c * k)) :
    (G.raw A).Equivar f a b

variable {G}

theorem Thorough.equivar {σ : RankFunc W} (ht : G.Thorough σ)
    {A : Base W I} {X Y} {a : (G.edge A).Hom X X} {b : (G.edge A).Hom Y Y}
    (f : X ⟶ Y)
    (B : Base W (I × ℕ)) (r : A.Change Prod.fst B)
    (hpoly : Poly (fun x : I × ℕ => |A.u x.1| + x.2) B.u)
    (hprec : B.prec = fun x => A.prec x.1)
    (hstrict : B.strict = A.strict)
    {g : (r.reindex D).functor.obj X ⟶ (r.reindex D).functor.obj Y}
    (heq : (G.edge B).Equivar g ((G.pull r).edge a) ((G.pull r).edge b))
    (P : Growth) {c : ℝ} (hc : 0 < c)
    (hσ : ∀ i k d, σ (f.mat (i, d) - g.mat ((i,k), d)) ≤
      Real.exp (P |A.u i| - c * k)) :
    (G.edge A).Equivar f a b :=
  Subtype.ext (ht.raw (a := a.val) (b := b.val) (Log.Proj.frame f) B r hpoly hprec hstrict
    (g := Log.Proj.frame g) (congrArg Subtype.val heq) P hc hσ)

end EdgeKit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
