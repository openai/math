module

public import OAI.NumberTheory.Langlands.DG.Cable
public import Mathlib.CategoryTheory.Limits.HasLimits
import OAI.NumberTheory.Langlands.DG.Bar
import OAI.NumberTheory.Langlands.DG.ShapeDiagram.Cable

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Gloss

open CategoryTheory Limits

open ShapeDiagram

variable {J : Type} [SmallCategory J] {F : J ⥤ Shape}
variable (D : DGCat.{0}) (s : Cocone F) (hs : IsColimit s)

private theorem key {K L : Shape} (r : K ⟶ L) (x : Diag L D) :
    ((r.pull D).obj x).barMap = r ≫ x.barMap := r.pull_barMap x

include hs

theorem jointly {x y : Diag s.pt D}
    (h : ∀ i, ((s.ι.app i).pull D).obj x = ((s.ι.app i).pull D).obj y) :
    x = y :=
  DGCat.Obj.barMap_injective (hs.hom_ext (fun i => by erw [← key,← key,h]))

theorem objects (x : ∀ i, Diag (F.obj i) D)
    (w : ∀ i j (r : i ⟶ j), ((F.map r).pull D).obj (x j) = x i) :
    ∃! y : Diag s.pt D, ∀ i, ((s.ι.app i).pull D).obj y = x i := by
  let t : Cocone F := ⟨D.bar,fun i => (x i).barMap,fun {i j} r => by
    change _ = _ ≫ 𝟙 _
    erw [Category.comp_id,← key,w]
    try rfl⟩
  let y := ((hs.desc t).pull D).obj D.eta
  have h (i) : ((s.ι.app i).pull D).obj y = x i :=
    DGCat.Obj.barMap_injective (by unfold y; erw [key,Shape.Hom.barMap_eta,hs.fac])
  exact ⟨y,h,fun _ e => jointly D s hs fun i => (e i).trans (h i).symm⟩

private theorem joint_cable {x y : Cable (s.pt ⤇ D)}
    (h : ∀ i, x.pull (s.ι.app i) = y.pull (s.ι.app i)) : x = y := by
  let r := (isColimit F).desc s
  let q := hs.desc (cocone F)
  have e : q ≫ r = 𝟙 _ := hs.hom_ext (fun i => by
    rw [Category.comp_id,← Category.assoc,hs.fac]
    exact (isColimit F).fac _ _)
  have eq : x.pull r = y.pull r := by
    refine cable_unique ?_ ?_ (fun i => ?_)
    · exact congrArg (r.pull D).obj (jointly D s hs fun i => congrArg Cable.x (h i))
    · exact congrArg (r.pull D).obj (jointly D s hs fun i => congrArg Cable.y (h i))
    · erw [← Cable.pull_comp,← Cable.pull_comp,(isColimit F).fac]; exact h i
  rw [← x.pull_id, ← y.pull_id, ← e,Cable.pull_comp,Cable.pull_comp,eq]

theorem homogeneous (n : ℤ) (x : ∀ i, Cable (F.obj i ⤇ D))
    (w : ∀ i j (r : i ⟶ j), (x j).pull (F.map r) = x i)
    (d : ∀ i, (x i).degree n) :
    ∃! y : Cable (s.pt ⤇ D), y.degree n ∧ ∀ i, y.pull (s.ι.app i) = x i := by
  obtain ⟨X,a,_⟩ := objects D _ (isColimit F) (fun i => (x i).x) (fun i j r => congrArg Cable.x (w i j r))
  obtain ⟨Y,b,_⟩ := objects D _ (isColimit F) (fun i => (x i).y) (fun i j r => congrArg Cable.y (w i j r))
  obtain ⟨y,c,-,-,h⟩ := cable_glue (X := X) (Y := Y) x w (fun i => (a i).symm) (fun i => (b i).symm) d
  let g := hs.desc (cocone F)
  have v i : (y.pull g).pull (s.ι.app i) = x i := by
    erw [← Cable.pull_comp,hs.fac]; exact h i
  exact ⟨y.pull g,⟨(g.pull D).map.deg c,v⟩,
    fun _ t => joint_cable D s hs fun i => (t.2 i).trans (v i).symm⟩

end Gloss
end OAI.NumberTheory.Langlands.DG
