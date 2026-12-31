module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Pad

/-! # Transport padding -/

public section
namespace OAI.NumberTheory.Langlands.DG.Graph.Rep

open CategoryTheory Pad

variable {C : Type*} [Category* C] [Preadditive C]

private def turn {ι : Type} [Fintype ι] {r s : ι → C} {x y : C}
    (a : Frame r x) (d : ∀ i, r i ≅ s i) (e : x ≅ y) : Frame s y where
  put i := (d i).inv ≫ a.put i ≫ e.hom
  get i := e.inv ≫ a.get i ≫ (d i).hom
  total := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (a.get _), ← Preadditive.sum_comp, a.total,
      Category.id_comp, Iso.inv_hom_id]

lemma Padded.change {G H : Graph} {X Y : G.Rep C} {u : H.Map G}
    (h : X.Padded u) (p : X ≅ Y) : Y.Padded u := by
  obtain ⟨n,r,a,idem,edge,t⟩ := h
  let e := isoAt p
  have nat {x y} (f : G.edge x y) : (e x).hom ≫ Y.map f = X.map f ≫ (e y).hom :=
    (p.hom.naturality f).symm
  have step {i j} {f} (s : (X.pre u).Span (i := i) (j := j) f) :
      (Y.pre u).Span (i := i) (j := j) ((e (u.obj i)).inv ≫ f ≫ (e (u.obj j)).hom) :=
    s.iso (isoPre p u)
  refine ⟨n, r, fun x => turn (a x) (fun i => e _) (e x), ?_, ?_, fun x i => step (t x i)⟩
  · intro x i j
    simpa only [turn, Category.assoc, Iso.hom_inv_id_assoc] using step (idem x i j)
  · intro x y f i j
    simp only [turn, Category.assoc]
    rw [← Category.assoc (e x).hom, nat]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using step (edge x y f i j)

end OAI.NumberTheory.Langlands.DG.Graph.Rep
