module

public import OAI.NumberTheory.Langlands.DG.Left.Represents.Rep
public import OAI.NumberTheory.Langlands.DG.MoritaTensor
public import OAI.NumberTheory.Langlands.DG.StableDiag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}

variable {L : Shape} {T U : Diag (K.tensor L) vec} {a : K.Obj} {b : L.Obj}

theorem twice_vert (D : DGCat) (a : K.Obj) (b : L.Obj) :
    (vert D b).comp ((vert (L ⤇ D) a).comp (curry K L D)) =
      vert D (K := K.tensor L) (a,b) := by
  rw [vert_curry,Shape.Hom.vert_pull]
  rfl


section
variable {C D : DGCat}

private def Rep (F : Strict D vec) (Y : D.Obj) (x : (F.obj Y).H 0) : Prop :=
  ∀ Z, Function.Bijective (fun p : Y ⟶ Z => H 0 (F.h.map p) x)

private theorem Rep.change {F G : Strict D vec} {Y x} (h : Rep F Y x)
    (e : F = G) {y} (d : x ≍ y) : Rep G Y y := by
  subst G
  rwa [← eq_of_heq d]

private theorem Rep.reflect {F : Strict D vec} {G : Strict C D} {Y x} (h : Rep F Y x)
    {Z} {u : Y ⟶ G.obj Z} (r : G.Reflects u) :
    Rep (F.comp G) Z (H 0 (F.h.map u) x) := by
  intro W
  convert! (h (G.obj W)).comp (r W) using 1
  funext f
  dsimp only [Function.comp_apply]
  rw [Strict.comp_h_map, F.h.map_comp, H_comp]
  rfl

private theorem Rep.back {F : Strict D vec} {G : Strict C D} {Y x}
    (h : Rep F (G.obj Y) x) (q : G.QFF) :
    Rep (F.comp G) Y x := by
  intro W
  convert! (h (G.obj W)).comp (q.bijective Y W) using 1
  exact funext fun _ => congrArg (fun z => H 0 z x) (Strict.comp_h_map ..)

end

theorem rep_tensor {Y : Diag L vec} {x : (Y.ob b).H 0} (h : Represents b Y x)
    (u : Y ⟶ ((curry K L vec).obj T).ob a)
    (r : (vert (L ⤇ vec) a).Reflects (Y := (curry K L vec).obj T) u) :
    Represents (K := K.tensor L) (a,b) T (H 0 (atV u b) x) := by
  change Rep (vert vec b) Y x at h
  change Rep (vert vec (K := K.tensor L) (a,b)) T _
  exact ((h.reflect r).back (Y := T) (curry_qEquiv K L vec).1).change
    ((Strict.comp_assoc ..).trans (twice_vert vec a b)) (heq_of_eq rfl)

end Left
end OAI.NumberTheory.Langlands.DG
