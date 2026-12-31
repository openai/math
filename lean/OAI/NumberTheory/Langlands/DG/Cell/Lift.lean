module

public import OAI.NumberTheory.Langlands.DG.Cell.Arrow
public import OAI.NumberTheory.Langlands.DG.Cell.Affine
public import OAI.NumberTheory.Langlands.DG.Data
public import OAI.NumberTheory.Langlands.DG.AtV
public import OAI.NumberTheory.Langlands.DG.Shape.Equation.ValCycle

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory Diag

variable {C : DGCat} {D : DGCat} {x : K.Obj → C.Obj}

theorem exists_cycle (a b : Diag K C) (q : K.Co C a.ob b.ob)
    (d : Deg 0 q) (e : twist a.tau b.tau 0 q = 0) :
    ∃ v : (K ⤇ C).Z a b, co v.1 = q := by
  obtain ⟨v,rfl⟩ := (co (f := a) (g := b)).surjective q
  refine ⟨⟨v,deg_co_iff.mp d,?_⟩,rfl⟩
  apply co.injective
  rw [co_d (deg_co_iff.mp d),map_zero]
  exact e

theorem cycle_vertex {a b : Diag K C} (v : (K ⤇ C).Z a b) (i)
    (f : C.Z (a.ob i) (b.ob i)) (e : val (co v.1) (K.point i) = f.1) :
    atV ((K ⤇ C).π v) i = C.π f := by
  rw [atV_π]
  exact congrArg C.π (Subtype.ext e)

theorem exists_hom (a b : Diag K C) (q : K.Co C a.ob b.ob)
    (v : ∀ i, C.Z (a.ob i) (b.ob i))
    (d : Deg 0 q) (e : twist a.tau b.tau 0 q = 0)
    (pt : ∀ i, val q (K.point i) = (v i).1) :
    ∃ η : a ⟶ b, ∀ i, atV η i = C.π (v i) := by
  obtain ⟨f,rfl⟩ := exists_cycle a b q d e
  exact ⟨(K ⤇ C).π f, fun i => cycle_vertex _ _ _ (pt i)⟩


theorem mk_data (p : K.Co C x x) (d : Deg 1 p) (r : Reduced p) (e : curve p = 0)
    (mark : ∀ {i j} {a : K.edge i j}, K.marked a →
      ∀ u : C.Z (x i) (x j), val p a = u.1 → IsIso (C.π u)) :
    ∃ b : MCData K C x, b.tau = p := by
  have eq : Equation p := e
  refine ⟨⟨p,d,eq,r,?_⟩,rfl⟩
  intro i j a h
  obtain ⟨u,eu⟩ := eq.val_cycle d r (K.arrow h)
  exact ⟨u,eu,mark h u eu.symm⟩

variable (F : Strict C D)

theorem map_val (p : K.Co C x x) {i j} (a : K.edge i j) :
    val ((Side.map F x).app p) a = F.map (val p a) :=
  val_both K.rid F p a

theorem map_z {p : K.Co C x x} {i j} {a : K.edge i j}
    {v : C.Z (x i) (x j)} (e : val p a = v.1) :
    val ((Side.map F x).app p) a = (F.zmap v).1 := by
  rw [map_val,e]; rfl

theorem map_post (b : Diag K C) :
    (Side.map F b.ob).app b.tau = ((F.post K).obj b).tau := rfl

end Cell
end OAI.NumberTheory.Langlands.DG
