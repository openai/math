module

public import OAI.NumberTheory.Langlands.DG.QuiverDiag

/-!
# Morphisms of quiver diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

open Diag

namespace Graph

variable (Q : Graph) {D : DGCat} {f g : Diag Q.shape D}

lemma hom_ext {x y : (Q.shape ⤇ D).hom f g}
    (hp : ∀ i : Q.shape.Obj, (vert D i).map x = (vert D i).map y)
    (he : ∀ {i j} (e : Q.edge i j), eval x (Q.gen e) = eval y (Q.gen e)) :
    x = y :=
  co.injective (Q.co_ext hp he)

lemma exists_hom (n : ℤ)
    (a : ∀ i, D.hom (f.ob i) (g.ob i)) (b : ∀ {i j}, Q.edge i j → D.hom (f.ob i) (g.ob j))
    (ha : ∀ i, Deg n (a i)) (hb : ∀ {i j} (e : Q.edge i j), Deg (n - 1) (b e)) :
    ∃ x : (Q.shape ⤇ D).hom f g, Deg n x ∧
      (∀ i : Q.shape.Obj, (vert D i).map x = a i) ∧
      (∀ {i j} (e : Q.edge i j), eval x (Q.gen e) = b e) := by
  obtain ⟨x,dx,p,e⟩ := Q.exists_co n (f := f.ob) (g := g.ob) a b ha hb
  exact ⟨co.symm x,dx,p,@e⟩

lemma exists_z
    (a : ∀ i, D.Z (f.ob i) (g.ob i)) (b : ∀ {i j}, Q.edge i j → D.hom (f.ob i) (g.ob j))
    (hb : ∀ {i j} (e : Q.edge i j), Deg (-1) (b e))
    (hd : ∀ {i j} (e : Q.edge i j),
      (D.hom _ _).d (b e) =
        D.comp (a j).1 (f.on (Q.gen e)) - D.comp (g.on (Q.gen e)) (a i).1) :
    ∃ x : (Q.shape ⤇ D).Z f g,
      (∀ i : Q.shape.Obj, (vert D i).zmap x = a i) ∧
      (∀ {i j} (e : Q.edge i j), eval x.1 (Q.gen e) = b e) := by
  obtain ⟨x,deg,p,edge⟩ := Q.exists_hom (f := f) (g := g) 0 (fun i => (a i).1) b
    (fun i => (a i).2.1) hb
  refine ⟨⟨x,deg,Q.hom_ext ?_ ?_⟩, fun i => Subtype.ext (p i), @edge⟩
  · intro i
    rw [← Chain.d,map_zero,p]
    exact (a i).2.2
  · intro i j e
    rw [eval_d_arrow deg (Q.arrow_gen e),map_zero,LinearMap.zero_apply,
      sign_zero,one_smul,one_smul,p,p,edge,hd,sub_add_cancel,sub_self]

lemma exists_z_of_comm (a : ∀ i, D.Z (f.ob i) (g.ob i))
    (ha : ∀ {i j} (e : Q.edge i j),
      f.arm (Q.arrow_gen e) ≫ D.π (a j) = D.π (a i) ≫ g.arm (Q.arrow_gen e)) :
    ∃ x : (Q.shape ⤇ D).Z f g, ∀ i : Q.shape.Obj, (vert D i).zmap x = a i := by
  have lift {i j} (e : Q.edge i j) :
      ∃ b : D.hom (f.ob i) (g.ob j), Deg (-1) b ∧
        (D.hom _ _).d b =
          D.comp (a j).1 (f.on (Q.gen e)) - D.comp (g.on (Q.gen e)) (a i).1 := by
    have h := ha e
    rw [DGCat.Obj.arm,DGCat.Obj.arm,← D.π_zcomp,← D.π_zcomp] at h
    exact D.π_eq_iff.mp h
  choose b hb hd using @lift
  obtain ⟨x,p,-⟩ := Q.exists_z (f := f) (g := g) a b hb hd
  exact ⟨x,p⟩

/-- A representative with prescribed components (cycles lifting the vertex maps). -/
lemma exists_z_of_π (η : f ⟶ g) (a : ∀ i, D.Z (f.ob i) (g.ob i))
    (ha : ∀ i : Q.shape.Obj, D.π (a i) = (vert D i).h.map η) :
    ∃ y : (Q.shape ⤇ D).Z f g, (Q.shape ⤇ D).π y = η ∧
      ∀ i : Q.shape.Obj, (vert D i).zmap y = a i := by
  obtain ⟨x,rfl⟩ := (Q.shape ⤇ D).π_surjective η
  choose b hb hd using fun i => D.π_eq_iff.mp ((ha i).trans ((vert D i).h_map_π x))
  obtain ⟨t,deg,p,-⟩ := Q.exists_hom (f := f) (g := g) (-1) b (fun _ => 0) hb
    (fun _ => Deg.zero _ _)
  let y : (Q.shape ⤇ D).Z f g := ⟨((Q.shape ⤇ D).hom f g).d t + x.1,
    ((Q.shape ⤇ D).Z f g).add_mem ⟨deg.d,Ch.dd _ _⟩ x.2⟩
  refine ⟨y,(Q.shape ⤇ D).π_eq_iff.mpr ⟨t,deg,(add_sub_cancel_right ..).symm⟩, fun i => ?_⟩
  apply Subtype.ext
  change (vert D i).map (((Q.shape ⤇ D).hom f g).d t + x.1) = (a i).1
  rw [map_add, ← Chain.d, p]
  exact sub_eq_iff_eq_add.mp (hd i).symm |>.symm

end Graph

end OAI.NumberTheory.Langlands.DG
