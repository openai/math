module

public import OAI.NumberTheory.Langlands.DG.Graph.QuiverFull
import OAI.NumberTheory.Langlands.DG.Quasi

/-! # Faithfulness for quiver diagrams with no negative Hom across edges -/

public section
namespace OAI.NumberTheory.Langlands.DG.Graph
open CategoryTheory Diag

lemma ext_of_neg (Q : Graph) {D : DGCat} {X Y : Diag Q.shape D} {f g : X ⟶ Y}
    (neg : ∀ {i j}, Q.edge i j → Subsingleton ((D.hom (X.ob i) (Y.ob j)).H (-1)))
    (h : ∀ i, atV f i = atV g i) : f = g := by
  obtain ⟨x,hx,v⟩ := Q.exists_z_of_π (f-g) (fun _ => 0) (fun i => by
    simp [vert_h_map, h])
  have p i : (vert D i).map x.1 = 0 := congrArg Subtype.val (v i)
  have lift {i j} (e : Q.edge i j) :
      ∃ y, Deg (-1 - 1) y ∧ (D.hom _ _).d y = eval x.1 (Q.gen e) := by
    refine (Ch.subsingleton_iff ..).mp (neg e) _ (deg_eval x.2.1 (Q.arrow_gen e).deg) ?_
    have r := (eval_d_arrow x.2.1 (Q.arrow_gen e)).symm
    erw [x.2.2] at r
    simpa [p] using r
  choose b hb db using @lift
  obtain ⟨y,hy,t,u⟩ := Q.exists_hom (f := X) (g := Y) (-1) (fun _ => 0) b
    (fun _ => Deg.zero _ _) hb
  rw [← sub_eq_zero, ← hx]
  refine (Ch.π_eq_zero_iff _ 0 x).mpr ⟨y,hy,Q.hom_ext ?_ ?_⟩
  · intro i; rw [← Chain.d,t,map_zero,p]
  · intro i j e
    rw [eval_d_arrow hy (Q.arrow_gen e)]
    simp [t,u,db]

end OAI.NumberTheory.Langlands.DG.Graph
