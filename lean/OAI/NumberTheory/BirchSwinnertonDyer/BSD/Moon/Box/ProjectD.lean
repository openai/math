module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftH

/-!
# The derived projection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y Z : Land} {p : Y ⟶ X} {j : Z ⟶ Y} {f : Z ⟶ X}
  (h : j ≫ p = f) (hp : SepMap p) (hj : Et j) (hf : Et f) {A B : Box Z}

def projectD (A : Box Z) : pull p (left hf A) ⟶ left hj A :=
  dcl (project h hp hj hf A)

@[simp] theorem deg_projectD (A : Box Z) : Deg 0 (projectD h hp hj hf A) :=
  (closed_project ..).deg_dcl

theorem project_cart (tp : Thin p) (A : Box Z) :
    Cart p (projectD h tp.sepMap hj hf A) :=
  (rawCart_project h tp.sepMap hj hf A tp.uc).cart_thin tp

private theorem nat_project_dcl {u : A.raw B} (cu : (A.raw B).Cycle u) :
    pb p (lm hf (dcl u)) ≫ projectD h hp hj hf B =
      projectD h hp hj hf A ≫ lm hj (dcl u) := by
  have c := (leftMap hf).cycle cu
  rw [lm_dcl hf cu,lm_dcl hj cu,pb_dcl p c,projectD,projectD,
    ← dcl_comp (closed_project ..).cyc ((rp p).cycle c),
    ← dcl_comp ((leftMap hj).cycle cu) (closed_project ..).cyc,
    project_natural]

@[reassoc] theorem projectD_nat (u : A ⟶ B) :
    pb p (lm hf u) ≫ projectD h hp hj hf B =
      projectD h hp hj hf A ≫ lm hj u := by
  obtain ⟨v,c,e⟩ := exists_rep u
  rw [← cancel_mono (lm hj (dcl B.embed)),Category.assoc,
    ← nat_project_dcl h hp hj hf B.closed_embed.cyc, ← Category.assoc,
    ← pb_comp, ← lm_comp, Category.assoc (projectD ..), ← lm_comp, ← e]
  exact nat_project_dcl h hp hj hf c

theorem leftCoordH_projectD (y z) (s : j z = y) (q : f z = p y) (t) :
    leftCoordH hj A z s (Hmap (projectD h hp hj hf A) y t) =
      leftCoordH hf A z q t := by
  obtain ⟨a,d,rfl⟩ := ((left hf A).stalk (p y)).exists_cl t
  rw [projectD,(closed_project ..).Hmap_dcl]
  unfold leftCoordH
  erw [DG.Hom.H_cl,DG.Hom.H_cl,DG.Hom.H_cl]
  rfl

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
