module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Filtration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.QDG

/-!
# Length one evaluation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath

namespace Sing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d : ℕ} (x : X) (h : 1 ≤ d)

include h in
lemma loop_order (u : Betti X ℚ) :
    Order (d+1) (fun p : PathQ x x => evalLoop p u) := by
  refine Order.mono (n := 1+1) ?_ (by omega)
  rw [order_succ]
  intro q
  simpa using order_const (a := x) (b := x) 0 (evalLoop q u)

/-- Loop pairing. -/
def note (h : 1 ≤ d) : Betti X ℚ →ₗ[ℚ] P ℚ d x x →ₗ[ℚ] ℚ where
  toFun u := lift ℚ d _ (loop_order x h u)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma note_cls (u) (p) : note x h u (cls ℚ d p) = evalLoop p u := lift_cls (h := loop_order x h u) ..

lemma note_one (u) : note x h u 1 = 0 := by rw [← cls_refl, note_cls, evalLoop_refl]

lemma note_length (u) (p) (hp : p ∈ length 2) : note x h u p = 0 :=
  length_killed _ (by simp_rw [note_cls]; exact loop_order x (le_refl 1) u) p hp


lemma note_map (y : Y) (f : C(X,Y)) (e : f x = y) (u p) :
    note y h u (mapTo f e e p) = note x h (bPull f.continuous ℚ u) p := by
  induction p with
  | cls p =>
    rw [mapTo_cls, note_cls, note_cls, evalLoop_bPull]
    exact evalLoop_cast _ _ e.symm
  | _ => simp_all

/-- Linearization of loop homology class. Kills length two. -/
abbrev head (h : 1 ≤ d) :
    P ℚ d x x →ₗ[ℚ] (Betti X ℚ).slice 1 →ₗ[ℚ] ℚ :=
  ((note x h) ∘ₗ (Betti X ℚ).sliceIn ℚ 1).flip

lemma head_cls (p) (u : (Betti X ℚ).slice 1) :
    head x h (cls ℚ d p) u = evalLoop p u.1 := note_cls x h u.1 p

lemma head_one : head x h 1 = 0 := LinearMap.ext fun _ => note_one x h _

lemma head_length (p) (hp : p ∈ length 2) : head x h p = 0 :=
  LinearMap.ext fun _ => note_length x h _ p hp

lemma head_map (y : Y) (f : C(X,Y)) (e : f x = y) (p u) :
    head y h (mapTo f e e p) u = head x h p ((bPull f.continuous ℚ).sliceQ 1 u) :=
  note_map x h y f e u.1 p

lemma head_trunc {n} (h' : 1 ≤ n) (l : n ≤ d) (p) :
    head x h' (trunc l p) = head x h p := by
  induction p with
  | cls p => ext; rw [trunc_cls, head_cls, head_cls]
  | _ => simp_all

end Sing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
