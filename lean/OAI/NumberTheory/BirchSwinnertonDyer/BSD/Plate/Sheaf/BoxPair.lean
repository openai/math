module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.BoxLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Tensor

/-!
# Lifting pairings across deformation retractions

Use the ordinary tensor contraction, ordered (not symmetric).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X}
  {B C D E F : Sheaf X}

namespace DR
namespace Tensor
variable (d : DR A D) (e : DR B E) (x : X)

abbrev T (D E : Sheaf X) (x : X) := DG.tensor ℤ (D.stalk x) (E.stalk x)
abbrev τ (D E : Sheaf X) (x : X) := DG.tmul ℤ (D.stalk x) (E.stalk x)

def inc : (T A B x).Hom (T D E x) :=
  DG.tensor.mapL₀ ℤ (d.η x) (e.η x) (d.η x).linear_int (e.η x).linear_int

def pr : (T D E x).Hom (T A B x) :=
  DG.tensor.mapL₀ ℤ (d.p x) (e.p x) (d.p x).linear_int (e.p x).linear_int

@[simp] theorem inc_τ (a b) :
    inc d e x (τ A B x a b) = τ D E x (d.η x a) (e.η x b) :=
  DG.tensor.mapL₀_tmul ..

@[simp] theorem pr_τ (a b) :
    pr d e x (τ D E x a b) = τ A B x (d.p x a) (e.p x b) :=
  DG.tensor.mapL₀_tmul ..

def k : T D E x →+ T D E x :=
  TensorProduct.liftAddHom (biHom (fun a b =>
    τ D E x (d.h x a) b +
    τ D E x (d.η x (d.p x ((D.stalk x).odd a))) (e.h x b))
    (by intros; simp; rw [add_add_add_comm])
    (by intros; simp; rw [add_add_add_comm]))
  (by simp)

@[simp] theorem k_τ (a b) :
    k d e x (τ D E x a b) = τ D E x (d.h x a) b +
    τ D E x (d.η x (d.p x ((D.stalk x).odd a))) (e.h x b) := rfl

theorem ofDeg : (T D E x).OfDeg (T D E x) (-1) (k d e x) := by
  intro n z hz
  refine DG.tensor.deg_induction hz ?_ ?_
  · rintro i j rfl a b ha hb
    rw [k_τ]
    exact (((τ D E x).deg (d.h_deg ha) hb).cast (by omega)).add
      (((τ D E x).deg ((d.η x).deg₀ ((d.p x).deg₀ (DG.deg_odd.mpr ha)))
        (e.h_deg hb)).cast (by omega))
  · intro _ _ _ _ h h'; rw [map_add]; exact h.add h'

theorem hd (z) :
    k d e x ((T D E x).d z) = z - inc d e x (pr d e x z) - (T D E x).d (k d e x z) := by
  induction z using DG.tensor.induction with
  | tmul a b =>
    simp [d.hd,e.hd]
    have alg {M : Type} [AddCommGroup M] (w x y z u v t : M) :
        w - x - y + -z + (u + (x - v - t)) = w - v - (y + -u + (z+t)) := by abel
    exact alg ..
  | add _ _ h h' =>
    simp [h,h']
    rw [sub_add_sub_comm,sub_add_sub_comm]

theorem pη (z) : pr d e x (inc d e x z) = z := by
  induction z using DG.tensor.induction with
  | tmul => simp
  | add _ _ h h' => simp [h,h']

theorem ph (z) : pr d e x (k d e x z) = 0 := by
  induction z using DG.tensor.induction with
  | tmul => simp
  | add _ _ h h' => simp [h,h']

theorem hη (z) : k d e x (inc d e x z) = 0 := by
  induction z using DG.tensor.induction with
  | tmul => simp
  | add _ _ h h' => simp [h,h']

theorem hh (z) : k d e x (k d e x z) = 0 := by
  induction z using DG.tensor.induction with
  | tmul => simp
  | add _ _ h h' => simp [h,h']

end Tensor

variable (d : DR A D) (e : DR B E)

/-- Tensor of stalk deformations with ordered contraction. -/
def tensor : DR (tensor ℤ A B) (tensor ℤ D E) where
  η := tensor.map₀ d.η e.η (.id ℤ) d.η.linear_int e.η.linear_int
  p := Tensor.pr d e
  h := Tensor.k d e
  ofDeg := Tensor.ofDeg d e
  pη := Tensor.pη d e
  ph := Tensor.ph d e
  hη := Tensor.hη d e
  hh := Tensor.hh d e
  hd := Tensor.hd d e

theorem tensor_η (x a b) :
    (d.tensor e).η x (tmul ℤ A B x a b) = tmul ℤ D E x (d.η x a) (e.η x b) :=
  Tensor.inc_τ d e x a b

theorem tensor_p (x a b) :
    (d.tensor e).p x (tmul ℤ D E x a b) = tmul ℤ A B x (d.p x a) (e.p x b) :=
  Tensor.pr_τ d e x a b

theorem tensor_h (x a b) :
    (d.tensor e).h x (tmul ℤ D E x a b) = tmul ℤ D E x (d.h x a) b +
      tmul ℤ D E x (d.η x (d.p x ((D.stalk x).odd a))) (e.h x b) :=
  Tensor.k_τ d e x a b

end DR

namespace Box

variable {g : DR C F} (H : Box g) (d : DR A D) (e : DR B E) (p : A.Pair B C)

/-- Universal extension of pairings. -/
@[no_expose]
def liftPair : D.Pair E F :=
  (tmul ℤ D E).post (H.lift (d.tensor e) (p.liftTensor p.balanced_int))

theorem p_liftPair (x a b) :
    g.p x (H.liftPair d e p x a b) = p x (d.p x a) (e.p x b) := by
  rw [liftPair,Pair.post_apply,DG.Pair.post_apply,p_lift,DR.tensor_p,Pair.liftTensor_tmul]

theorem h_liftPair (x a b) :
    g.h x (H.liftPair d e p x a b) =
      H.liftPair d e p x (d.h x a) b +
      H.liftPair d e p x (d.η x (d.p x ((D.stalk x).odd a))) (e.h x b) := by
  rw [liftPair,Pair.post_apply,DG.Pair.post_apply,h_lift,DR.tensor_h,map_add]
  rfl

theorem liftPair_η (x a b) :
    H.liftPair d e p x (d.η x a) (e.η x b) = g.η x (p x a b) := by
  rw [liftPair,Pair.post_apply,DG.Pair.post_apply,← DR.tensor_η,lift_η,Pair.liftTensor_tmul]

theorem eq_liftPair (q : D.Pair E F)
    (hp : ∀ x a b, g.p x (q x a b) = p x (d.p x a) (e.p x b))
    (hh : ∀ x a b, g.h x (q x a b) =
      q x (d.h x a) b + q x (d.η x (d.p x ((D.stalk x).odd a))) (e.h x b)) :
    q = H.liftPair d e p := by
  ext x a b; revert x a b
  refine H.sameBinary D (CMap.id X) E (CMap.id X) q.good (H.liftPair d e p).good ?_ ?_
  · intros; rw [hp,p_liftPair]
  · intro x r ih a b; rw [hh,h_liftPair,map_add,map_add,ih,ih]

end Box

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
