module
public import OAI.NumberTheory.EllipticRank.XTR.Cube
public import OAI.NumberTheory.RankCircuits.Flags.Pi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Flag
variable {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}
variable {x y : ∀ i, (A i).Flag} {l : Legal A} {lx : Legal x} {ly : Legal y}

theorem d_sq_pi : (pi x l lx).d (pi y l ly)^2 = Scale.sum fun i => (x i).d (y i)^2 := by
  rw [d_sq_pair,pair_pi,pair_pi,pair_pi]
  focus_sum; intro; rw [d_sq_pair]

theorem pi_const (a ma) :
    pi (fun i => (A i).const a ma) l = (Obj.pi A).const a ma := by
  ext1 t
  simp only [cut_pi,cut_const]
  by_cases h : t ≤ a <;> simp (disch := legal) [h]
  exact Sub.pi_top l
theorem pi_zero : pi (A:=A) (fun _ => 0) l = 0 := pi_const ..

theorem shift_pi (a ma) :
    (pi x l lx).shift a ma = pi (fun i => (x i).shift a ma) l := by ext1 t; simp

theorem sup_pi : pi x l lx ⊔ pi y l ly = pi (fun i => x i ⊔ y i) l := by
  ext1 t; simp only [cut_pi,cut_sup]; exact (Sub.pi_sup ..).symm

theorem tail_sq_pi (r) :
    (pi x l lx).tail (pi y l ly) r ^ 2 = Scale.sum fun i => (x i).tail (y i) r ^ 2 := by
  simp only [tail_eq_val,shift_pi,sup_pi,d_sq_pi]

theorem excess_pi (r) :
    (pi x l lx).excess (pi y l ly) r = Scale.sum fun i => (x i).excess (y i) r := by
  unfold excess
  rw [tail_sq_pi,tail_sq_pi]
  focus_sum; intro; rfl

variable {z w : ∀ i, (A i).Flag} {lz : Legal z} {lw : Legal w}
theorem quadGap_pi :
    (pi x l lx).quadGap (pi y l ly) (pi z l lz) (pi w l lw) =
      Scale.sum fun i => (x i).quadGap (y i) (z i) (w i) := by
  simp only [quadGap,d_sq_pi]
  focus_sum; intro; rfl

end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
