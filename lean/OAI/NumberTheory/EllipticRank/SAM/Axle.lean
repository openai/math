module
public import OAI.NumberTheory.EllipticRank.SAM.Fill
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Pack
public import OAI.NumberTheory.RankCircuits.Flags.Via
public import OAI.NumberTheory.RankCircuits.HX.Join

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Flag
variable {X Y : C.Obj} {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}
variable {l : Legal A} {x y : ∀ i, (A i).Flag} {lx : Legal x} {ly : Legal y}

theorem via_eval (i) : (Flag.pi x l lx).Via (Hom.eval A i) (x i) := by
  intro t; rw [Hom.image_le]
  intro _ _ h; rw [Hom.mem_preimage,Hom.eval_apply]; exact Sub.eval_mem h i

theorem via_single (i) : (x i).Via (Hom.single A i) (Flag.pi x l lx) := by
  intro t; rw [Hom.image_le,cut_pi,Hom.preimage_single_pi]

theorem plus_pi : Flag.pi x l lx + Flag.pi y l ly = Flag.pi (fun i => x i + y i) l := by
  apply le_antisymm
  · intro t; refine Sub.le_iff.mpr fun _ h => ?_
    rw [cut_pi,Sub.mem_pi]; intro i
    rw [←Hom.eval_apply]
    exact ((via_eval i).plus (via_eval i)) t (Hom.mem_image_of_mem _ h)
  · intro t
    rw [cut_pi,Sub.pi_eq_join]
    refine Sub.join_le ?_
    intro i; exact ((via_single i).plus (via_single i)) t

theorem via_sum {x : X.Flag} {y : Y.Flag} {f : I → (X ⟶ₕ Y)}
    (h : ∀ i, x.Via (f i) y) (lf : Legal f := by legal) :
    x.Via (∑ₕ i, f i) y := by
  intro t; rw [Hom.image_le]
  refine Sub.le_iff.mpr fun _ hx => ?_
  rw [Hom.mem_preimage,Hom.sum_apply]
  exact Sub.sum_mem _ fun i => h i t (Hom.mem_image_of_mem _ hx)

theorem via_copi {f : ∀ i, (A i) ⟶ₕ Y} {g : Y.Flag}
    (h : ∀ i, (x i).Via (f i) g) (lf : Legal f := by legal) :
    (Flag.pi x l lx).Via (Hom.copi f) g := by
  intro t; rw [cut_pi,Hom.image_copi_pi]; exact Sub.join_le fun i => h i t

theorem Axis.pi (h : ∀ i, Axis (x i) (y i)) : Axis (Flag.pi x l lx) (Flag.pi y l ly) := by
  rw [Axis,plus_pi]
  simp only [fun i => (h i).add,pi_zero]

theorem leak_fee {X : V.Flag} {y : Y.Flag} {f : V ⟶ₕ Y}
    {e : ℝˢ} {m : G.Mod e}
    (h : (X.shift (-e) m.neg).Via f y) (n : 0 ≤ e) :
    X.leak f y ≤ G.res e * V.dim := by
  apply (X.leak_triangle f y (X.shift (-e) m.neg) y).trans
  rw [h.leak,over_self,add_zero,add_zero]
  conv_rhs => rw [←max_eq_left (show 0 ≤ G.res e by rtrop)]
  exact over_le_of_le_shift (ma:=m) (by simp)

variable (x y z : V.Flag) (a b : ℝˢ) (m : G.Mod a) (n : G.Mod b)

theorem add_shift : x + y.shift a m = (x+y).shift a m := by
  rw [plus_comm,shift_add,y.plus_comm]

theorem cancel_shift : x.shift a m + y.shift (-a) m.neg = x + y := by
  rw [shift_add,add_shift,shift_shift]; simp

theorem cancel_ring :
    ringBack (x.shift a m) (y.shift (-a) m.neg) z = ringBack x y z := by
  rw [ringBack,add_shift z,cancel_shift]; rfl

end OAI.NumberTheory.EllipticRank.SAM
