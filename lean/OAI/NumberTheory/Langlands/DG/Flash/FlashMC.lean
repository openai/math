module

public import OAI.NumberTheory.Langlands.DG.Flash
public import OAI.NumberTheory.Langlands.DG.Diag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Flash

open _root_.CategoryTheory Limits Vec Shape

variable (K : Shape) {i j : K.Obj}

def raw (i j) : K.edge i j →ₗ[ℚ] disk K i →ₗ[ℚ] disk K j where
  toFun a := (port K i).smulRight (flash K i j a)
  map_add' a b := LinearMap.ext (fun x => by simp [smul_add])
  map_smul' q a := LinearMap.ext (fun x => by simp [smul_comm (port K i x) q])

theorem raw_deg (i j n) (a) (h : Deg n a) : OfDeg (1+n) (raw K i j a) := by
  intro m x hx
  change Deg _ (port K i x • flash K i j a)
  by_cases e : m = -1
  · rw [show 1+n+m = n by omega]
    exact (flash_deg K h).smul _
  · rw [port_deg K e hx,zero_smul]
    exact .zero ..

def tau : K.Co vec (disk K) (disk K) :=
  mkCo (fun {i j} => Gr.curry (raw K i j) 1 (raw_deg K i j)) 1
    (fun i j _ _ h => Gr.deg_hom_iff.mpr (raw_deg K i j _ _ h))

theorem deg : Deg 1 (tau K) :=
  deg_co.mpr fun {_ _ _ _} h => Gr.deg_hom_iff.mpr (raw_deg K _ _ _ _ h)

theorem eval (a : K.edge i j) (x) :
    act (val (tau K) a) x = port K i x • flash K i j a := rfl

theorem d_val (a : K.edge i j) :
    (vec.hom _ _).d (val (tau K) a) = -val (tau K) ((K.edge i j).d a) := by
  induction a using Gr.induction with
  | pure _ a h =>
    apply Vec.ext
    intro x
    rw [act_d ((deg K).val h),eval,eval,port_d,zero_smul,smul_zero,sub_zero,
      map_neg,LinearMap.neg_apply,eval,map_smul,flash_d,smul_neg]
  | add _ _ h g =>
    rw [map_add,map_add,map_add,map_add,neg_add,h,g]

theorem cross_zero (i j) : cross 1 (tau K) (tau K) i j = 0 := by
  apply duo_ext
  intro k a b
  apply Vec.ext
  intro x
  rw [cross_join,act_comp,eval _ b,eval,map_smul,flash_port,smul_zero,zero_smul,
    LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

theorem eqn :
    (K.Co vec _ _).d (tau K) + conv (tau K) (tau K) = 0 := by
  apply ext_co
  intro i j a
  rw [map_add,LinearMap.add_apply,val_d (deg K),d_val,val_conv _ (deg K),
    cross_zero,sign_one,neg_smul,one_smul,sub_self,zero_add,map_zero]
  rfl

def test : Diag K vec where
  obj := disk K
  tau := tau K
  deg := deg K
  eqn := eqn K
  point i := Vec.ext fun _ => by rw [eval,flash_point,smul_zero,map_zero,LinearMap.zero_apply]
  mark a h :=
    ⟨⟨_, (deg K).val (K.arrow h).deg,by
      change (vec.hom _ _).d (val (tau K) a) = 0
      rw [d_val,(K.arrow h).d,map_zero,neg_zero]⟩,
      rfl,(zero_disk K _).isIso (zero_disk K _) _⟩

theorem detect (a : K.edge i j) (h : K.eps a = 0) (e : (test K).on a = 0) : a = 0 := by
  apply flash_zero K a h
  obtain ⟨x,hx⟩ := port_one K i
  have s := eval K a x
  change val (tau K) a = 0 at e
  rw [hx,one_smul,e,map_zero,LinearMap.zero_apply] at s
  exact s.symm

end Flash
end OAI.NumberTheory.Langlands.DG
