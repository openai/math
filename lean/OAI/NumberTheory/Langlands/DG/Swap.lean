module

public import OAI.NumberTheory.Langlands.DG.Shape.Hom.TensorMap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Tensor symmetry for shapes.
-/

section
variable {A B : Gr} {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Insert a Koszul sign. -/
def koszul (f : A →ₗ[ℚ] B →ₗ[ℚ] V) : A →ₗ[ℚ] B →ₗ[ℚ] V :=
  Gr.lift fun n => f.compl₁₂ (A.piece n).subtype (B.signs n)

theorem koszul_apply (f : A →ₗ[ℚ] B →ₗ[ℚ] V) {n m} {x y}
    (hx : Deg n x) (hy : Deg m y) :
    koszul f x y = sign (n*m) • f x y := by
  rw [koszul,Gr.lift_apply _ hx]
  change f x ((B.signs n) y) = _
  rw [Gr.signs_apply _ hy,map_smul]
end

namespace Ch

def swap (A B : Ch) : Chain (A.tensor B) (B.tensor A) :=
  Chain.tensorLift (koszul Gr.pair.flip)
    (by
      intro n x hx m y hy
      rw [koszul_apply _ hx hy,add_comm]
      exact (hy.pair hx).smul _)
    (by
      intro n x hx m y hy
      rw [koszul_apply _ hx hy,koszul_apply _ hx.d hy,koszul_apply _ hx hy.d,
        map_smul,LinearMap.flip_apply,d_pair _ _ hy,
        smul_add,smul_smul,smul_smul,add_mul,mul_add,mul_one,one_mul,sign_add,sign_add,
        mul_comm (sign (n*m)) (sign n), ←mul_assoc (sign n),sign_sq,one_mul,add_comm]
      rfl)

end Ch

namespace Shape.Box
variable (K L : Shape)

abbrev swapData : (pre K L).HomData (pre L K) where
  obj i := (i.2,i.1)
  map := Ch.swap _ _

variable {K L} {i j : K.Obj} {r s : L.Obj}

theorem swapData_pair {a : K.edge i j} {b : L.edge r s} {n m}
    (ha : Deg n a) (hb : Deg m b) :
    (swapData K L).map (pair K L a b) = sign (n*m) • pair L K b a :=
  (Gr.combine_pair (koszul Gr.pair.flip) a b).trans (koszul_apply _ ha hb)

theorem swapData_shuffle {u : K.duo i j} {v : L.duo r s} {n m}
    (hu : Deg n u) (hv : Deg m v) :
    (swapData K L).duoMap (shuffle K L u v) =
      sign (n*m) • shuffle L K v u := by
  induction hu using Gr.duo_deg_induction with
  | zero =>
    rw [map_zero,LinearMap.zero_apply,map_zero,map_zero,smul_zero]
  | add _ _ _ _ _ h k => rw [map_add,LinearMap.add_apply,map_add,h,k,map_add,smul_add]
  | join _ p x hx q y hy =>
    induction hv using Gr.duo_deg_induction with
    | zero =>
      rw [map_zero,map_zero,map_zero,LinearMap.zero_apply,smul_zero]
    | add _ _ _ _ _ h k => rw [map_add,map_add,h,k,map_add,LinearMap.add_apply,smul_add]
    | join _ t z hz w a ha =>
      rw [shuffle_join hy hz,shuffle_join ha hx,map_smul,
        PreShape.HomData.duoMap_join,swapData_pair hx hz,swapData_pair hy ha,
        map_smul,map_smul,LinearMap.smul_apply,smul_smul,smul_smul,smul_smul]

      rw [show (p+q)*(t+w)=q*t+q*w+p*t+w*p by ring,sign_add,
        mul_assoc _ (sign (w*p)),sign_sq,mul_one,sign_add,sign_add]

abbrev swapRaw (K L : Shape) : (pre K L).Hom (pre L K) where
  toHomData := swapData K L
  map_point := by
    rintro ⟨i,r⟩
    exact (swapData_pair (K.deg_point i) (L.deg_point r)).trans
      (by rw [zero_mul,sign_zero,one_smul])
  map_eps := by
    rintro ⟨i,r⟩ ⟨j,s⟩ z
    induction z using Gr.tensor_induction with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add]
    | pair n _ ha _ _ hb =>
      rw [swapData_pair ha hb,map_smul,eps_pair,eps_pair]
      by_cases h : n = 0
      · rw [h,zero_mul,sign_zero,one_smul,mul_comm]
      · rw [K.eps_deg h ha,mul_zero,smul_zero,zero_mul]
  map_delta := by
    rintro ⟨i,r⟩ ⟨j,s⟩ z
    induction z using Gr.tensor_induction with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | pair _ _ ha _ _ hb =>
      rw [swapData_pair ha hb,map_smul,delta_pair,delta_pair,
        swapData_shuffle (K.delta.deg ha) (L.delta.deg hb)]

end Shape.Box

namespace Shape
open Box

variable {K L : Shape}

theorem swapMarked {i j} (a : (K.tensor L).edge i j)
    (h : (K.tensor L).marked a) : (L.tensor K).marked ((swapData K L).map a) := by
  cases h with
  | left r h =>
    rw [swapData_pair (K.arrow h).deg (L.deg_point r),mul_zero,sign_zero,one_smul]
    exact Mark.right r h
  | right i h =>
    rw [swapData_pair (K.deg_point i) (L.arrow h).deg,zero_mul,sign_zero,one_smul]
    exact Mark.left i h

/-- Symmetry of the tensor product. -/
@[reducible] def swap (K L : Shape) : (K.tensor L).Hom (L.tensor K) :=
  .ofMarked (swapRaw K L) swapMarked

theorem swap_pair {i j r s} {a : K.edge i j} {b : L.edge r s} {n m}
    (ha : Deg n a) (hb : Deg m b) :
    (K.swap L).map (pair K L a b) = sign (n*m) • pair L K b a :=
  swapData_pair ha hb

theorem swap_swap (K L : Shape) :
    (L.swap K).comp (K.swap L) = .id _ := by
  refine Hom.ext (fun _ => rfl) ?_
  rintro ⟨i,r⟩ ⟨j,s⟩ z
  apply heq_of_eq
  change (L.swap K).map ((K.swap L).map z) = z
  induction z using Gr.tensor_induction with
  | add _ _ h k => rw [map_add,map_add,h,k]
  | pair n _ ha m _ hb =>
    rw [swap_pair ha hb,map_smul,swap_pair hb ha,
      smul_smul,mul_comm n m,sign_sq,one_smul]

theorem swap_inl (K : Shape) (i : L.Obj) :
    (K.swap L).comp (K.inl i) = K.inr i := by
  refine Hom.ext (fun _ => rfl) ?_
  intro _ _ a
  apply heq_of_eq
  change (K.swap L).map (pair K L a (L.point i)) = pair L K (L.point i) a
  induction a using Gr.induction with
  | add _ _ h k => rw [map_add,LinearMap.add_apply,map_add,h,k,map_add]
  | pure _ _ ha => rw [swap_pair ha (L.deg_point _),mul_zero,sign_zero,one_smul]

theorem swap_inr (L : Shape) (i : K.Obj) :
    (K.swap L).comp (L.inr i) = L.inl i := by
  refine Hom.ext (fun _ => rfl) ?_
  intro _ _ a
  apply heq_of_eq
  change (K.swap L).map (pair K L (K.point i) a) = pair L K a (K.point i)
  induction a using Gr.induction with
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,LinearMap.add_apply]
  | pure _ _ ha => rw [swap_pair (K.deg_point _) ha,zero_mul,sign_zero,one_smul]

theorem swap_tensor {K' L'} (f : K.Hom K') (g : L.Hom L') :
    (K'.swap L').comp (f.tensor g) = (g.tensor f).comp (K.swap L) := by
  refine Hom.ext (fun _ => rfl) ?_
  rintro ⟨i,r⟩ ⟨j,s⟩ z
  apply heq_of_eq
  change (K'.swap L').map ((f.tensor g).map z) = (g.tensor f).map ((K.swap L).map z)
  induction z using Gr.tensor_induction with
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]

  | pair _ a ha _ b hb =>
    rw [swap_pair ha hb,map_smul,Hom.tensor_pair,Hom.tensor_pair]
    exact swap_pair (f.map.deg ha) (g.map.deg hb)

end Shape
end OAI.NumberTheory.Langlands.DG
