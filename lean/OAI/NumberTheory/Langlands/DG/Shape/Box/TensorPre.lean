module

public import OAI.NumberTheory.Langlands.DG.GMat.MatrixPair
public import OAI.NumberTheory.Langlands.DG.DegInd

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Shape.Box

open GMat

variable (K L : Shape)

abbrev edge (i j : K.Obj × L.Obj) : Ch := (K.edge i.1 j.1).tensor (L.edge i.2 j.2)
abbrev duo (i j : K.Obj × L.Obj) : Ch := Ch.duo (fun k => edge K L k j) (edge K L i)
abbrev join {i j k} : edge K L j k →ₗ[ℚ] edge K L i j →ₗ[ℚ] duo K L i k :=
  Ch.joinDuo (fun j => edge K L j k) (edge K L i) j

abbrev pair {i k r t} : K.edge i k →ₗ[ℚ] L.edge r t →ₗ[ℚ] edge K L (i,r) (k,t) :=
  Gr.pair

abbrev mat : GMat (K.Obj × L.Obj) := fun i j => edge K L i j

def basicPair : Pair K.mat L.mat (mat K L) := ⟨pair K L⟩

def shuffle {i k r t} : K.duo i k →ₗ[ℚ] L.duo r t →ₗ[ℚ] duo K L (i,r) (k,t) :=
  ((basicPair K L).prod (basicPair K L)).pair

variable {K L} {i j k : K.Obj} {r s t : L.Obj}

theorem shuffle_join {a : K.edge j k} {b : K.edge i j}
    {x : L.edge s t} {y : L.edge r s} {m n}
    (hb : Deg m b) (hx : Deg n x) :
    shuffle K L (K.join a b) (L.join x y) =
      sign (m*n) • join K L (pair K L a x) (pair K L b y) :=
  Pair.prod_pair (basicPair K L) (basicPair K L) hb hx a y

theorem deg_shuffle {m n} {a : K.duo i k} {x : L.duo r t}
    (ha : Deg m a) (hx : Deg n x) :
    Deg (m+n) (shuffle K L a x) := by
  induction ha using Gr.duo_deg_induction with
  | zero => rw [LinearMap.map_zero]; exact Deg.zero _ _
  | add _ _ _ _ _ h k =>
    rw [map_add,LinearMap.add_apply]
    exact h.add k
  | join j u a ha m b hb =>
    induction hx using Gr.duo_deg_induction with
    | zero => rw [LinearMap.map_zero]; exact Deg.zero _ _
    | add _ _ _ _ _ h k => rw [map_add]; exact h.add k
    | join s n x hx v y hy =>
      rw [shuffle_join hb hx,show u+m+(n+v)=u+n+(m+v) by omega]
      apply Deg.smul
      exact Gr.deg_joinDuo
        (A := fun z => edge K L z (k,t)) (B := fun z => edge K L (i,r) z) (j,s) (ha.pair hx) (hb.pair hy)

theorem d_join {a : K.edge j k} (b : K.edge i j) {u} (ha : Deg u a) :
    (K.duo _ _).d (K.join a b) =
      K.join ((K.edge _ _).d a) b + sign u • K.join a ((K.edge _ _).d b) :=
  Ch.d_joinDuo (fun j => K.edge j k) (K.edge i) j ha b

private theorem sign_rearrange {V : Type} [AddCommGroup V] [Module ℚ V]
    (u m n : ℤ) (a b x y : V) :
    sign (m*n) • ((a + sign u • x) + sign (u+n) • (b + sign m • y)) =
      (sign (m*n) • a + sign u • sign ((m+1)*n) • b)
      + sign (u+m) • (sign (m*(n+1)) • x + sign n • sign (m*n) • y) := by
  simp only [smul_add,smul_smul,add_mul,mul_add,mul_one,one_mul,sign_add]
  have h : sign u * sign m * (sign (m*n) * sign m) = sign (m*n) * sign u := by
    calc
      _ = sign (m*n) * sign u * (sign m * sign m) := by ring
      _ = _ := by rw [sign_sq,mul_one]
  rw [h]
  ring_nf
  abel

theorem d_pair {a : K.edge i k} (x : L.edge r t) {m} (ha : Deg m a) :
    (edge K L (i,r) (k,t)).d (pair K L a x) =
      pair K L ((K.edge _ _).d a) x + sign m • pair K L a ((L.edge _ _).d x) :=
  Ch.d_pair _ _ ha x

theorem d_join₂ {i j k} {x : edge K L j k} (y : edge K L i j) {m} (hx : Deg m x) :
    (duo K L i k).d (join K L x y) =
      join K L ((edge K L j k).d x) y + sign m • join K L x ((edge K L i j).d y) :=
  Ch.d_joinDuo (fun j => edge K L j k) (edge K L i) j hx y

theorem d_shuffle_pair
    {u m n} {a : K.edge j k} {b : K.edge i j} {x : L.edge s t}
    (ha : Deg u a) (hb : Deg m b) (hx : Deg n x) (y : L.edge r s) :
    (duo K L _ _).d (shuffle K L (K.join a b) (L.join x y)) =
      shuffle K L ((K.duo _ _).d (K.join a b)) (L.join x y) +
        sign (u+m) • shuffle K L (K.join a b) ((L.duo _ _).d (L.join x y)) := by
  rw [d_join _ ha,d_join _ hx,
      map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
      shuffle_join hb hx,shuffle_join hb hx,shuffle_join hb.d hx,
      shuffle_join hb hx.d,shuffle_join hb hx]
  have hp : Deg (u+n) (pair K L a x) := ha.pair hx
  rw [map_smul,d_join₂ _ hp,d_pair _ ha,d_pair _ hb,
      map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  exact sign_rearrange ..

theorem d_shuffle {m} {a : K.duo i k} (ha : Deg m a) (x : L.duo r t) :
    (duo K L _ _).d (shuffle K L a x) =
      shuffle K L ((K.duo _ _).d a) x +
        sign m • shuffle K L a ((L.duo _ _).d x) := by
  induction ha using Gr.duo_deg_induction with
  | zero =>
    rw [LinearMap.map_zero,LinearMap.zero_apply,map_zero,map_zero,
        LinearMap.map_zero,LinearMap.zero_apply,LinearMap.zero_apply,smul_zero,add_zero]
  | add _ _ _ _ _ h k =>
    rw [map_add,LinearMap.add_apply,map_add,h,k,map_add,map_add,
      LinearMap.add_apply,LinearMap.add_apply,smul_add]
    exact add_add_add_comm ..
  | join _ _ _ ha _ _ hb =>
    induction x using Gr.duo_induction with
    | zero => rw [map_zero,map_zero,map_zero,map_zero,map_zero,smul_zero,add_zero]
    | add _ _ h k =>
      rw [map_add,map_add,h,k,map_add,map_add,map_add,smul_add]
      exact add_add_add_comm ..
    | join _ _ _ hx => exact d_shuffle_pair ha hb hx _

end Shape.Box
end OAI.NumberTheory.Langlands.DG
