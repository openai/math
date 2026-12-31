module

public import OAI.NumberTheory.Langlands.DG.Shape.Box.TensorPre

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Shape.Box
open GMat

variable (K L : Shape)

def counit {i k r t} : edge K L (i,r) (k,t) →ₗ[ℚ] ℚ :=
  Gr.combine ((LinearMap.lsmul ℚ ℚ).compl₁₂ K.eps L.eps)

def delta {i k r t} : Chain (edge K L (i,r) (k,t)) (duo K L (i,r) (k,t)) :=
  Chain.tensorLift ((shuffle K L).compl₁₂ K.delta.val L.delta.val)
    (fun _ _ ha _ _ hx => deg_shuffle (K.delta.deg ha) (L.delta.deg hx))
    (by
      intro m a ha _ x _
      have h := d_shuffle (K.delta.deg ha) (L.delta x)
      rw [K.delta.d,L.delta.d] at h
      exact h)

abbrev pre : PreShape where
  Obj := K.Obj × L.Obj
  edge := edge K L
  point i := pair K L (K.point i.1) (L.point i.2)
  eps := counit K L
  delta := delta K L

variable {K L} {i k : K.Obj} {r t : L.Obj}

theorem eps_pair (a : K.edge i k) (x : L.edge r t) :
    (pre K L).eps (pair K L a x) = K.eps a * L.eps x :=
  Gr.combine_pair ((LinearMap.lsmul ℚ ℚ).compl₁₂ K.eps L.eps) a x

theorem delta_pair (a : K.edge i k) (x : L.edge r t) :
    (pre K L).delta (pair K L a x) = shuffle K L (K.delta a) (L.delta x) :=
  Gr.combine_pair ((shuffle K L).compl₁₂ K.delta.val L.delta.val) a x

theorem pres : (basicPair K L).Pres ((basicPair K L).prod (basicPair K L))
    K.dlt L.dlt (pre K L).dlt :=
  fun a x => delta_pair a x

theorem coassoc (K L) : (pre K L).Coassoc := by
  rw [PreShape.coassoc_iff]
  rintro ⟨i,r⟩ ⟨k,t⟩ z
  induction z using Gr.tensor_induction with
  | add _ _ h k => rw [map_add,map_add,map_add,h,k,map_add]
  | pair _ a _ _ x _ =>
    exact (basicPair K L).coassoc_on_pair pres
      (fun h => K.delta.deg h) (fun h => L.delta.deg h)
      (K.coassoc_iff.mp K.coassoc _ _ a) (L.coassoc_iff.mp L.coassoc _ _ x)

theorem delta_point (K L) (i) :
    (pre K L).delta ((pre K L).point i) =
    (pre K L).join ((pre K L).point i) ((pre K L).point i) := by
  obtain ⟨i,r⟩ := i
  change (pre K L).delta (pair K L (K.point i) (L.point r)) = _
  rw [delta_pair,K.delta_point,L.delta_point,
    shuffle_join (K.deg_point _) (L.deg_point _),zero_mul,sign_zero,one_smul]

theorem eps_off {i k} (h : i ≠ k) (z : edge K L i k) :
    (pre K L).eps z = 0 := by
  obtain ⟨i,r⟩ := i
  obtain ⟨k,t⟩ := k
  induction z using Gr.tensor_induction with
  | add _ _ a b => rw [map_add,a,b,add_zero]
  | pair _ a _ _ x _ =>
    rw [eps_pair]
    by_cases e : i = k
    · have : r ≠ t := fun p => h (Prod.ext e p)
      rw [L.eps_off this,mul_zero]
    rw [K.eps_off e,zero_mul]

theorem eps_d {i k} (z : edge K L i k) :
    (pre K L).eps ((edge K L _ _).d z) = 0 := by
  obtain ⟨i,r⟩ := i
  obtain ⟨k,t⟩ := k
  induction z using Gr.tensor_induction with
  | add _ _ a b => rw [map_add,map_add,a,b,add_zero]
  | pair _ a ha _ x _ =>
    rw [d_pair x ha,map_add,map_smul,eps_pair,eps_pair,K.eps_d,L.eps_d,
      zero_mul,mul_zero,smul_zero,add_zero]

theorem eps_wt {i k} (z : edge K L i k) :
    (pre K L).eps ((edge K L _ _).wt z) = 0 := by
  obtain ⟨i,r⟩ := i
  obtain ⟨k,t⟩ := k
  induction z using Gr.tensor_induction with
  | add _ _ a b => rw [map_add,map_add,a,b,add_zero]
  | pair m a ha n x hx =>
    rw [ha.pair hx,map_smul,eps_pair]

    by_cases hm : m = 0
    · by_cases hn : n = 0
      · rw [hm,hn,add_zero,Int.cast_zero,zero_smul]
      · rw [L.eps_deg hn hx,mul_zero,smul_zero]
    · rw [K.eps_deg hm ha,zero_mul,smul_zero]

theorem eps_deg {i k n} (h : n ≠ 0) {z : edge K L i k} (hz : Deg n z) :
    (pre K L).eps z = 0 := by
  have e := eps_wt z
  rw [hz,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast h)

end Shape.Box
end OAI.NumberTheory.Langlands.DG
