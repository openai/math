module

public import OAI.NumberTheory.Langlands.DG.Shape.ProductCo

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Shape

variable {K : Shape} {D : DGCat} {f g h : K.Obj → D.Obj}

theorem cross_d {m n} {y : K.Co D g h} {x : K.Co D f g}
    (hy : Deg m y) (hx : Deg n x) (i k) (z : K.duo i k) :
    (D.hom ..).d (cross n y x i k z) - sign (m+n) • cross n y x i k ((K.duo i k).d z) =
      cross n ((K.Co D _ _).d y) x i k z + sign m • cross (n+1) y ((K.Co D _ _).d x) i k z := by
  induction z using Gr.duo_induction with
  | zero =>
    rw [map_zero,map_zero,map_zero,map_zero,map_zero,map_zero,smul_zero,smul_zero,
      sub_zero,add_zero]
  | add z w h k =>
    rw [map_add,map_add,map_add,map_add,map_add,map_add,smul_add,smul_add,
      add_sub_add_comm,h,k,add_add_add_comm]
  | join j p a ha q b hb =>
    let u := K.join a b
    change (D.hom ..).d (cross n y x i k u) - sign (m+n) • cross n y x i k ((K.duo i k).d u) =
      cross n ((K.Co D _ _).d y) x i k u + sign m • cross (n+1) y ((K.Co D _ _).d x) i k u
    unfold u
    have e : (K.duo i k).d (K.join a b) =
        K.join ((K.edge _ _).d a) b + sign p • K.join a ((K.edge _ _).d b) :=
      Ch.d_joinDuo (fun j => K.edge j k) (K.edge i) j ha b
    rw [e,map_add,map_smul,cross_join,cross_join,cross_join,cross_join,cross_join,
      Gr.signs_apply _ ha,Gr.signs_apply _ ha.d,Gr.signs_apply _ ha,
      val_d hy,val_d hx]

    rw [D.d_comp _ (hy.val (ha.smul _))]
    simp only [map_sub,map_smul,LinearMap.smul_apply,LinearMap.sub_apply,
      smul_sub,smul_add,smul_smul,mul_add,add_mul,mul_one,one_mul,sign_add]

    rw [add_sub_add_comm,
      mul_comm (sign (n*p)) (sign n),
      ←mul_assoc (sign m * sign n),
      mul_assoc (sign m) (sign n) (sign n), sign_sq,mul_one,
      mul_comm (sign (n*p)) (sign p),
      mul_assoc (sign m),mul_assoc (sign m)]

theorem d_conv {m} {y : K.Co D g h} (x : K.Co D f g) (hy : Deg m y) :
    (K.Co D _ _).d (conv y x) =
      conv ((K.Co D _ _).d y) x + sign m • conv y ((K.Co D _ _).d x) := by
  induction x using Gr.induction with
  | pure n x hx =>
    apply ext_co
    intro i k a
    rw [val_d (conv_deg hy hx),val_conv y hx,val_conv y hx,map_add,LinearMap.add_apply,
      map_smul,LinearMap.smul_apply,val_conv y hx.d,val_conv _ hx,
      ← K.delta.d]
    exact cross_d hy hx _ _ _
  | add _ _ p q =>
    rw [map_add,map_add,p,q,map_add,map_add,map_add,smul_add,add_add_add_comm]

end Shape
end OAI.NumberTheory.Langlands.DG
