module

public import OAI.NumberTheory.Langlands.DG.Cochain

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Shape

variable {K : Shape} {D : DGCat} {f g h : K.Obj → D.Obj}

def cross (n : ℤ) (y : K.Co D g h) (x : K.Co D f g) (i k : K.Obj) :
    K.duo i k →ₗ[ℚ] D.hom (f i) (h k) :=
  Gr.foldDuo fun j =>
    D.comp.compl₁₂ (val y ∘ₗ (K.edge j k).signs n) (val x)

@[simp] theorem cross_join (n) (y : K.Co D g h) (x : K.Co D f g) {i j k}
    (a : K.edge j k) (b : K.edge i j) :
    cross n y x i k (K.join a b) =
      D.comp (val y ((K.edge _ _).signs n a)) (val x b) := by
  unfold cross PreShape.join Ch.joinDuo
  rw [Gr.fold_joinDuo]; rfl

theorem cross_deg (n) {s t} {y : K.Co D g h} {x : K.Co D f g}
    (hy : Deg s y) (hx : Deg t x) (i k) :
    OfDeg (s+t) (cross n y x i k) := by
  apply Gr.foldDuo_ofDeg
  intro j p a ha q b hb
  change Deg _ (D.comp (val y ((K.edge j k).signs _ a)) (val x b))
  rw [Gr.signs_apply _ ha, show s+t+(p+q)=s+p+(t+q) by omega]
  exact D.comp_deg (hy.val (ha.smul _)) (hx.val hb)

theorem duo_ext {i k} {V : Type*} [AddCommGroup V] [Module ℚ V]
    {u v : K.duo i k →ₗ[ℚ] V}
    (h : ∀ j (a : K.edge j k) (b : K.edge i j), u (K.join a b) = v (K.join a b)) :
    u = v := by
  apply LinearMap.ext
  intro z
  induction z using Gr.duo_induction with
  | zero => exact (map_zero u).trans (map_zero v).symm
  | join => apply h
  | add _ _ h k => rw [map_add,map_add,h,k]

def crossL (n : ℤ) (x : K.Co D f g) (i k) :
    K.Co D g h →ₗ[ℚ] K.duo i k →ₗ[ℚ] D.hom (f i) (h k) where
  toFun y := cross n y x i k
  map_add' := by
    intro y y'
    apply duo_ext
    intro j a b
    simp
    repeat rw [cross_join]
    simp
  map_smul' := by
    intro q y
    apply duo_ext
    intro j a b
    simp
    repeat rw [cross_join]
    simp

def starL (n) (x : K.Co D f g) (hx : Deg n x) :
    K.Co D g h →ₗ[ℚ] K.Co D f h :=
  coMap (fun i k => (crossL n x i k).compl₂ K.delta.val) n (by
    intro m y hy i k t z hz
    rw [add_comm n m]
    exact cross_deg n hy hx i k (K.delta.deg hz))

theorem val_starL (n) (x : K.Co D f g) (hx : Deg n x) (y : K.Co D g h)
    {i k} (a : K.edge i k) :
    val (starL n x hx y) a = cross n y x i k (K.delta a) := rfl

theorem cross_add_right (n) (y : K.Co D g h) (x x' : K.Co D f g) (i k) :
    cross n y (x+x') i k = cross n y x i k + cross n y x' i k := by
  apply duo_ext
  intro j a b
  rw [LinearMap.add_apply,cross_join,cross_join,cross_join]
  simp

theorem cross_smul_right (n) (y : K.Co D g h) (q : ℚ) (x : K.Co D f g) (i k) :
    cross n y (q • x) i k = q • cross n y x i k := by
  apply duo_ext
  intro j a b
  rw [LinearMap.smul_apply,cross_join,cross_join]
  simp

set_option backward.isDefEq.respectTransparency.types false in
def pieceStar (n : ℤ) :
    (K.Co D f g).piece n →ₗ[ℚ] K.Co D g h →ₗ[ℚ] K.Co D f h where
  toFun x := starL n x.1 x.2
  map_add' := by
    intro x x'
    ext y
    rw [LinearMap.add_apply]
    apply ext_co
    intro i k a
    rw [map_add,LinearMap.add_apply,val_starL,val_starL,val_starL,Submodule.coe_add,
      cross_add_right,LinearMap.add_apply]
  map_smul' := by
    intro q x
    ext y
    rw [LinearMap.smul_apply]
    apply ext_co
    intro i k a
    rw [map_smul, LinearMap.smul_apply,val_starL,val_starL, SetLike.val_smul,
      cross_smul_right,LinearMap.smul_apply]
    rfl

/-- Convolution product. -/
def conv : K.Co D g h →ₗ[ℚ] K.Co D f g →ₗ[ℚ] K.Co D f h :=
  (Gr.lift pieceStar).flip

theorem val_conv (y : K.Co D g h) {n} {x : K.Co D f g} (hx : Deg n x) {i k}
    (a : K.edge i k) :
    val (conv y x) a = cross n y x i k (K.delta a) := by
  rw [conv,LinearMap.flip_apply,Gr.lift_apply _ hx]; rfl

theorem conv_deg {m n} {y : K.Co D g h} {x : K.Co D f g} (hy : Deg m y) (hx : Deg n x) :
    Deg (m+n) (conv y x) := by
  apply deg_co.mpr
  intro i k t a ha
  rw [val_conv y hx]
  exact cross_deg n hy hx i k (K.delta.deg ha)

@[simp] theorem conv_point (y : K.Co D g h) (x : K.Co D f g) (i) :
    val (conv y x) (K.point i) =
      D.comp (val y (K.point i)) (val x (K.point i)) := by
  induction x using Gr.induction with
  | pure n x hx =>
    rw [val_conv y hx,K.delta_point,cross_join,Gr.signs_apply _ (K.deg_point i)]
    simp
  | add _ _ h k =>
    rw [map_add,map_add,LinearMap.add_apply,h,k,map_add,LinearMap.add_apply,map_add]

end Shape
end OAI.NumberTheory.Langlands.DG
