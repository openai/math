module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.TensorAccess

/-!
# Whiskering, tensor, exchange

* `f ▷ᵐ Y`, `X ◁ᵐ g`: whiskering.
* `f ⊠ᵐ g`: right-whiskered `f`, then left-whiskered `g`.
* The opposite order has a Koszul sign.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open M.Inside

variable {X Y Z U V W : M.Obj}

namespace M

@[no_expose]
def Inside.action : TensorLaws model := exists_tensorLaws.some

/-- Right whiskering. -/
def wr (f : M X Y) (Z : Obj) : M (X.tensor Z) (Y.tensor Z) :=
  model.right Z f

/-- Left whiskering. -/
def wl (Z : Obj) (f : M X Y) : M (Z.tensor X) (Z.tensor Y) :=
  action.left Z f

end M

scoped infixl:91 " ▷ᵐ " => M.wr
scoped infixr:91 " ◁ᵐ " => M.wl

/-- Tensor. -/
def M.tensor (f : M X Y) (g : M U V) : M (X.tensor U) (Y.tensor V) :=
  f ▷ᵐ U ≫ᵐ Y ◁ᵐ g

scoped infixr:90 " ⊠ᵐ " => M.tensor

namespace Dia.Hom

variable {i j : ℤ}

@[simp] lemma m_tensorRight (u : X.Hom Y i) (Z : M.Obj) :
    (u.tensorRight Z).m = u.m ▷ᵐ Z := action.lift_r u Z

@[simp] lemma m_tensorLeft (u : X.Hom Y i) (Z : M.Obj) :
    (u.tensorLeft Z).m = Z ◁ᵐ u.m := action.lift_l u Z

@[simp] lemma m_tensorDeg (u : X.Hom Y i) (v : U.Hom V j) :
    (u.tensorDeg v).m = u.m ⊠ᵐ v.m := by
  rw [M.tensor,← tensorRight_seq_tensorLeft, m_seq,m_tensorRight,m_tensorLeft]

@[simp] lemma m_tensor (u : X ⟶ᵈ Y) (v : U ⟶ᵈ V) : (u.tensor v).m = u.m ⊠ᵐ v.m :=
  m_tensorDeg u v

end Dia.Hom

namespace M

@[simp] lemma id_wr (X Y : Obj) : id X ▷ᵐ Y = id (X.tensor Y) := by
  rw [id,← Dia.Hom.m_tensorRight]; simp

@[simp] lemma wl_id (X Y : Obj) : X ◁ᵐ id Y = id (X.tensor Y) := by
  rw [id,← Dia.Hom.m_tensorLeft]; simp

lemma comp_wr (f : M X Y) (g : M Y Z) (U) :
    (f ≫ᵐ g) ▷ᵐ U = f ▷ᵐ U ≫ᵐ g ▷ᵐ U :=
  action.comp_r f g U

lemma wl_comp (U) (f : M X Y) (g : M Y Z) :
    U ◁ᵐ (f ≫ᵐ g) = U ◁ᵐ f ≫ᵐ U ◁ᵐ g :=
  action.comp_l f g U

@[simp] lemma tensor_id (f : M X Y) (Z) : f ⊠ᵐ id Z = f ▷ᵐ Z := by simp [tensor]
@[simp] lemma id_tensor (Z) (f : M X Y) : id Z ⊠ᵐ f = Z ◁ᵐ f := by simp [tensor]

/-- Right whiskering as linear map. -/
def wrL (Z : Obj) : M X Y →ₗ[ℚ] M (X.tensor Z) (Y.tensor Z) :=
  (model.right Z).toRatLinearMap

/-- Left whiskering as linear map. -/
def wlL (Z : Obj) : M X Y →ₗ[ℚ] M (Z.tensor X) (Z.tensor Y) :=
  (action.left Z).toRatLinearMap

@[simp] lemma wrL_apply (Z) (f : M X Y) : wrL Z f = f ▷ᵐ Z := rfl
@[simp] lemma wlL_apply (Z) (f : M X Y) : wlL Z f = Z ◁ᵐ f := rfl

@[simp] lemma zero_wr (Z) :
    (0 : M X Y) ▷ᵐ Z = 0 :=
  map_zero (wrL Z)

@[simp] lemma add_wr (f f' : M X Y) (Z) :
    (f+f') ▷ᵐ Z = f ▷ᵐ Z + f' ▷ᵐ Z :=
  map_add (wrL Z) f f'

@[simp] lemma neg_wr (f : M X Y) (Z) :
    (-f) ▷ᵐ Z = -(f ▷ᵐ Z) :=
  map_neg (wrL Z) f

@[simp] lemma sub_wr (f f' : M X Y) (Z) :
    (f-f') ▷ᵐ Z = f ▷ᵐ Z - f' ▷ᵐ Z :=
  map_sub (wrL Z) f f'

@[simp] lemma smul_wr (r : ℚ) (f : M X Y) (Z) :
    (r • f) ▷ᵐ Z = r • (f ▷ᵐ Z) :=
  map_smul (wrL Z) r f

@[simp] lemma zsmul_wr (r : ℤ) (f : M X Y) (Z) :
    (r • f) ▷ᵐ Z = r • (f ▷ᵐ Z) :=
  map_zsmul (wrL Z) r f

lemma sum_wr {ι : Type*} (s : Finset ι) (f : ι → M X Y) (Z) :
    (∑ i ∈ s, f i) ▷ᵐ Z = ∑ i ∈ s, (f i) ▷ᵐ Z :=
  map_sum (wrL Z) f s

@[simp] lemma wl_zero (Z) :
    Z ◁ᵐ (0 : M X Y) = 0 :=
  map_zero (wlL Z)

@[simp] lemma wl_add (Z) (f f' : M X Y) :
    Z ◁ᵐ (f+f') = Z ◁ᵐ f + Z ◁ᵐ f' :=
  map_add (wlL Z) f f'

@[simp] lemma wl_neg (Z) (f : M X Y) :
    Z ◁ᵐ (-f) = -(Z ◁ᵐ f) :=
  map_neg (wlL Z) f

@[simp] lemma wl_sub (Z) (f f' : M X Y) :
    Z ◁ᵐ (f-f') = Z ◁ᵐ f - Z ◁ᵐ f' :=
  map_sub (wlL Z) f f'

@[simp] lemma wl_smul (Z) (r : ℚ) (f : M X Y) :
    Z ◁ᵐ (r • f) = r • (Z ◁ᵐ f) :=
  map_smul (wlL Z) r f

@[simp] lemma wl_zsmul (Z) (r : ℤ) (f : M X Y) :
    Z ◁ᵐ (r • f) = r • (Z ◁ᵐ f) :=
  map_zsmul (wlL Z) r f

lemma wl_sum (Z) {ι : Type*} (s : Finset ι) (f : ι → M X Y) :
    Z ◁ᵐ (∑ i ∈ s, f i) = ∑ i ∈ s, Z ◁ᵐ (f i) :=
  map_sum (wlL Z) f s

/-- Tensor as bilinear map. -/
def tensorL : M X Y →ₗ[ℚ] M U V →ₗ[ℚ] M (X.tensor U) (Y.tensor V) where
  toFun f := (f ▷ᵐ U).pre _ ∘ₗ wlL Y
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp

@[simp] lemma tensorL_apply (f : M X Y) (g : M U V) : tensorL f g = f ⊠ᵐ g := rfl

@[simp] lemma zero_tensor (g : M U V) :
    (0 : M X Y) ⊠ᵐ g = 0 :=
  map_zero (tensorL.flip g)

@[simp] lemma add_tensor (f f' : M X Y) (g : M U V) :
    (f+f') ⊠ᵐ g = f ⊠ᵐ g + f' ⊠ᵐ g :=
  map_add (tensorL.flip g) f f'

@[simp] lemma neg_tensor (f : M X Y) (g : M U V) :
    (-f) ⊠ᵐ g = -(f ⊠ᵐ g) :=
  map_neg (tensorL.flip g) f

@[simp] lemma sub_tensor (f f' : M X Y) (g : M U V) :
    (f-f') ⊠ᵐ g = f ⊠ᵐ g - f' ⊠ᵐ g :=
  map_sub (tensorL.flip g) f f'

@[simp] lemma smul_tensor (r : ℚ) (f : M X Y) (g : M U V) :
    (r • f) ⊠ᵐ g = r • (f ⊠ᵐ g) :=
  map_smul (tensorL.flip g) r f

@[simp] lemma zsmul_tensor (r : ℤ) (f : M X Y) (g : M U V) :
    (r • f) ⊠ᵐ g = r • (f ⊠ᵐ g) :=
  map_zsmul (tensorL.flip g) r f

lemma sum_tensor {ι : Type*} (s : Finset ι) (f : ι → M X Y) (g : M U V) :
    (∑ i ∈ s, f i) ⊠ᵐ g = ∑ i ∈ s, (f i) ⊠ᵐ g :=
  map_sum (tensorL.flip g) f s

@[simp] lemma tensor_zero (f : M X Y) :
    f ⊠ᵐ (0 : M U V) = 0 :=
  map_zero (tensorL f)

@[simp] lemma tensor_add (f : M X Y) (g g' : M U V) :
    f ⊠ᵐ (g+g') = f ⊠ᵐ g + f ⊠ᵐ g' :=
  map_add (tensorL f) g g'

@[simp] lemma tensor_neg (f : M X Y) (g : M U V) :
    f ⊠ᵐ (-g) = -(f ⊠ᵐ g) :=
  map_neg (tensorL f) g

@[simp] lemma tensor_sub (f : M X Y) (g g' : M U V) :
    f ⊠ᵐ (g-g') = f ⊠ᵐ g - f ⊠ᵐ g' :=
  map_sub (tensorL f) g g'

@[simp] lemma tensor_smul (f : M X Y) (r : ℚ) (g : M U V) :
    f ⊠ᵐ (r • g) = r • (f ⊠ᵐ g) :=
  map_smul (tensorL f) r g

@[simp] lemma tensor_zsmul (f : M X Y) (r : ℤ) (g : M U V) :
    f ⊠ᵐ (r • g) = r • (f ⊠ᵐ g) :=
  map_zsmul (tensorL f) r g

lemma tensor_sum (f : M X Y) {ι : Type*} (s : Finset ι) (g : ι → M U V) :
    f ⊠ᵐ (∑ i ∈ s, g i) = ∑ i ∈ s, f ⊠ᵐ (g i) :=
  map_sum (tensorL f) g s

variable {A : Type} [AddCommGroup A] {s : Scale A} {i j : A} {a b : ℤ}
variable {f : M X Y} {g : M U V}

lemma Deg.wr (hf : f.Deg s i) (Z) : (f ▷ᵐ Z).Deg s i := by
  induction hf using Deg.induction with
  | zero => rw [zero_wr]; exact .zero
  | pure a b _ h k =>
    exact (pure_iff.mpr (action.pure_r (d := (a,b)) Z h.part_eq)).toDeg k
  | add _ _ _ _ h k => rw [add_wr]; exact h.add k

lemma Deg.wl (hf : f.Deg s i) (Z) : (Z ◁ᵐ f).Deg s i := by
  induction hf using Deg.induction with
  | zero => rw [wl_zero]; exact .zero
  | pure a b _ h k =>
    exact (pure_iff.mpr (action.pure_l (d := (a,b)) Z h.part_eq)).toDeg k
  | add _ _ _ _ h k => rw [wl_add]; exact h.add k

lemma Deg.tensor (hf : f.Deg s i) (hg : g.Deg s j) :
    (f ⊠ᵐ g).Deg s (i+j) :=
  (hf.wr _).comp (hg.wl _)

open Dia (sg)

lemma sg_mul_congr {a b c d : ℤ} (h : sg a = sg c) (k : sg b = sg d) :
    sg (a*b) = sg (c*d) := by
  by_cases s : Even a <;> by_cases t : Even c <;>
    simp [sg, Int.even_mul,s,t] at h k ⊢; exact k

lemma sg_act {T : Type*} [AddCommGroup T] (i : ℤ) (x : T) : sg i • x = tw i x :=
  Dia.sg_smul i x
lemma wr_wl (f : M X Y) (g : M U V) :
    f ▷ᵐ U ≫ᵐ Y ◁ᵐ g = f ⊠ᵐ g := rfl

lemma Deg.exchange (hg : g.Par b) (hf : f.Par a) :
    X ◁ᵐ g ≫ᵐ f ▷ᵐ V = sg (b*a) • (f ⊠ᵐ g) := by
  induction hg using Deg.induction with
  | zero => simp
  | add _ _ _ _ h k => simp [h,k,smul_add]
  | pure c d g hg eg =>
    induction hf using Deg.induction with
    | zero => simp
    | add _ _ _ _ h k => simp [h,k,smul_add]
    | pure e h _ hf ef =>
      rw [← sg_mul_congr eg ef]
      exact action.exchange (d := (e,h)) (e := (c,d)) hf.part_eq hg.part_eq

/-- Exchange allowed here without a sign. -/
def Free (g : M U V) (f : M X Y) : Prop :=
  X ◁ᵐ g ≫ᵐ f ▷ᵐ V = f ⊠ᵐ g

lemma Deg.free (hg : g.Par 0) (f : M X Y) : Free g f := by
  unfold Free
  induction f using M.induction with
  | pure _ _ _ hf => rw [hg.exchange hf.par]; simp
  | add _ _ h k => simp [h,k]

lemma Deg.free' (hf : f.Par 0) (g : M U V) : Free g f := by
  unfold Free
  induction g using M.induction with
  | pure _ _ _ hg => rw [hg.par.exchange hf]; simp
  | add _ _ h k => simp [h,k]

lemma Free.exchange (h : Free g f) :
    X ◁ᵐ g ≫ᵐ f ▷ᵐ V = f ⊠ᵐ g := h

lemma wr_tensor (k : M Z X) (f : M X Y) (g : M U V) :
    k ▷ᵐ U ≫ᵐ (f ⊠ᵐ g) = (k ≫ᵐ f) ⊠ᵐ g := by simp [tensor,comp_wr]

lemma tensor_wl (f : M X Y) (g : M U V) (l : M V W) :
    (f ⊠ᵐ g) ≫ᵐ Y ◁ᵐ l = f ⊠ᵐ (g ≫ᵐ l) := by simp [tensor,wl_comp]

lemma Deg.tensor_comp (hg : g.Par b) (hf : f.Par a) (k : M Z X) (l : M V W) :
    k ⊠ᵐ g ≫ᵐ f ⊠ᵐ l = sg (b*a) • ((k ≫ᵐ f) ⊠ᵐ (g ≫ᵐ l)) := by
  rw [← wr_wl,← wr_wl,assoc, after (hg.exchange hf),
    zsmul_comp,comp_zsmul,tensor_wl,wr_tensor]

lemma Free.tensor_comp (h : Free g f) (k : M Z X) (l : M V W) :
    k ⊠ᵐ g ≫ᵐ f ⊠ᵐ l = (k ≫ᵐ f) ⊠ᵐ (g ≫ᵐ l) := by
  rw [← wr_wl,← wr_wl,assoc,after h.exchange,tensor_wl,wr_tensor]

lemma Deg.tensor_wr (hg : g.Par b) (hf : f.Par a) (k : M Z X) :
    k ⊠ᵐ g ≫ᵐ f ▷ᵐ V = sg (b*a) • ((k ≫ᵐ f) ⊠ᵐ g) := by
  simpa using hg.tensor_comp hf k (M.id V)

lemma Deg.wl_tensor (hg : g.Par b) (hf : f.Par a) (l : M V W) :
    X ◁ᵐ g ≫ᵐ f ⊠ᵐ l = sg (b*a) • (f ⊠ᵐ (g ≫ᵐ l)) := by
  simpa using hg.tensor_comp hf (M.id X) l

lemma Free.tensor_wr (h : Free g f) (k : M Z X) :
    k ⊠ᵐ g ≫ᵐ f ▷ᵐ V = (k ≫ᵐ f) ⊠ᵐ g := by
  simpa using h.tensor_comp k (M.id V)

lemma Free.wl_tensor (h : Free g f) (l : M V W) :
    X ◁ᵐ g ≫ᵐ f ⊠ᵐ l = f ⊠ᵐ (g ≫ᵐ l) := by
  simpa using h.tensor_comp (M.id X) l

end M
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
