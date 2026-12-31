module

public import OAI.NumberTheory.Langlands.DG.DGCat.BarCell
public import OAI.NumberTheory.Langlands.DG.Enh

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u
open CategoryTheory Shape

namespace DGCat.Obj

variable {C : DGCat.{0}} {D : DGCat.{u}} (F : Enh C D)
  {X Y Z : C.Obj}

/-- First component of an enhanced functor. -/
def first : Chain (C.hom X Y) (D.hom (F.ob X) (F.ob Y)) where
  val := F.on ∘ₗ C.single
  deg {n x} hx := by
    have h := F.deg_on (C.deg_single hx)
    rw [show 1+(n-1) = n by omega] at h
    exact h
  d x := by
    induction x using Gr.induction with
    | pure _ _ hx =>
      rw [LinearMap.comp_apply,F.d_on_prim (C.deg_single hx) (C.prim_single _),
        C.d_single,map_neg,neg_neg,LinearMap.comp_apply]
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]

theorem first_eq (x : C.hom X Y) : F.first x = F.on (C.single x) := rfl

/-- Value on a two-letter word. -/
def second (y : C.hom Y Z) (x : C.hom X Y) : D.hom (F.ob X) (F.ob Z) :=
  F.on (C.cons y (C.single x))

theorem second_deg {i j} {y : C.hom Y Z} {x : C.hom X Y} (hy : Deg j y) (hx : Deg i x) :
    Deg (j+i-1) (F.second y x) := by
  rw [show j+i-1 = 1+(j-1+(i-1)) by omega]
  exact F.deg_on (C.cons_deg hy (C.deg_single hx))

theorem second_relation {j} {y : C.hom Y Z} (hy : Deg j y) (x : C.hom X Y) :
    (D.hom _ _).d (F.second y x) =
      F.second ((C.hom _ _).d y) x - sign j • F.second y ((C.hom _ _).d x) -
        sign j • (F.first (C.comp y x) - D.comp (F.first y) (F.first x)) := by
  have t : (C.bar.edge _ _).d (C.cons y (C.single x)) =
      -C.cons ((C.hom _ _).d y) (C.single x)
      - sign j • C.cons y ((C.bar.edge _ _).d (C.single x))
      + sign j • C.single (C.comp y x) :=
    C.d_cons hy x _
  have e := F.on_d (C.cons y (C.single x))
  rw [t,C.d_single,C.delta_cons,(C.prim_single x).delta,map_add (C.consDuo y),
      C.consDuo_join,C.consDuo_join,C.cons_point] at e
  rw [map_add (cross ..),map_add (cross ..),cross_join,cross_join,cross_join,
      Gr.signs_apply _ (C.bar.deg_point _),Gr.signs_apply _ (C.deg_single hy)] at e
  rw [one_mul,one_mul,sign_zero,one_smul,sub_eq_add_neg j,sign_add,
      sign_neg,sign_one,mul_neg_one,map_smul (val _),F.point,F.point,
      map_zero,LinearMap.zero_apply,map_zero,zero_add,add_zero,map_smul,
      LinearMap.smul_apply] at e
  rw [map_add,map_sub,map_neg,map_smul,map_smul,map_neg,map_neg,smul_neg,sub_neg_eq_add,
    neg_smul,add_assoc] at e
  change _ + ((-F.second _ _ + sign j • F.second _ _ + sign j • F.first (C.comp y x)) +
    -(sign j • D.comp (F.first y) (F.first x))) = 0 at e
  unfold second
  rw [eq_neg_of_add_eq_zero_left e,smul_sub]
  unfold second
  abel

@[simp] theorem second_zero (y : C.hom Y Z) : F.second y (0 : C.hom X Y) = 0 := by
  simp [second]
@[simp] theorem second_zero_left (x : C.hom X Y) : F.second (0 : C.hom Y Z) x = 0 := by
  simp [second]

variable {K : Shape}

theorem barMap_prim (f : Diag K C) {i j} {a : K.edge i j} (h : K.Prim a) :
    f.barMap.map a = C.single (f.on a) := by
  rw [← eta_barMap,C.single_eta _ (f.barMap.prim h)]

theorem comp_on_prim (f : Diag K C) {i j} {a : K.edge i j} (h : K.Prim a) :
    (F.comp f).on a = F.first (f.on a) := by
  rw [comp_on,barMap_prim f h,F.first_eq]

theorem comp_first {B : DGCat.{0}} (G : Enh B C) {U V} (x : B.hom U V) :
    (F.comp G).first x = F.first (G.first x) :=
  F.comp_on_prim G (B.prim_single x)

end DGCat.Obj

theorem DGCat.eta_first (C : DGCat.{0}) {X Y} (x : C.hom X Y) :
    C.eta.first x = x := C.eta_single x

theorem Strict.enh_first {C : DGCat.{0}} {D : DGCat} (F : Strict C D) {X Y} (x : C.hom X Y) :
    F.enh.first x = F.map x := by
  rw [DGCat.Obj.first_eq,F.enh_on,C.eta_single]

end OAI.NumberTheory.Langlands.DG
