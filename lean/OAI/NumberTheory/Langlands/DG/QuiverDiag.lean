module

public import OAI.NumberTheory.Langlands.DG.DGVertex
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverCo

/-!
# Quiver diagram constructors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

open Shape

lemma cross_arrow {K : Shape} {D : DGCat} {f g h : K.Obj → D.Obj} (n : ℤ)
    (y : K.Co D g h) (x : K.Co D f g) {i j} {a : K.edge i j} (ha : K.Arrow a) :
    cross n y x i j (K.delta a) =
      sign n • D.comp (val y a) (val x (K.point i)) +
      D.comp (val y (K.point j)) (val x a) := by
  rw [ha.delta,map_add,cross_join,cross_join,
    Gr.signs_apply _ (K.deg_point j),Gr.signs_apply _ ha.deg]
  simp
  exact add_comm _ _

namespace Diag

/-- Arrow components compose by Leibniz rule. -/
lemma eval_comp_arrow {K : Shape} {D : DGCat} {f g h : Diag K D}
    (y : (K ⤇ D).hom g h) {n : ℤ} {x : (K ⤇ D).hom f g} (hx : Deg n x)
    {i j} {a : K.edge i j} (ha : K.Arrow a) :
    eval ((K ⤇ D).comp y x) a =
      sign n • D.comp (eval y a) ((vert D i).map x) +
      D.comp ((vert D j).map y) (eval x a) := by
  rw [eval_comp y hx, cross_arrow _ _ _ ha]
  rfl

end Diag

def DGCat.zrep (D : DGCat) {A B : D.Obj} (f : A ⟶ B) : D.Z A B :=
  (D.π_surjective f).choose

@[simp] lemma DGCat.π_zrep (D : DGCat) {A B : D.Obj} (f : A ⟶ B) :
    D.π (D.zrep f) = f :=
  (D.π_surjective f).choose_spec

namespace Graph

section

variable (Q : Graph) {D : DGCat} (f : Q.Obj → D.Obj)
  (a : ∀ {i j}, Q.edge i j → D.Z (f i) (f j))

def tauZ : Q.shape.Co D f f :=
  (Q.exists_co 1 (f := f) (g := f) (fun _ => 0) (fun e => (a e).1)
    (fun _ => Deg.zero _ _) (fun e => (a e).2.1)).choose

theorem tau_spec :
    Deg 1 (Q.tauZ f a) ∧ (∀ i, val (Q.tauZ f a) (Q.shape.point i) = 0) ∧
      (∀ {i j} (e : Q.edge i j), val (Q.tauZ f a) (Q.gen e) = (a e).1) :=
  (Q.exists_co 1 (f := f) (g := f) (fun _ => 0) (fun e => (a e).1)
    (fun _ => Deg.zero _ _) (fun e => (a e).2.1)).choose_spec

theorem tau_eqn :
    (Q.shape.Co D _ _).d (Q.tauZ f a) + conv (Q.tauZ f a) (Q.tauZ f a) = 0 := by
  obtain ⟨d,p,g⟩ := Q.tau_spec f a
  apply Q.co_ext
  · intro i
    rw [map_add,map_zero,LinearMap.add_apply,val_d d,conv_point,p,Q.shape.d_point]
    simp
  · intro i j e
    rw [map_add,map_zero,LinearMap.add_apply,val_d d,val_conv _ d,
      cross_arrow _ _ _ (Q.arrow_gen e),p,p,g,(Q.arrow_gen e).d,(a e).2.2]
    simp

/-- Quiver diagram from strict cycles as edge values. -/
abbrev ofZ : Diag Q.shape D where
  obj := f
  tau := Q.tauZ f a
  deg := (Q.tau_spec f a).1
  eqn := Q.tau_eqn f a
  point := (Q.tau_spec f a).2.1
  mark _ h := False.elim h

@[simp] theorem ofZ_on {i j} (e : Q.edge i j) :
    (Q.ofZ f a).on (Q.gen e) = (a e).1 :=
  (Q.tau_spec f a).2.2 e

@[simp] theorem ofZ_armZ {i j} (e : Q.edge i j) :
    (Q.ofZ f a).armZ (Q.arrow_gen e) = a e :=
  Subtype.ext <| Q.ofZ_on f a e

@[simp] theorem ofZ_arm {i j} (e : Q.edge i j) :
    (Q.ofZ f a).arm (Q.arrow_gen e) = D.π (a e) := by
  rw [DGCat.Obj.arm, ofZ_armZ]

end

section

variable (Q : Graph) {D : DGCat} (f : Q.Obj → D.Obj)
    (a : ∀ {i j}, Q.edge i j → (f i ⟶ f j))

/-- Quiver diagram from homotopy classes as edge values. -/
abbrev ofArms : Diag Q.shape D :=
  Q.ofZ f (fun e => D.zrep (a e))

@[simp] theorem ofArms_arm {i j} (e : Q.edge i j) :
    (Q.ofArms f a).arm (Q.arrow_gen e) = a e := by
  exact (Q.ofZ_arm f (fun e => D.zrep (a e)) e).trans (D.π_zrep _)

end

end Graph

end OAI.NumberTheory.Langlands.DG
