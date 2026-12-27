module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathsSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Duel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CordFiberOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.MotionCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Inputs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite

/-!
# Tensor and perfect pairings on fibers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory


open Function TensorProduct

namespace Cord.Duel

variable {G : Mesh} {X Y Z : Cord G}
    {f : ∀ v, X v →ₗ[ℚ] Y v →ₗ[ℚ] ℚ} (h : X.Duel Y f)

@[instance_reducible] def dual (v : G.V) : X v ≃ₗ[ℚ] Module.Dual ℚ (Y v) :=
  LinearEquiv.ofBijective _ (h.left v)

lemma over_dual : X.Over Y.dual h.dual := h.pair.curry


include h in
lemma over {a} (ha : Z.Over Y a) : X.Duel Z (fun v => (f v).compl₂ (a v).toLinearMap) :=
  ⟨fun v => (a v).dualMap.bijective.comp (h.left v),
   fun v => (h.right v).comp (a v).bijective,
   h.pair.compl₂ ha⟩

def tensorHom (Z : Cord G) (v : G.V) :
    X v ⊗[ℚ] Z v ≃ₗ[ℚ] (Y v →ₗ[ℚ] Z v) :=
  congr (h.dual v) (.refl _ _) ≪≫ₗ dualTensorHomEquiv ℚ (Y v) (Z v)

lemma tensorHom_tmul (Z : Cord G) (v : G.V) (x z y) :
    h.tensorHom Z v (x ⊗ₜ z) y = f v x y • z := by
  rw [tensorHom, LinearEquiv.trans_apply, congr_tmul, dualTensorHomEquiv,
    LinearEquiv.ofBijective_apply, dualTensorHom_apply]; rfl

lemma over_tensorHom (Z : Cord G) :
    (X.tensor Z).Over (Y.homObj Z) (h.tensorHom Z) :=
  (h.over_dual.tensor (Over.refl _)).trans (over_dualTensorHom Y Z)

end Cord.Duel

namespace Dia
variable {R : Type} [CommRing R] (D E : Dia (QP R))
variable (σ : R →+* ℂ)


private lemma bij_of {X Y : Type} {f g : X → Y} (h : Bijective f) (eq : ∀ x, f x = g x) :
    Bijective g := (funext eq : f = g) ▸ h

lemma cupQTensor_aux :
    Bijective (lift (D.ptCup E σ ℚ).overQ) := by
  have h := Bar.cup_tensor ℚ (D.pt σ) (E.pt σ) (fun i => QP.finiteType_pt (D.X i) σ)
  apply bij_of (((D.ptTensor E σ).ev_bijective _).comp h)
  intro z
  induction z using DG.tensor.induction with
  | tmul x y =>
    erw [Function.comp_apply, DG.Pair.liftTensor_tmul, DG.tmul_apply, lift.tmul]
    exact (ptCup_eq D E σ ℚ x y).symm
  | add _ _ ih ig => simp only [Function.comp_apply, map_add] at *; rw [ih, ig]


def cupQTensor :
    (D.pt σ).B ℚ ⊗[ℚ] (E.pt σ).B ℚ ≃ₗ[ℚ] ((D.tensor E).pt σ).B ℚ :=
  LinearEquiv.ofBijective _ (cupQTensor_aux D E σ)

lemma cupQTensor_tmul (x y) :
    D.cupQTensor E σ (x ⊗ₜ y) = D.ptCup E σ ℚ x y :=
  lift.tmul ..

lemma cupQ_induction {P : ((D.tensor E).pt σ).B ℚ → Prop}
    (cup : ∀ x y, P (D.ptCup E σ ℚ x y)) (add : ∀ a b, P a → P b → P (a + b))
    (z) : P z := by
  obtain ⟨z,rfl⟩ := (D.cupQTensor E σ).surjective z
  induction z with
  | tmul => rw [cupQTensor_tmul]; exact cup ..
  | add _ _ h h' => rw [map_add]; exact add _ _ h h'


variable {k V : Type} [Field k] (i : R →+* k) (b : V → k →+* Qbar)

lemma cordFiber_cupQTensor :
    ((D.cordFiber i b).tensor (E.cordFiber i b)).Over ((D.tensor E).cordFiber i b)
      (fun v => D.cupQTensor E (fiberArch i (b v))) :=
  (D.cordFiber_ptCup E i b).lift

variable {D E} {A : Type} [TopologicalSpace A] {p : Param R A}
  (t : D.Threaded p) (u : E.Threaded p)

lemma Threaded.step_cup {x y : A} (q : PathQ x y) (r s) :
    (t.tensor u).step q (D.ptCup E (p x) ℚ r s) =
      D.ptCup E (p y) ℚ (t.step q r) (u.step q s) :=
  t.motionQ_cup u ℚ q r s


lemma Threaded.tensor_index (x : A) (m n : ℕ)
    (h : t.Index x (m+1)) (h' : u.Index x (n+1)) :
    (t.tensor u).Index x (m+n+1) := by
  intro z
  induction z using cupQ_induction with
  | add _ _ ih ig => exact ih.add ig
  | cup r s =>
    rw [show m+n+1 = (m+1)+(n+1)-1 by omega]
    exact (h r).pair (D.ptCup E (p x) ℚ).toAddMonoidHom
      (fun g _ _ => (t.step_cup u g ..).symm) (h' s)

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
