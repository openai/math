module

import OAI.NumberTheory.BSD.C11.E.Site.Evaluation
import OAI.NumberTheory.BSD.Cat.TensorPi
public import OAI.NumberTheory.BSD.C11.E.Site.Spec
public import OAI.NumberTheory.BSD.C11.C.Gauge.API

/-!
# Compatibility and proof of site evaluation
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage Obj

variable {C : Stage} {W : C.Obj} {ι : Type} [Fintype ι]

namespace SiteEval

open scoped AuxFast

variable [C.Tensor] {I I' J : Type} [Fintype J] {S : SiteEval W ι I}
variable {T : SiteEval (tensor (fun _ : J => W)) (J × ι) I'}
variable {proj : J → I' → I}

section

variable (π : J → Map (pow (J × ι)) (pow ι))
variable (U V : J → VB (pow ι).sp)

private abbrev box : VB (pow (J × ι)).sp :=
  VB.prodTensor fun j => (U j).pull (π j).hom

omit [Fintype ι]

private theorem image_component (hpow : S.Power T proj)
    (f : ∀ j, U j ⟶ᵥ V j) (Z : VB (pow (J × ι)).sp)
    (h : box π U ⟶ᵥ Z)
    (b : ∀ j, (V j).ι) (c : Z.ι)
    (hf : ∀ (i : I') (v : ∀ j, Fib (U j)),
      fib h (T.point i) (AG.Tensor.vec v) c =
        ∏ j, fib (f j) (S.point (proj j i)) (v j) (b j)) :
    eval _ c ∘ₒ T.image h =
      Obj.Hom.tensor (fun j => eval _ (b j) ∘ₒ S.image (f j)) ∘ₒ
        (tensorPi (fun j (_ : (U j).ι) => W)).symm.hom := by
  apply Obj.Hom.pi_coext
  intro a
  let : DecidableEq (∀ j, (U j).ι) := (box π U).dec
  rw [Obj.Hom.assoc, Obj.Hom.assoc, ← Obj.Hom.entry_eq]
  erw [tensorPi_symm_single (fun j (_ : (U j).ι) => W) a, Obj.Hom.tensor_comp_tensor]
  simp only [Obj.Hom.assoc, ← Obj.Hom.entry_eq, image, Grid.entry_liftFamily]
  rw [← hpow.act]
  refine congrArg _ (funext fun i => ?_)
  have ev : AG.Tensor.vec (R := Kalg) (a := fun j => (U j).ι)
      (fun j => Pi.single (a j) 1) =
      (Pi.single a 1 : Fib (box π U)) := by
    rw [AG.Tensor.vec_single]
    congr
    exact Subsingleton.elim ..
  rw [← ev]
  exact hf i _

private theorem image_naturality (hpow : S.Power T proj)
    (hp : ∀ j i, π j (T.point i) = S.point (proj j i))
    (f : ∀ j, U j ⟶ᵥ V j) :
    (tensorPi (fun j (_ : (V j).ι) => W)).symm.hom ∘ₒ
        T.image (VB.Hom.prodTensor fun j => (f j).pull (π j).hom) =
      Obj.Hom.tensor (fun j => S.image (f j)) ∘ₒ
        (tensorPi (fun j (_ : (U j).ι) => W)).symm.hom := by
  apply tensorPi_ext
  intro b
  rw [← Obj.Hom.assoc, eval_tensorPi_symm, ← Obj.Hom.assoc, Obj.Hom.tensor_comp_tensor]
  refine image_component π U V hpow f (box π V)
    (VB.Hom.prodTensor fun j => (f j).pull (π j).hom) b b ?_
  intro i v
  have e : fib (VB.Hom.prodTensor fun j => (f j).pull (π j).hom)
      (T.point i) (AG.Tensor.vec v) =
      AG.Tensor.vec (fun j => fib ((f j).pull (π j).hom) (T.point i) (v j)) :=
    VB.Hom.prodTensor_fiber_vec (fun j => (f j).pull (π j).hom)
      ((pow _).point (T.point i)) v
  simp_rw [e, AG.Tensor.vec_apply, fib_pull_apply, hp]

end

private theorem power (hpow : S.Power T proj) :
    Nonempty (S.evalGauge.Power T.evalGauge) := by
  have hy j i : atRow (T.point i) j = S.point (proj j i) :=
    funext fun k => congrArg _ (hpow.y i j k)
  refine ⟨⟨⟨fun U => (tensorPi (fun j (_ : (U j).vb.ι) => W)).symm,
    fun U V f => image_naturality rowMap (fun j => (U j).vb) (fun j => (V j).vb) hpow hy f⟩,
    ?_⟩⟩
  intro t U f h hh
  have comp := image_component rowMap U (fun j => (taut (atRow t j)).vb) hpow f
    (taut t).vb h (fun _ => ()) () (by intro i v; simp_rw [hh, hy])
  change ((T.u t).hom ∘ₒ eval _ ()) ∘ₒ T.image h =
    Obj.Hom.tensor (fun j =>
      ((S.u (atRow t j)).hom ∘ₒ eval _ ()) ∘ₒ S.image (f j)) ∘ₒ
      (tensorPi (fun j (_ : (U j).ι) => W)).symm.hom
  rw [Obj.Hom.assoc, comp, ← Obj.Hom.assoc, hpow.u, Obj.Hom.tensor_comp_tensor]
  rfl

omit [C.Tensor] in
private theorem realize [GaugeAPI] (S : SiteEval W ι I) : S.Realize S.evalGauge where
  good := S.evalGauge_good
  badged := S.evalGauge_badged
  read t w H d hd hH x := by
    let e := (Fintype.equivFin (testVB t w H).ι).symm
    refine ⟨_, fun j r i =>
        secRow (testLine t w H) (S.point i) (Pi.single (e j) 1) r,
      fun j => (show C.copies _ W from x) (e j), fun j i => ?_, fun r => ?_⟩
    · rw [← fiber_testLine]
      exact (GaugeAPI.isSec_testLine hH hd t w).mem (S.point i) _
    · rw [S.evalGauge_read t w H hH.rigid, ← e.sum_comp]

public theorem construction [GaugeAPI] : Construction where
  realize S := ⟨_, realize S, fun T _ h => ⟨_, realize T, power h⟩⟩

end SiteEval
end OAI.NumberTheory.BSD.C11
