module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Product
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Linear maps

Linear maps as data: we use the array of columns. Assembly (`RunsV.clm`)
just needs that we can apply the linear map uniformly (so we can do it on
a coordinate vector); conversely, to apply the map we can sum contributions
from each column.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
variable {F : α → Type} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] [∀ a, Coord (F a)]
variable {G : α → Type} [∀ a, NormedAddCommGroup (G a)]
  [∀ a, NormedSpace ℝ (G a)] [∀ a, Coord (G a)]

/-! ### Coordinate basis and identification -/

namespace Coord

variable (X Y)

theorem finrank_eq : Module.finrank ℝ X = d X :=
  (e X).toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun _)

def basis : Module.Basis (Fin (d X)) ℝ X :=
  (Pi.basisFun ℝ _).map (e X).symm.toLinearEquiv

def align (h : d X = d Y) : X ≃L[ℝ] Y :=
  (e X).trans ((reorder (finCongr h)).trans (e Y).symm)

theorem align_symm (h : d X = d Y) :
    (align X Y h).symm = align Y X h.symm := rfl

theorem basis_apply (i : Fin (d X)) :
    basis X i = (e X).symm (Pi.single i 1) := by
  rw [basis, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

theorem basis_repr (x : X) (i : Fin (d X)) :
    (basis X).repr x i = e X x i := by
  rw [basis, Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr]
  rfl

end Coord

@[nc] theorem RunsV.basis (hE : GoodDim m C E)
    (i : ∀ a, Fin (Coord.d (E a))) (hi : Runs m C (fun a => (i a).val)) :
    RunsV m C (fun a => Coord.basis (E a) (i a)) := by
  have h : RunsR m C (fun _ => (1 : ℝ)) := by
    simpa only [Rat.cast_one] using (RunsR.real_ratCast (m := m) (C := C) 1)
  simp only [Coord.basis_apply]
  exact (h.v.singleFin hE.runs hE.poly i hi (.const _)).coord_symm hE

/-! ### Computing linear maps -/

namespace Coord

omit [Coord Y] in
theorem columns_apply (A : X →L[ℝ] Y) (i : Fin (d X)) :
    columns X Y A i = A (basis X i) := by
  rw [basis_apply]
  rfl

omit [Coord Y] in
theorem apply_of_columns (A : X →L[ℝ] Y) (x : X) :
    A x = ∑ i, e X x i • columns X Y A i := by
  simp only [columns_apply, ← basis_repr, ← map_smul, ← map_sum, Module.Basis.sum_repr]

theorem basis_norm_le (i : Fin (d X)) : ‖basis X i‖ ≤ backwardOp X := by
  rw [basis_apply]
  simpa only [Pi.norm_single, norm_one, mul_one] using!
    (e X).symm.toContinuousLinearMap.le_opNorm (Pi.single i 1)

omit [Coord Y] in
private theorem columns_forward (A : X →L[ℝ] Y) :
    ‖columns X Y A‖ ≤ backwardOp X * ‖A‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (backwardOp_nonneg X)
    (norm_nonneg _))).mpr fun i => ?_
  rw [columns_apply, mul_comm]
  exact A.le_opNorm_of_le (basis_norm_le i)

omit [Coord Y] in
private theorem columns_backward (A : X →L[ℝ] Y) :
    ‖A‖ ≤ (d X * forwardOp X) * ‖columns X Y A‖ := by
  have hn := forwardOp_nonneg X
  refine A.opNorm_le_bound (by positivity) fun x => ?_
  let r := (forwardOp X * ‖x‖) * ‖columns X Y A‖
  rw [apply_of_columns A]
  refine (norm_sum_le_of_le (n := fun _ => r) _ (fun i _ =>
    (norm_smul_le ..).trans (mul_le_mul (forward_norm_le x i) (norm_le_pi_norm ..)
      (norm_nonneg _) (mul_nonneg hn (norm_nonneg _))))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by unfold r; ac_rfl)

end Coord

open Coord

@[nc] theorem GoodDim.clm (hE : GoodDim m C E) (hF : GoodDim m C F) :
    GoodDim m C (fun a => E a →L[ℝ] F a) := by
  refine GoodDim.ofEquiv (fun a => columns (E a) (F a))
    (hF.piFin hE.runs hE.poly) ?_ ?_
  · exact hE.backward.mono (Eventually.of_forall fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (backwardOp_nonneg (E a)) columns_forward)
  · apply ((Moderate.natCast hE.runs.small).mul_norm hE.forward).mono
    refine Eventually.of_forall fun a => ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Nat.cast_nonneg _) (forwardOp_nonneg (E a))) fun x => ?_
    have h := columns_backward ((columns (E a) (F a)).symm x)
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h

namespace RunsV

private theorem iff_columns {A : ∀ a, E a →L[ℝ] F a}
    (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C A ↔ RunsV m C (fun a => columns (E a) (F a) (A a)) :=
  runsV_ofEquiv _ (hF.piFin hE.runs hE.poly) (hE.clm hF)

/-- Assemble a linear map by testing its action. -/
theorem clm {A : ∀ a, E a →L[ℝ] F a}
    (hE : GoodDim m C E) (hF : GoodDim m C F)
    (h : ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
      ∀ ⦃x⦄, RunsV m D x → RunsV m D (fun b => A (p b) (x b))) :
    RunsV m C A := by
  apply (iff_columns hE hF).mpr
  apply piFin hE.runs hE.poly _ hF
  intro _ _ _ he i hi
  simp only [columns_apply]
  exact h he (basis (hE.lift he) i hi.up)

@[nc] theorem clm_apply {A : ∀ a, E a →L[ℝ] F a} {x : ∀ a, E a}
    (hA : RunsV m C A) (hx : RunsV m C x)
    (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C (fun a => A a (x a)) := by
  refine (sum_fin (x := fun a i => e (E a) (x a) i • columns (E a) (F a) (A a) i)
    hE.runs hE.poly ?_ hF).congr (Eventually.of_forall fun _ => (apply_of_columns ..).symm)
  intro _ _ _ he i hi
  have he' := hE.lift he
  have hf := hF.lift he
  exact smul ((hx.lift he).coord he' i hi.up)
    ((((iff_columns hE hF).mp hA).lift he).applyFin he'.runs he'.poly i hi.up hf) hf

@[nc 900] theorem cle_apply {A : ∀ a, E a ≃L[ℝ] F a} {x : ∀ a, E a}
    (hA : RunsV m C (fun a => (A a).toContinuousLinearMap)) (hx : RunsV m C x)
    (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C (fun a => A a (x a)) :=
  hA.clm_apply hx hE hF

@[nc] theorem clm_id (hE : GoodDim m C E) :
    RunsV m C (fun a => ContinuousLinearMap.id ℝ (E a)) :=
  clm hE hE (by intro _ _ _ _ _ hx; exact hx)

@[nc] theorem clm_one (hE : GoodDim m C E) :
    RunsV m C (fun a => (1 : E a →L[ℝ] E a)) :=
  clm_id hE

@[nc] theorem clm_comp {B : ∀ a, F a →L[ℝ] G a} {A : ∀ a, E a →L[ℝ] F a}
    (hB : RunsV m C B) (hA : RunsV m C A)
    (hE : GoodDim m C E) (hF : GoodDim m C F) (hG : GoodDim m C G) :
    RunsV m C (fun a => (B a).comp (A a)) :=
  clm hE hG (by
    intro _ _ _ he _ hx
    exact (hB.lift he).clm_apply
      ((hA.lift he).clm_apply hx (hE.lift he) (hF.lift he)) (hF.lift he) (hG.lift he))

@[nc] theorem clm_mul {A B : ∀ a, E a →L[ℝ] E a}
    (hA : RunsV m C A) (hB : RunsV m C B) (hE : GoodDim m C E) :
    RunsV m C (fun a => A a * B a) :=
  hA.clm_comp hB hE hE hE

@[nc] theorem clm_flip {A : ∀ a, E a →L[ℝ] F a →L[ℝ] G a}
    (hA : RunsV m C A) (hE : GoodDim m C E) (hF : GoodDim m C F) (hG : GoodDim m C G) :
    RunsV m C (fun a => (A a).flip) := by
  apply clm hF (hE.clm hG)
  intro _ _ _ he _ hy
  apply clm (hE.lift he) (hG.lift he)
  intro _ _ _ he' _ hx
  have ht := he.trans he'
  have hf := hF.lift ht
  have hg := hG.lift ht
  exact ((hA.lift ht).clm_apply hx (hE.lift ht) (hf.clm hg)).clm_apply (hy.lift he') hf hg

@[nc] theorem clm_smulRight {A : ∀ a, E a →L[ℝ] ℝ} {y : ∀ a, F a}
    (hA : RunsV m C A) (hy : RunsV m C y)
    (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C (fun a => (A a).smulRight (y a)) := by
  apply clm hE hF
  intro _ _ _ he _ hx
  exact smul ((hA.lift he).clm_apply hx (hE.lift he) (.const _))
    (hy.lift he) (hF.lift he)

@[nc] theorem clm_prod {A : ∀ a, E a →L[ℝ] F a} {B : ∀ a, E a →L[ℝ] G a}
    (hA : RunsV m C A) (hB : RunsV m C B)
    (hE : GoodDim m C E) (hF : GoodDim m C F) (hG : GoodDim m C G) :
    RunsV m C (fun a => (A a).prod (B a)) := by
  apply clm hE (hF.prod hG)
  intro _ _ _ he _ hx
  exact ((hA.lift he).clm_apply hx (hE.lift he) (hF.lift he)).pair
    ((hB.lift he).clm_apply hx (hE.lift he) (hG.lift he)) (hF.lift he) (hG.lift he)

@[nc] theorem clm_fst (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C (fun a => ContinuousLinearMap.fst ℝ (E a) (F a)) :=
  clm (hE.prod hF) hE (fun _ _ _ he _ hx => hx.fst (hE.lift he) (hF.lift he))

@[nc] theorem clm_snd (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C (fun a => ContinuousLinearMap.snd ℝ (E a) (F a)) :=
  clm (hE.prod hF) hF (fun _ _ _ he _ hx => hx.snd (hE.lift he) (hF.lift he))

@[nc] theorem clm_inl (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C (fun a => ContinuousLinearMap.inl ℝ (E a) (F a)) :=
  clm hE (hE.prod hF) (fun _ _ _ he _ hx => hx.pair zero (hE.lift he) (hF.lift he))

@[nc] theorem clm_inr (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C (fun a => ContinuousLinearMap.inr ℝ (E a) (F a)) :=
  clm hF (hE.prod hF) (fun _ _ _ he _ hx => pair zero hx (hE.lift he) (hF.lift he))

@[nc] theorem clm_prodMap {A : ∀ a, E a →L[ℝ] F a}
    {H : α → Type} [∀ a, NormedAddCommGroup (H a)]
    [∀ a, NormedSpace ℝ (H a)] [∀ a, Coord (H a)]
    {B : ∀ a, G a →L[ℝ] H a}
    (hA : RunsV m C A) (hB : RunsV m C B)
    (hE : GoodDim m C E) (hF : GoodDim m C F) (hG : GoodDim m C G) (hH : GoodDim m C H) :
    RunsV m C (fun a => (A a).prodMap (B a)) :=
  (hA.clm_comp (clm_fst hE hG) (hE.prod hG) hE hF).clm_prod
    (hB.clm_comp (clm_snd hE hG) (hE.prod hG) hG hH) (hE.prod hG) hF hH

end RunsV

namespace RunsR

theorem clm_apply {A : α → X →L[ℝ] Y} {x : α → X}
    (hA : RunsR m C A) (hx : RunsR m C x) :
    RunsR m C (fun a => A a (x a)) :=
  RunsV.clm_apply hA hx (.const _) (.const _)

theorem cle_apply {A : α → X ≃L[ℝ] Y} {x : α → X}
    (hA : RunsR m C (fun a => (A a).toContinuousLinearMap)) (hx : RunsR m C x) :
    RunsR m C (fun a => A a (x a)) :=
  RunsV.cle_apply hA hx (.const _) (.const _)

theorem clm_id :
    RunsR m C (fun _ => ContinuousLinearMap.id ℝ X) :=
  RunsV.clm_id (.const _)

theorem clm_one :
    RunsR m C (fun _ => (1 : X →L[ℝ] X)) :=
  RunsV.clm_one (.const _)

theorem clm_comp {B : α → Y →L[ℝ] Z} {A : α → X →L[ℝ] Y}
    (hB : RunsR m C B) (hA : RunsR m C A) :
    RunsR m C (fun a => (B a).comp (A a)) :=
  RunsV.clm_comp hB hA (.const _) (.const _) (.const _)

theorem clm_mul {A B : α → X →L[ℝ] X}
    (hA : RunsR m C A) (hB : RunsR m C B) :
    RunsR m C (fun a => A a * B a) :=
  RunsV.clm_mul hA hB (.const _)

theorem clm_flip {A : α → X →L[ℝ] Y →L[ℝ] Z}
    (hA : RunsR m C A) :
    RunsR m C (fun a => (A a).flip) :=
  RunsV.clm_flip hA (.const _) (.const _) (.const _)

theorem clm_prod {A : α → X →L[ℝ] Y} {B : α → X →L[ℝ] Z}
    (hA : RunsR m C A) (hB : RunsR m C B) :
    RunsR m C (fun a => (A a).prod (B a)) :=
  RunsV.clm_prod hA hB (.const _) (.const _) (.const _)

/-- Assemble a linear map by testing its action in the same context.
(No need for extensions, because dimensions are fixed.) -/
theorem clm {A : α → X →L[ℝ] Y}
    (h : ∀ x, RunsR m C x → RunsR m C (fun a => A a (x a))) :
    RunsR m C A := by
  apply (RunsV.iff_columns (.const X) (.const Y)).mpr
  refine RunsR.pi fun i => ?_
  simp only [columns_apply]
  exact h _ (RunsV.basis (.const X) (fun _ => i) (.const _))

end RunsR

@[nc] theorem RunsV.align (hE : GoodDim m C E) (hF : GoodDim m C F)
    (h : ∀ a, Coord.d (E a) = Coord.d (F a)) :
    RunsV m C (fun a => (Coord.align (E a) (F a) (h a)).toContinuousLinearMap) := by
  apply RunsV.clm hE hF
  intro _ _ p he x hx
  have hf := hF.lift he
  refine RunsV.coord_symm (x := fun b i =>
    e _ (x b) ((finCongr (h (p b))).symm i)) ?_ hf
  refine RunsV.piFin hf.runs hf.poly ?_ (.const _)
  intro _ _ q he' i hi
  exact (hx.lift he').coord ((hE.lift he).lift he')
    (fun c => (finCongr (h (p (q c)))).symm (i c)) hi.up

@[nc] theorem RunsV.align_symm (hE : GoodDim m C E) (hF : GoodDim m C F)
    (h : ∀ a, Coord.d (E a) = Coord.d (F a)) :
    RunsV m C (fun a => (Coord.align (E a) (F a) (h a)).symm.toContinuousLinearMap) :=
  RunsV.align hF hE (fun a => (h a).symm)

theorem RunsR.align (h : Coord.d X = Coord.d Y) :
    RunsR m C (fun _ => (Coord.align X Y h).toContinuousLinearMap) :=
  RunsV.align (.const _) (.const _) (fun _ => h)

theorem NCConst.align (h : Coord.d X = Coord.d Y) :
    NCConst (Coord.align X Y h).toContinuousLinearMap :=
  by intro _ _; exact RunsR.align h

@[nc] theorem RunsV.clm_coord (hE : GoodDim m C E) :
    RunsV m C (fun a => (Coord.e (E a)).toContinuousLinearMap) :=
  RunsV.clm hE ((GoodDim.const ℝ).piFin hE.runs hE.poly)
    (by intro _ _ _ he _ hx; exact hx.coord_e (hE.lift he))

@[nc] theorem RunsV.clm_coord_symm (hE : GoodDim m C E) :
    RunsV m C (fun a => (Coord.e (E a)).symm.toContinuousLinearMap) :=
  RunsV.clm ((GoodDim.const ℝ).piFin hE.runs hE.poly) hE
    (by intro _ _ _ he _ hx; exact hx.coord_symm (hE.lift he))

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem NCConst.clm_ofEquiv (f : W ≃L[ℝ] X) :
    letI := Coord.ofEquiv f
    NCConst f.toContinuousLinearMap := by
  let := Coord.ofEquiv f
  intro _ _
  exact RunsR.clm fun _ hx => (runsR_ofEquiv f).mp hx

theorem NCConst.clm_ofEquiv_symm (f : W ≃L[ℝ] X) :
    letI := Coord.ofEquiv f
    NCConst f.symm.toContinuousLinearMap := by
  let := Coord.ofEquiv f
  intro _ _
  apply RunsR.clm
  intro x hx
  exact (runsR_ofEquiv f).mpr
    (hx.congr (Eventually.of_forall fun _ => (f.apply_symm_apply _).symm))

end OAI.MathematicalPhysics.NewtonianGravity.NC
