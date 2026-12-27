module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Jet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differential forms in coordinates

`good_room_iff`: on a Euclidean space, a form is Good iff smooth
as a function. `roomD`: the usual differential formula using a
basis. Hence uniqueness of the exterior derivative value.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

open Filter Set Function TopologicalSpace Module
open scoped Topology ContDiff ComplexConjugate

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {M : Stage X} {N : Stage Y} {P : Stage Z}
variable {x : X} {y : Y} {f : X → Y} {g : Y → X}
variable {i : ℤ} {u v : X → ℂ} {a b : M.Form} {da db : Blade (M.Tx x)}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section Euclidean
variable {z : E} {u : E → ℂ} {α β : E → Blade E}

lemma SmoothAt.smooth_rawDf (h : (Room E).SmoothAt (Room ℂ) u z) :
    (Room E).SmoothAt (Room (Blade E)) ((Room E).rawDf u) z :=
  h.fderiv.clm Blade.ofCL

lemma room_fn (u : E → ℂ) :
    (Room E).fn u = fun z => u z • (1 : Blade E) :=
  funext fun _ => (Room E).fn_apply ..

lemma Good.smooth {α : (Room E).Form} (h : (Room E).Good α z) :
    (Room E).SmoothAt (Room (Blade E)) α z := by
  obtain ⟨_,h⟩ := h
  induction h with
  | basic hu => rw [room_fn]; exact hu.smul ((Room E).smoothAt_const _)
  | more _ hu ih => exact ih.mul hu.smooth_rawDf
  | add _ _ i j => exact i.add j
  | congr _ e ih => exact ih.congr e

lemma Good.continuousAt (h : (Room E).Good α z) : ContinuousAt α z :=
  h.smooth.continuousAt

lemma Good.contDiffAt (h : (Room E).Good α z) : ContDiffAt ℝ ∞ α z :=
  h.smooth.contDiffAt

lemma Good.differentiableAt (h : (Room E).Good α z) : DifferentiableAt ℝ α z :=
  h.smooth.differentiableAt

lemma rawDf_linear (l : Cov E) :
    (Room E).rawDf l = fun _ => Blade.of l := by
  funext z; rw [rawDf_apply,← D_eq_dv,D_linear]; rfl

lemma DJet.const (c : Blade E) : (Room E).DJet z (fun _ => c) 0 := by
  induction c using Blade.induction with
  | scalar w => simpa using! (DJet.one (M := Room E) (x := z)).smul w
  | add _ _ i j => simpa using! i.add j
  | mul l c ih =>
    have h := (DJet.df (smooth_linear l z)).mul ih
    rw [rawDf_linear,zero_mul,mul_zero,add_zero] at h
    exact h

lemma good_const (c : Blade E) : (Room E).Good (fun _ => c) z := (DJet.const c).good

lemma good_room_iff :
    (Room E).Good α z ↔ (Room E).SmoothAt (Room (Blade E)) α z := by
  refine ⟨Good.smooth, fun h => ?_⟩
  let b := finBasis ℂ (Blade E)
  let c i x := b.coord i (α x)
  have hc i : (Room E).SmoothAt (Room ℂ) (c i) z :=
    h.linear ((b.coord i).restrictScalars ℝ)
  have e : α = ∑ i, c i • (fun _ : E => b i) := by
    funext x; rw [Finset.sum_apply]; exact (b.sum_repr _).symm
  rw [e]; exact (Room E).good_sum fun i _ => (good_const _).smul_fn (hc i)

lemma good_room_global_iff :
    (∀ z, (Room E).Good α z) ↔ ContDiff ℝ ∞ α := by
  simp only [good_room_iff,← smooth_room_iff]; rfl

lemma Good.eval (h : (Room E).Good α z) (vs : List E) :
    (Room E).SmoothAt (Room ℂ) (fun z => Blade.eval vs (α z)) z :=
  h.smooth.linear ((Blade.eval vs).restrictScalars ℝ)

lemma good_room_iff_eval :
    (Room E).Good α z ↔
      ∀ vs : List E, (Room E).SmoothAt (Room ℂ) (fun z => Blade.eval vs (α z)) z := by
  refine ⟨Good.eval, fun h => good_room_iff.mpr ?_⟩
  exact smoothAt_detect (fun vs => (Blade.eval vs).restrictScalars ℝ)
    (fun a k => Blade.eval_ext fun vs => (k vs).trans (map_zero _).symm) h

variable {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)

/-- Real-coordinate formula. -/
def roomD (α : E → Blade E) (z : E) : Blade E :=
  ∑ i, Blade.of (Blade.realDual b i) * (Room E).dv α z (b i)

lemma roomD_congr (e : α =ᶠ[𝓝 z] β) : roomD b α z = roomD b β z := by
  unfold roomD; rw [dv_congr (Room E) e]

lemma roomD_add (h : (Room E).Good α z) (k : (Room E).Good β z) :
    roomD b (fun z => α z + β z) z = roomD b α z + roomD b β z := by
  unfold roomD
  rw [h.smooth.dv_add k.smooth]
  simp [mul_add, Finset.sum_add_distrib]

lemma roomD_mul (h : (Room E).Good α z) (k : (Room E).Good β z) :
    roomD b (fun z => α z * β z) z =
      roomD b α z * β z + Blade.odd (α z) * roomD b β z := by
  unfold roomD
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.smooth.dv_mul k.smooth, mul_add,← mul_assoc,← mul_assoc _ (α z)]
  rw [Blade.of_mul _ (α z),mul_assoc (Blade.odd _)]

lemma roomD_fn (h : (Room E).SmoothAt (Room ℂ) u z) :
    roomD b ((Room E).fn u) z = (Room E).rawDf u z := by
  rw [room_fn,roomD,rawDf_apply,← Blade.realDual_sum b ((Room E).dv u z), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.dv_smul ((Room E).smoothAt_const _), dv_const]
  change _ * ((Room E).dv u z (b i) • 1 + u z • (0 : Blade E)) = _
  simp
  rfl

lemma roomD_rawDf (h : (Room E).SmoothAt (Room ℂ) u z) :
    roomD b ((Room E).rawDf u) z = 0 := by
  let H := (Room E).dv (fderiv ℝ u) z
  have sym (v w : E) : H v w = H w v :=
    h.contDiffAt.isSymmSndFDerivAt (by simp) v w
  have dH (v : E) :
      (Room E).dv (fun z => Blade.ofCL (fderiv ℝ u z)) z v =
      Blade.of (H v).toLinearMap := by
    rw [h.fderiv.dv_clm]; rfl
  have e : roomD b ((Room E).rawDf u) z =
      ∑ i, ∑ j, H (b i) (b j) • (Blade.of (Blade.realDual b i) * Blade.of (Blade.realDual b j)) := by
    change roomD b (fun z => Blade.ofCL (fderiv ℝ u z)) z = _
    rw [roomD]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [dH,← Blade.realDual_sum b (H (b i)).toLinearMap,map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,mul_smul_comm]; rfl
  apply (smul_eq_zero.mp (show (2:ℂ) • roomD b ((Room E).rawDf u) z = 0 from ?_)).resolve_left
    (by norm_num)
  rw [two_smul,e]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [sym,Blade.of_swap,smul_neg,neg_add_cancel]

lemma DJet.room {α : (Room E).Form} {c} (h : (Room E).DJet z α c) :
    roomD b α z = c := by
  induction h with
  | basic hu => exact roomD_fn b hu
  | more ha hu ih =>
    exact (roomD_mul b ha.good hu.good_rawDf).trans (by
      rw [ih,roomD_rawDf b hu,mul_zero,add_zero])
  | add h k i j => exact (roomD_add b h.good k.good).trans (congrArg₂ _ i j)
  | congr _ e ih => exact (roomD_congr b e.symm).trans ih

end Euclidean

lemma DJet.unique (h : M.DJet x a da) (k : M.DJet x a db) : da = db := by
  let c := M.chart x
  have eq := (h.pull_DTo c.smooth_inv c.eq).room (finBasis ..)
  rw [(k.pull_DTo c.smooth_inv c.eq).room] at eq
  apply Eq.symm
  have := congrArg (Blade.pull (M.DTo _ (M.coord x) x (M.coord x x))) eq
  rw [Blade.pull_pull,Blade.pull_pull,c.DTo_left rfl,Blade.pull_id,Blade.pull_id] at this
  exact this

variable (M)

/-! ## Total differential existence

Extend at each point linearly; correct the grading, then conjugation. -/

private lemma exists_dx (x) :
    ∃ d : M.Form →ₗ[ℂ] Blade (M.Tx x),
      (∀ a da, M.DJet x a da → d a = da) ∧
      (∀ i a, d (M.part i a) = Blade.part (i+1) (d a)) := by
  let S := (M.goodSubalgebra x).toSubmodule
  choose g spec using (fun a : S => (show ∃ da, M.DJet x a da from a.2))
  let f : S →ₗ[ℂ] Blade (M.Tx x) :=
    { toFun := g
      map_add' := fun a b => (spec (a+b)).unique ((spec a).add (spec b))
      map_smul' := fun z a => (spec (z • a)).unique ((spec a).smul z) }
  obtain ⟨h,e⟩ := f.exists_extend
  have he a da (k : M.DJet x a da) : h a = da :=
    (DFunLike.congr_fun e ⟨a,k.good⟩).trans ((spec _).unique k)
  refine ⟨_,?_,M.total.shift_part Blade.total 1 h⟩
  intro a da k
  rw [M.total.shift_eq,he _ _ k]
  intro i
  rw [he _ _ (k.part i)]
  exact Blade.deg_part ..

lemma exists_d :
    ∃ d : M.Form →ₗ[ℂ] M.Form,
      (∀ x a da, M.DJet x a da → d a x = da) ∧
      (∀ i a, d (M.part i a) = M.part (i+1) (d a)) ∧
      (∀ a, d (M.bar a) = M.bar (d a)) := by
  choose dx e p using M.exists_dx
  let f := LinearMap.pi dx
  have fp i a : f (M.part i a) = M.part (i+1) (f a) :=
    funext fun x => p x i a
  let d : M.Form →ₗ[ℂ] M.Form :=
    { toFun := fun a => (2:ℂ)⁻¹ • (f a + M.bar (f (M.bar a)))
      map_add' := by
        intro a b
        rw [map_add,map_add,map_add,map_add,add_add_add_comm,smul_add]
      map_smul' := by
        intro z a
        rw [map_smul,bar_smul,map_smul,bar_smul,starRingEnd_self_apply,← smul_add,smul_comm]
        rfl }
  have df a : d a = (2:ℂ)⁻¹ • (f a + M.bar (f (M.bar a))) := rfl
  refine ⟨d, ?_, ?_, ?_⟩
  · intro x a da k
    have ex b db (kb : M.DJet x b db) : f b x = db := e _ _ _ kb
    rw [df,Pi.smul_apply,Pi.add_apply,bar_apply,ex _ _ k,ex _ _ k.bar, Blade.bar_bar,
      ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · intro i a
    rw [df,fp,bar_part,fp,bar_part,df,map_smul,map_add]
  · intro a
    rw [df,bar_bar,df,bar_smul,map_add,bar_bar,map_inv₀,map_ofNat,add_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
