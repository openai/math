module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSym

/-!
# Arithmetic of compact homogeneous symbols

`CompactSym` is the class of smooth homogeneous symbols parametrized
by the compact spatial variable and the solder (near identity). Basic
arithmetic for this algebra and its equivariant part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I J K : Type}

section
variable [Fintype I] [Fintype J] [Fintype K]

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {x : E} {A : E → Matrix I J ℂ}

theorem contDiffAt_zee :
    ContDiffAt ℝ k A x ↔ ∀ i j, ContDiffAt ℝ k (fun y => A y i j) x :=
  (contDiffAt_pi (Φ := fun y i j => A y i j)).trans
    (forall_congr' fun _ => contDiffAt_pi)

theorem Extensions.ContDiffAt.zee_elem (h : ContDiffAt ℝ k A x)
    (i : I) (j : J) : ContDiffAt ℝ k (fun y => A y i j) x :=
  contDiffAt_zee.mp h i j

open Action.Extensions

theorem Extensions.ContDiffAt.zee_mul {B : E → Matrix J K ℂ}
    (h : ContDiffAt ℝ k A x) (g : ContDiffAt ℝ k B x) :
    ContDiffAt ℝ k (fun y => A y * B y) x := by
  refine contDiffAt_zee.mpr fun i j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum (fun l _ => (h.zee_elem i l).mul (g.zee_elem l j))

theorem Extensions.ContDiffAt.zee_adj (h : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun y => (A y)ᴴ) x :=
  contDiffAt_zee.mpr fun j i => Complex.conjCLE.contDiff.contDiffAt.comp _ (h.zee_elem i j)

variable [DecidableEq I] {B : E → Matrix I I ℂ}

theorem Extensions.ContDiffAt.zee_det (h : ContDiffAt ℝ k B x) :
    ContDiffAt ℝ k (fun y => (B y).det) x := by
  have aux (σ : I → I) (s : Finset I) :
      ContDiffAt ℝ k (fun y => ∏ i ∈ s, B y (σ i) i) x := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using contDiffAt_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h.zee_elem (σ i) i).mul ih
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (aux σ _)

theorem Extensions.ContDiffAt.zee_inv (h : ContDiffAt ℝ k B x) (hne : (B x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => (B y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine (h.zee_det.inv hne).smul <| contDiffAt_zee.mpr fun i j => ?_
  simp only [adjugate_apply]
  refine (contDiffAt_zee.mpr ?_).zee_det
  intro l m
  simp only [updateRow_apply]
  by_cases hl : l = j
  · simp only [ite_eq_left hl]; exact contDiffAt_const
  · simp only [ite_eq_right hl]; exact h.zee_elem l m

end Entries

namespace CompactSym
open Action.Extensions

variable {m n : ℝ} {a b : ASym I J}

theorem congr (ha : CompactSym m a)
    (h : ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q ζ, ζ ≠ 0 → a q e ζ = b q e ζ) :
    CompactSym m b := by
  filter_upwards [ha, h.eventually_nhds] with e ha he
  intro q ζ hz
  refine ⟨(ha q ζ hz).1.congr_of_eventuallyEq ?_, fun r hr => ?_⟩
  · filter_upwards [continuous_snd.fst.continuousAt.eventually he,
      continuous_snd.snd.continuousAt.eventually (eventually_ne_nhds hz)] with w hwe hwz
    exact (hwe _ _ hwz).symm
  · rw [← he.self_of_nhds _ _ hz, ← he.self_of_nhds _ _ (smul_ne_zero hr.ne' hz)]
    exact (ha q ζ hz).2 _ hr

theorem zero : CompactSym m (0 : ASym I J) :=
  .of_forall fun _ _ _ _ => ⟨contDiffAt_const, fun _ _ => (smul_zero _).symm⟩

theorem const (c : Matrix J I ℂ) : CompactSym 0 (fun _ _ _ => c) :=
  .of_forall fun _ _ _ _ => ⟨contDiffAt_const, fun _ _ => by rw [Real.rpow_zero, one_smul]⟩

theorem one [DecidableEq I] : CompactSym 0 (1 : ASym I I) := const _

theorem add (ha : CompactSym m a) (hb : CompactSym m b) : CompactSym m (a + b) := by
  filter_upwards [ha, hb] with e ha hb
  intro q ζ hz
  simp only [Pi.add_apply]
  exact ⟨(ha q ζ hz).1.add (hb q ζ hz).1, fun r hr => by rw [smul_add,
    (ha q ζ hz).2 r hr, (hb q ζ hz).2 r hr]⟩

theorem neg (ha : CompactSym m a) : CompactSym m (-a) := by
  filter_upwards [ha] with e ha
  intro q ζ hz
  simp only [Pi.neg_apply]
  exact ⟨(ha q ζ hz).1.neg, fun r hr => by rw [smul_neg, (ha q ζ hz).2 r hr]⟩

theorem sub (ha : CompactSym m a) (hb : CompactSym m b) : CompactSym m (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ASym I J}
    (h : ∀ i ∈ s, CompactSym m (f i)) : CompactSym m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem smul (ha : CompactSym m a) (c : ℂ) : CompactSym m (c • a) := by
  filter_upwards [ha] with e ha
  intro q ζ hz
  simp only [Pi.smul_apply]
  exact ⟨(contDiffAt_const (c := c)).smul (ha q ζ hz).1, fun r hr => by
    rw [(ha q ζ hz).2 r hr, smul_comm c]⟩

theorem mul {b : ASym K I} (ha : CompactSym m a) (hb : CompactSym n b) :
    CompactSym (m+n) (fun q e ζ => a q e ζ * b q e ζ) := by
  filter_upwards [ha, hb] with e ha hb
  intro q ζ hz
  refine ⟨(ha q ζ hz).1.zee_mul (hb q ζ hz).1, fun r hr => ?_⟩
  rw [(ha q ζ hz).2 r hr, (hb q ζ hz).2 r hr, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.rpow_add hr]

theorem adj (ha : CompactSym m a) :
    CompactSym m (fun q e ζ => (a q e ζ)ᴴ) := by
  filter_upwards [ha] with e ha
  intro q ζ hz
  exact ⟨(ha q ζ hz).1.zee_adj, fun r hr => by
    rw [(ha q ζ hz).2 r hr, conjTranspose_smul, star_trivial]⟩

theorem inv [DecidableEq I] {a : ASym I I} (ha : CompactSym 0 a)
    (hne : ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q ζ, ζ ≠ 0 → (a q e ζ).det ≠ 0) :
    CompactSym 0 (fun q e ζ => (a q e ζ)⁻¹) := by
  filter_upwards [ha, hne] with e ha he
  intro q ζ hz
  exact ⟨(ha q ζ hz).1.zee_inv (he (sph.toSph q.1) ζ hz), fun r hr => by
    rw [(ha q ζ hz).2 r hr, Real.rpow_zero, one_smul, one_smul]⟩

theorem freeze (ha : CompactSym m a) : CompactSym m (fun q _ => a q 1) := by
  refine .of_forall fun e q ζ hz => ?_
  obtain ⟨h, p⟩ := Filter.Eventually.self_of_nhds ha q ζ hz
  exact ⟨h.comp (f := fun w : V 4 × Mat 4 4 × V 4 => (w.1, (1 : Mat 4 4), w.2.2)) (q.1, e, ζ)
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd.snd)), p⟩

end CompactSym

end

variable [Swap I] [Swap J] [Swap K]

section
variable (A B : Matrix I J ℂ)

theorem barFiber_apply (i j) : barFiber A i j = star (A (Swap.rev i) (Swap.rev j)) := rfl

theorem barFiber_zero : barFiber (0 : Matrix I J ℂ) = 0 :=
  Matrix.ext fun _ _ => star_zero _

theorem barFiber_add : barFiber (A+B) = barFiber A + barFiber B :=
  Matrix.ext fun _ _ => star_add ..

theorem barFiber_neg : barFiber (-A) = -barFiber A :=
  Matrix.ext fun _ _ => star_neg ..

theorem barFiber_sub : barFiber (A-B) = barFiber A - barFiber B :=
  Matrix.ext fun _ _ => star_sub ..

theorem barFiber_barFiber : barFiber (barFiber A) = A :=
  Matrix.ext fun _ _ => by simp only [barFiber_apply, Swap.involutive, star_star]

theorem barFiber_conjTranspose : barFiber Aᴴ = (barFiber A)ᴴ := rfl

theorem barFiber_smul_real (c : ℝ) : barFiber (c • A) = c • barFiber A :=
  Matrix.ext fun _ _ => by rw [barFiber_apply, Matrix.smul_apply, star_smul, star_trivial]; rfl

theorem barFiber_one [DecidableEq I] : barFiber (1 : Matrix I I ℂ) = 1 := by
  ext i j
  simp only [barFiber_apply, one_apply,
    (Function.Involutive.injective (Swap.involutive (I := I))).eq_iff]
  split
  · exact star_one _
  · exact star_zero _

theorem barFiber_mul [Fintype J] (B : Matrix J K ℂ) : barFiber (A * B) = barFiber A * barFiber B := by
  ext i k
  simp only [barFiber_apply, Matrix.mul_apply, star_sum, star_mul']
  exact (Equiv.sum_comp (Function.Involutive.toPerm _ Swap.involutive)
    (fun j => star (A (Swap.rev i) j) * star (B j (Swap.rev k)))).symm

end

namespace EquivariantSym

variable [Fintype I] [Fintype J] [Fintype K]
variable {i : Reflection → S3 → Matrix I I ℂ}
variable {j : Reflection → S3 → Matrix J J ℂ}
variable {k : Reflection → S3 → Matrix K K ℂ}
variable {a b : ASym I J}

theorem zero : EquivariantSym i j 0 :=
  .of_forall fun _ _ _ _ => ⟨barFiber_zero.symm, fun _ =>
    (Matrix.zero_mul ..).trans (Matrix.mul_zero ..).symm⟩

theorem one [DecidableEq I] : EquivariantSym i i 1 :=
  .of_forall fun _ _ _ _ => ⟨barFiber_one.symm, fun _ =>
    (Matrix.one_mul _).trans (Matrix.mul_one _).symm⟩

theorem add (ha : EquivariantSym i j a) (hb : EquivariantSym i j b) :
    EquivariantSym i j (a+b) := by
  filter_upwards [ha, hb] with e ha hb
  intro q ζ hz
  simp only [Pi.add_apply]
  exact ⟨by rw [barFiber_add, (ha q ζ hz).1, (hb q ζ hz).1], fun r => by
    rw [Matrix.add_mul, Matrix.mul_add, (ha q ζ hz).2 r, (hb q ζ hz).2 r]⟩

theorem neg (ha : EquivariantSym i j a) : EquivariantSym i j (-a) := by
  filter_upwards [ha] with e ha
  intro q ζ hz
  simp only [Pi.neg_apply]
  exact ⟨by rw [barFiber_neg, (ha q ζ hz).1], fun r => by
    rw [Matrix.neg_mul, Matrix.mul_neg, (ha q ζ hz).2 r]⟩

theorem sub (ha : EquivariantSym i j a) (hb : EquivariantSym i j b) :
    EquivariantSym i j (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem mul {b : ASym K I} (ha : EquivariantSym i j a) (hb : EquivariantSym k i b) :
    EquivariantSym k j (fun q e ζ => a q e ζ * b q e ζ) := by
  filter_upwards [ha, hb] with e ha hb
  intro q ζ hz
  refine ⟨by rw [barFiber_mul, (ha q ζ hz).1, (hb q ζ hz).1], fun r => ?_⟩
  dsimp only
  rw [Matrix.mul_assoc, (hb q ζ hz).2 r, ← Matrix.mul_assoc, (ha q ζ hz).2 r,
    Matrix.mul_assoc]

theorem adj [DecidableEq I] [DecidableEq J]
    (ha : EquivariantSym i j a) (hi : ∀ r q, (i r q)ᴴ * i r q = 1)
    (hj : ∀ r q, (j r q)ᴴ * j r q = 1) :
    EquivariantSym j i (fun q e ζ => (a q e ζ)ᴴ) := by
  filter_upwards [ha] with e ha
  intro q ζ hz
  refine ⟨by rw [barFiber_conjTranspose, (ha q ζ hz).1], fun r => ?_⟩
  have h := congrArg (fun M => i r q * Mᴴ * j r q) ((ha q ζ hz).2 r)
  simp only [conjTranspose_mul] at h
  rw [← Matrix.mul_assoc _ _ (a q e ζ)ᴴ, mul_eq_one_comm.mpr (hi r q), Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, hj, Matrix.mul_one] at h
  exact h

end EquivariantSym

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
