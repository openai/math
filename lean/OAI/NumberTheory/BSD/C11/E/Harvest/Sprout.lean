module
public import OAI.NumberTheory.BSD.C11.D.Bench.Spec
public import OAI.NumberTheory.BSD.C11.B.Starter.Initial
public import OAI.NumberTheory.BSD.C11.E.Harvest.Mild

/-!
# Sprouting: from initials to a warm start
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Filter Topology
open scoped Matrix

namespace OAI.NumberTheory.BSD.C11

open E D GFrame

variable {C : Stage} [C.Tensor] [C.Full]

namespace E
open Walk

lemma exists_plane {ι : Type} (h : Vec →ₗ[ℝ] QCol ι) :
    ∃ m : HPlane ι, ∀ x, ray m x = h x := by
  refine ⟨Matrix.of (fun i j => h (unit j) i ()), fun x => ?_⟩
  have e : ∑ j, x j • unit j = x := by ext; simp [unit, Pi.single_apply]
  conv_rhs => rw [← e, map_sum]
  apply Matrix.ext
  rintro i ⟨⟩
  simp only [ray, Matrix.mul_apply, Matrix.of_apply, QCol.ofReal_apply, Matrix.sum_apply,
    map_smul, Matrix.smul_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, Algebra.commutes]; rfl

lemma input_d {ι : Type} (F : Frame ι 2) (x : Vec) :
    input F true x = ∑ j, x j • ((F j).1, (0 : ι → ℝ)) := by
  apply Prod.ext <;> simp [input, run_def, inject]

lemma right_zero {ι : Type} (F : Frame ι 2) (x : Vec) :
    input F true x = ((input F true x).1,0) := by simp [input, run_def, inject]

end E

namespace Initial
open Walk

variable (k : Initial C)

abbrev scene : Scene C where
  X := k.X
  ι := k.tab.Ax
  slate := k.slate
  T := k.tab.Both
  S := k.tab.Row
  grid := k.grid
  lines := k.lines

def rational : Set (Frame k.tab.P 2) :=
  {F | ∃ b : ℕ, 0 < b ∧ ∃ Y : DPlane k.tab.Both, ∀ w : VecZ,
    k.tab.dprobe k.δ (input F true ((b:ℝ) • rvec w)) = rvec (Y *ᵥ w)}

lemma rational_dense : Dense k.rational := by
  intro F
  let lift (u : Fin 2 → k.tab.P → ℝ) : Frame k.tab.P 2 := fun j => (u j, (F j).2)
  have e : Continuous lift := by unfold lift; fun_prop
  have h := k.tab.dense_dprobe k.δ (Fin 2) (fun j => (F j).1)
  refine closure_mono ?_ (mem_closure_image e.continuousAt h)
  rintro _ ⟨u, ⟨b,hb,f⟩, rfl⟩
  choose z hz using f
  refine ⟨b,hb,Matrix.of (fun i j => z j i), fun w => ?_⟩
  rw [input_d, map_sum]
  ext i
  simp only [map_smul, lift, Finset.sum_apply, Pi.smul_apply, rvec_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Int.cast_sum, Int.cast_mul, hz]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [C.TensorFlat] [C.TensorVol]
variable {k} {β : Set.Ioc (0:ℝ) 1} {σ : C.KLin Kalg} {a K ε : ℝ}

lemma ValidBench.sow [GFrame.Palette] (V : k.ValidBench β) (h : k.Good σ a β K ε)
    (s : V.bench.State) {U : Frame V.bench.ι 2} (hU : U ∈ k.rational) :
    let t : Paymaster := ⟨V.bench,U,s,h.toGood.vol_X⟩
    ∃ f : Sowing k.scene, t.Fit β f := by
  intro t
  obtain ⟨m,hm⟩ := exists_plane (k.probeH.comp (input U false))
  obtain ⟨B,hB,Y,hY⟩ := hU
  let f : Sowing k.scene := ⟨m,Y,B,t.voucher⟩
  replace hm : ∀ x, ray f.m x = k.probeH (input U false x) := hm
  let z w := input U true ((B:ℝ) • rvec w)
  replace hY (w : VecZ) : k.probeD ((z w).1,0) = rvec (Y *ᵥ w) := by
    rw [← show z w = _ from right_zero ..]; exact hY w
  have r : f.Ready := {
    pos := hB
    null := fun i w => V.null (hY w) i
    split := h.toGood.splits_probe
    h := t.payableH (m := f.m) V.h_lift fun x => by rw [hm]; exact V.h_test _
    d := t.payableD fun w => by
      change (t.B.d.view (t.B.test true (z w))).CallPart _
      rw [show z w = _ from right_zero ..]
      exact V.d_test (hY w)
  }
  refine ⟨f,r,t.receipt,V.kappa_false,?_,?_⟩
  · intro x y
    rw [hm, hm]; exact V.h_e ..
  · intro x y
    simp only [wdot, mul_assoc]
    exact f.day.night_cov β _ _ r.split _ V.mass t.rate
      (fun x i => by rw [hm]; exact V.h_lane _ _) _ _

end Initial

variable {M : ℕ → Stage} [∀ n, (M n).Tensor] [∀ n, (M n).Full]
  [∀ n, (M n).TensorFlat] [∀ n, (M n).TensorVol]
  {S : InitialSeries M} {σ : ∀ n, (M n).KLin Kalg} {a : ℝ} {β : Set.Ioc (0:ℝ) 1}

theorem InitialSeries.Good.sprout [BuildBench] [Extraction] [GFrame.Palette]
    (h : S.Good σ a β) :
    ∃ f, StrictMono f ∧
      ∃ (α : ℝ) (y : ∀ n, Sowing (S.stage (f n)).scene), Warm β α y := by
  let v := BuildBench.valid h
  obtain ⟨α,Z,p,-,e⟩ := Extraction.extract _ v.inputs
  obtain ⟨f,hf,s,U,hU,o⟩ := e 2 le_rfl _ (fun n => (S.stage n).rational_dense)
  let t n : Paymaster :=
    ⟨(v.stage (f n)).bench, U n, s n, (h.stage (f n)).blue.vol⟩
  have mild : Paymaster.Mild t α Z := o
  choose y hy using fun n => (v.stage (f n)).sow (h.stage (f n)) (s n) (hU n)
  exact ⟨f,hf,α,y,mild.warm p hy⟩

end OAI.NumberTheory.BSD.C11
