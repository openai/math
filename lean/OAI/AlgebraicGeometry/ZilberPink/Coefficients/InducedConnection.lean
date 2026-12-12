module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InducedComparison
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Inducing a connection by étale base change of differentials
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace EtaleBasis

open KaehlerDifferential Filter

variable {H J : Hall} {I : Type}
  [Algebra H.A J.A] [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A]
  [DecidableEq I] [Fintype I] (g : EtaleBasis H J I)

local notation "F" => KaehlerDifferential.map ℚ ℚ H.A J.A

lemma expand (ξ : Ω[J.A⁄ℚ]) :
    ∃ c : I → Ω[H.A⁄ℚ], ξ = ∑ i, g.b i • F (c i) := by
  suffices ∀ s : J.A, ∃ c : I → Ω[H.A⁄ℚ], s • ξ = ∑ i, g.b i • F (c i) by
    simpa using this 1
  induction ξ using (isBaseChange_of_formallyEtale ℚ H.A J.A).inductionOn with
  | smul a x h =>
    intro s
    simpa only [← mul_smul] using h (s*a)
  | add x y h k =>
    intro s
    obtain ⟨c,hc⟩ := h s
    obtain ⟨d,hd⟩ := k s
    exact ⟨fun i => c i + d i, by simp only [map_add, smul_add, hc, hd, Finset.sum_add_distrib]⟩
  | tmul x =>
    intro s
    refine ⟨fun i => g.b.repr s i • x, ?_⟩
    conv_lhs => rw [← g.b.sum_repr s, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_assoc, smul_comm]

def coexpand (ξ : Ω[J.A⁄ℚ]) : I → Ω[H.A⁄ℚ] := by
  classical
  exact if ξ = 0 then 0 else (g.expand ξ).choose

lemma rejoin (ξ : Ω[J.A⁄ℚ]) :
    ∑ i, g.b i • F (g.coexpand ξ i) = ξ := by
  classical
  by_cases h : ξ = 0
  · simp [h, coexpand]
  · rw [coexpand, ite_eq_right h]
    exact (g.expand ξ).choose_spec.symm

variable {n : Type} [DecidableEq n] [Fintype n] (V : Coeff J n)

def step (j : I) (u v : n) : Ω[J.A⁄ℚ] :=
  g.b j • V.omega u v + if u = v then D ℚ J.A (g.b j) else 0

def connection : Matrix (I × n) (I × n) Ω[H.A⁄ℚ] :=
  of fun i j => g.coexpand (g.step V j.1 i.2 j.2) i.1

lemma griff (h : V.Good) (i j : I × n) (d : V.grade i.2 < V.grade j.2 - 1) :
    g.connection V i j = 0 := by
  have e : i.2 ≠ j.2 := fun e => by rw [e] at d; omega
  simp [connection, step, h.griff _ _ d, e, coexpand]

lemma glass (a : Plot H) (i) : Glass (fun z => g.sheetLift i (a.pt z)) 0 := by
  obtain ⟨k,e,p,d⟩ := g.sheetLift_inv i
  obtain ⟨u,h,_,b⟩ :=
    a.glass.exists_pass k (by rw [e]; exact g.et) _ (d (a.pt 0))
  exact h.congr (b.mono (fun z hz => (p (u z)).symm.trans (congrArg _ hz)))

def plot (a : Plot H) (i : I) : Plot J :=
  ⟨_, (g.glass a i).cont, (g.glass a i).hol⟩

variable (a : Plot H)

lemma hit (i) (ξ) : (g.plot a i).hit (F ξ) = a.hit ξ :=
  (g.plot a i).disk.contractDifferential_map (δ := a.disk) (fun b =>
    .of_forall (fun z => DFunLike.congr_fun (g.sheetLift_over i (a.pt z)).symm b)) ξ

lemma lift_step (i j u v) :
    ∑ k, J.eval (g.sheetLift i (a.pt 0)) (g.b k) * a.hit (g.connection V (k,u) (j,v)) =
      J.eval (g.sheetLift i (a.pt 0)) (g.b j) * (g.plot a i).hit (V.omega u v) +
        if u = v then (g.plot a i).hit (D ℚ J.A (g.b j)) else 0 := by
  have h := congrArg (g.plot a i).hit (g.rejoin (g.step V j u v))
  simp only [map_sum, LinearMap.map_smulₛₗ, smul_eq_mul, g.hit, step, map_add] at h
  rw [apply_ite (g.plot a i).hit, map_zero] at h
  exact h

lemma fits (h : V.Good) (i j) :
    HasDerivAt (fun z => (g.P V (a.pt z)).val i j)
      (((g.P V (a.pt 0)).val * (g.connection V).map a.hit) i j) 0 := by
  obtain ⟨i,u⟩ := i; obtain ⟨j,v⟩ := j
  let s := g.sheetLift i (a.pt 0)
  let b := g.plot a i
  have e : ((g.P V (a.pt 0)).val * (g.connection V).map a.hit) (i,u) (j,v) =
      b.hit (D ℚ J.A (g.b j)) * (V.P s).val u v +
      J.eval s (g.b j) * ((V.P s).val * V.omega.map b.hit) u v := by
    rw [mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [P_apply, map_apply]
    simp_rw [mul_comm _ ((V.P _).val _ _), mul_assoc, ← Finset.mul_sum, g.lift_step]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_apply, map_apply, Finset.mul_sum, s, b]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  rw [e]
  simp only [P_apply]
  exact (b.der (g.b j)).mul (h.fits b u v)

end EtaleBasis
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
