module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationCompatibleMatrix
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivativePrimitive
import Mathlib.Tactic.NoncommRing

/-!
# Local calm existence

Integrability argument: given a holomorphic frame e whose connection
matrices A are themselves calm (untwisted), we can find a twist b on
the left making e calm. This requires integrating e DA e⁻¹.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG
variable {X I n : Type} [TopologicalSpace X] [Plots X] [Fintype I] [DecidableEq I]
    [Fintype n] [DecidableEq n] {x : X} {z : X → I → ℂ}
    {δ : CDer} {e : X → Matrix n n ℂ} {A : I → X → Matrix n n ℂ}

/-- A frame with calm connection matrices. -/
structure LocalDerivation (z : X → I → ℂ) (δ : CDer) (e : X → Matrix n n ℂ)
    (A : I → X → Matrix n n ℂ) (x : X) : Prop where
  iso : HolIsoAt z x
  hol : HolAt e x
  unit : IsUnit (e x)
  ax_e (i) : ax z i e x = e x * A i x
  calm (i) : MatrixCompatible z δ 0 0 (A i) x

namespace LocalDerivation

private lemma flat (ev : ∀ᶠ y in 𝓝 x, LocalDerivation z δ e A y) (i j) :
    A i x * A j x + ax z i (A j) x = A j x * A i x + ax z j (A i) x := by
  have h := ev.self_of_nhds
  have d i j : e x * (A i x * A j x + ax z i (A j) x) = ax z i (ax z j e) x := by
    rw [ax_congr h.iso (ev.mono fun _ p => p.ax_e j),ax_matmul h.iso h.hol (h.calm j).hol,
      h.ax_e,mul_add,mul_assoc]
  exact h.unit.mul_right_inj.mp (by rw [d,d,ax_symm h.iso h.hol])

private lemma closed {F : I → X → Matrix n n ℂ}
    (ev : ∀ᶠ y in 𝓝 x, LocalDerivation z δ e A y) (hF : ∀ i, HolAt (F i) x)
    (eq : ∀ᶠ y in 𝓝 x, ∀ i, F i y * e y = e y * matrixDeriv z δ 0 0 (A i) y)
    (i j) :
    ax z i (F j) x = ax z j (F i) x := by
  let D := matrixDeriv z δ (n := n) (m := n) 0 0
  have h := ev.self_of_nhds
  let P i j y := A i y * A j y + ax z i (A j) y
  have p : D (P i j) x = D (P j i) x :=
    coefficientDeriv_congr h.iso (ev.eventually_nhds.mono fun _ hy => flat hy i j) _
  have d i j : ax z i (F j) x * e x =
      e x * (D (P i j) x - (D (A i) x * A j x + D (A j) x * A i x)) := by
    have ci := h.calm i
    have cj := h.calm j
    have dp : D (P i j) x = (D (A i) x * A j x + A i x * D (A j) x) +
        ax z i (D (A j)) x :=
      (coefficientDeriv_add h.iso (ci.hol.lit_matmul cj.hol) (ax_hol h.iso cj.hol i) _).trans
        (congrArg₂ (· + ·) (matrixDeriv_mul h.iso ci.hol cj.hol δ 0 0 0) (cj.comm i).symm)
    have w := ax_congr h.iso (eq.mono fun _ hy => hy j) i
    rw [ax_matmul h.iso (hF j) h.hol,ax_matmul h.iso h.hol cj.good,h.ax_e,
      ← mul_assoc (F j x),eq.self_of_nhds j] at w
    rw [dp,eq_sub_of_add_eq w]
    unfold D matrixDeriv
    noncomm_ring
  exact h.unit.mul_left_inj.mp (by rw [d,d,p,add_comm (D (A i) x * _)])

lemma exists_calm (ev : ∀ᶠ y in 𝓝 x, LocalDerivation z δ e A y) :
    ∃ b, ∀ᶠ y in 𝓝 x, MatrixCompatible z δ b 0 e y := by
  let F i y := e y * matrixDeriv z δ 0 0 (A i) y * (e y)⁻¹
  have h := ev.self_of_nhds
  have eq : ∀ᶠ y in 𝓝 x, ∀ i, F i y * e y = e y * matrixDeriv z δ 0 0 (A i) y := by
    refine ev.mono fun y k i => ?_
    rw [show F i y = _ from rfl,mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp k.unit),mul_one]
  have hf (i) : HolAt (F i) x :=
    (h.hol.lit_matmul (h.calm i).good).lit_matmul (h.hol.lit_matInv h.unit)
  obtain ⟨H,hh,d⟩ := axis_primitive h.iso hf (by
    filter_upwards [ev.eventually_nhds,eventually_all.mpr fun i => (hf i).eventually,
      eq.eventually_nhds] with y k a t using closed k a t)
  let b y := H y - matrixDeriv z δ 0 0 e y * (e y)⁻¹
  have g : matrixDeriv z δ b 0 e =ᶠ[𝓝 x] fun y => H y * e y := by
    refine ev.mono fun y k => ?_
    rw [matrixDeriv,coefficientDeriv,matS,ms_act]
    unfold b
    rw [sub_mul,mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp k.unit),
      mul_one,matrixDeriv,coefficientDeriv,matS,ms_act,Pi.zero_apply,zero_mul]
    abel
  refine ⟨b,?_⟩
  filter_upwards [ev.eventually_nhds,hh.eventually,d,g.eventuallyEq_nhds,eq] with y ey u v w t
  have k := ey.self_of_nhds
  refine ⟨k.hol,(u.lit_matmul k.hol).congr w.symm,fun i => ?_⟩
  rw [ax_congr k.iso w,ax_matmul k.iso u k.hol,v,t,k.ax_e,
    coefficientDeriv_congr k.iso (ey.mono fun _ p => p.ax_e i)]
  change _ = matrixDeriv z δ b 0 _ y
  rw [matrixDeriv_mul k.iso k.hol (k.calm i).hol δ b 0 0,w.self_of_nhds,mul_assoc,add_comm]

end LocalDerivation
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
