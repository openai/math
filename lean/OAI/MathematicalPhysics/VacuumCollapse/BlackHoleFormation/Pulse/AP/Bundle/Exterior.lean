module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# Exterior derivative of a horizontal form

`extD_form`: for an equivariant row, AP curl is ordinary exterior derivative
plus a spin connection term. Apply `scalar_rule` to each component; the weight
correction agrees with the exterior derivative of the frame form (`extD_ζ`, etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped CR

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {m : ℕ∞ω} {p : Pt}

lemma contDiffAt_ζ (hp : p.u ≠ 0) : ContDiffAt ℝ m ζ p :=
  ((contDiffAt_zForm hp).comp p contDiffAt_id.snd).clm_comp contDiffAt_const

lemma contDiffAt_omega (hp : p.u ≠ 0) : ContDiffAt ℝ m omega p :=
  ((contDiffAt_aForm hp).comp p contDiffAt_id.snd).clm_comp contDiffAt_const

lemma diff_ζ (hp : p.u ≠ 0) : DifferentiableAt ℝ ζ p :=
  (contDiffAt_ζ hp (m := 1)).differentiableAt (by decide)

lemma diff_omega (hp : p.u ≠ 0) : DifferentiableAt ℝ omega p :=
  (contDiffAt_omega hp (m := 1)).differentiableAt (by decide)

private lemma extD_angular (A : Q → Q →L[ℝ] ℂ) (ha : ContDiffAt ℝ 1 A p.u) (d e : Pt) :
    extD (fun y : Pt => (A y.u).comp (.snd _ _ _)) p d e = extD A p.u d.u e.u := by
  let f : Pt →L[ℝ] Q := .snd _ _ _
  have h := extD_pull (f := f) (p := p) (A := A)
    f.contDiff.contDiffAt (ha.differentiableAt (by decide)) d e
  unfold pull at h
  simp only [ContinuousLinearMap.fderiv] at h
  exact h

lemma extD_ζ (hp : p.u ≠ 0) (d e : Pt) :
    extD ζ p d e = -2 * ww (omega p) (ζ p) d e :=
  (extD_angular zForm (contDiffAt_zForm hp) d e).trans (d_zForm hp d.u e.u)

lemma extD_omega (hp : p.u ≠ 0) (d e : Pt) :
    extD omega p d e = (1 / 2 : ℂ) * ww (ζ p) (cc (ζ p)) d e :=
  (extD_angular aForm (contDiffAt_aForm hp) d e).trans (d_aForm hp d.u e.u)

lemma extD_ζbar (hp : p.u ≠ 0) (d e : Pt) :
    extD (fun x => cc (ζ x)) p d e = 2 * ww (omega p) (cc (ζ p)) d e := by
  rw [extD_cc (diff_ζ hp), extD_ζ hp]
  simp only [ww, cc_apply, map_mul, map_neg, map_ofNat, map_sub, omega_apply, conj_aForm]
  ring

lemma contDiffAt_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Pt} {r : E → Row} {x : E}
    (hp : ContDiffAt ℝ m P x) (hu : (P x).u ≠ 0) (hr : ContDiffAt ℝ m r x) :
    ContDiffAt ℝ m (fun y => form (P y) (r y)) x := by
  have h := contDiffAt_pi.mp hr
  have z := (contDiffAt_ζ hu).comp x hp
  have c := contDiffAt_cc z
  have mul {B : E → Form} (i) (hb : ContDiffAt ℝ m B x) :
      ContDiffAt ℝ m (fun y => r y i • B y) x := (h i).smul hb
  exact (((mul 0 contDiffAt_const).add (mul 1 z)).add (mul 2 c)).add (mul 3 contDiffAt_const)

lemma diff_form (hp : p.u ≠ 0) {r : Pt → Row} (hr : DifferentiableAt ℝ r p) :
    DifferentiableAt ℝ (fun q => form q (r q)) p := by
  have h := contDiffAt_form (x := (p, r p)) (m := 1) contDiffAt_id.fst hp contDiffAt_id.snd
  exact (h.differentiableAt (by decide)).comp p (differentiableAt_id.prodMk hr)

private lemma swap (M : Fin 4 → Fin 4 → ℂ) (d e : Row) :
    pair₂ (fun i j => M j i - M i j) d e =
      pair (fun j => pair (M j) d) e - pair (fun i => pair (M i) e) d := by
  apring

lemma extD_form (hp : p.u ≠ 0) (k : ℤ)
    {r : Pt → Row} (hr : DifferentiableAt ℝ r p)
    (hs : ∀ c : ℂ, c ≠ 0 → r (p.turn c) = turn k c (r p))
    (d e : Pt) :
    pair₂ (curl 1 r p) (line p d) (line p e) =
      extD (fun q => form q (r q)) p d e + 2 * k * ww (omega p) (form p (r p)) d e := by
  let M (i) := D 1 (fun q => r q i) p
  refine (swap M _ _).trans ?_
  have h (i) := differentiableAt_pi.mp hr i
  have hi (i) (d') :
      pair (M i) (line p d') = fderiv ℝ (fun q => r q i) p d' +
        2 * ((k : ℂ) + wt i) * omega p d' * r p i := by
    have hv := scalar_rule hp (k + wt i) (h i) (fun c hc => congrFun (hs c hc) i) d'
    rw [Int.cast_add] at hv
    exact hv.symm
  simp only [hi]
  have hv := differentiableAt_const (𝕜 := ℝ) (x := p) dvf
  have hw := differentiableAt_const (𝕜 := ℝ) (x := p) dwf
  have hz := diff_ζ hp
  have hb := diff_cc hz
  unfold form
  have mul {B : Pt → Form} (i) (hb : DifferentiableAt ℝ B p) :
      DifferentiableAt ℝ (fun y => r y i • B y) p := (h i).fun_smul hb
  have s := (mul 0 hv).fun_add (mul 1 hz)
  rw [extD_add (s.fun_add (mul 2 hb)) (mul 3 hw),
    extD_add s (mul 2 hb), extD_add (mul 0 hv) (mul 1 hz),
    extD_smul (h 0) hv, extD_smul (h 1) hz, extD_smul (h 2) hb, extD_smul (h 3) hw,
    extD_ζ hp, extD_ζbar hp, extD_const, extD_const]
  simp only [pair, line, ww, add_apply, smul_apply, smul_eq_mul, cc_apply, wt_0, wt_1, wt_2, wt_3,
    quad_0, quad_1, quad_2, quad_3, Int.cast_one, Int.cast_neg, Int.cast_zero]
  have vv (x) : dvf x = (x.v : ℂ) := rfl
  have vw (x) : dwf x = (x.w : ℂ) := rfl
  simp only [vv, vw]
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle
