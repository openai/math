module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Prints
public import OAI.NumberTheory.Langlands.Jensen.TameGaussian
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # Tameness of Gaussian readings -/

@[expose] public section

noncomputable section
open Filter ProbabilityTheory OAI.NumberTheory.Langlands.BLine OAI.NumberTheory.Langlands.Jensen

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {K : LabelKit} {p : Nat.Primes} {A : Lab K} {s : Script K}
variable {d : Stencil s.samples}
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {x : Tilt p (Cp p) → s.samples.Draw p A}

variable {C : Ac.{0}} [Tensor C] [Rows C] {B : Row C}
variable (hd : d.Valid s) (hV : IsOpen V) (hS : V ⊆ S.region) (hx : x ∈ d p S V A)
include hd hV hS hx

theorem Stencil.Valid.tame_prints {T : LMS C} {f : Tilt p (Cp p) → T B} {w}
    (hp : Prints s x f w)
    (hg : ∀ z, pt z ∈ V → displacement 0 (f z) = gaussianReal 0 (dist (f z) 0 ^ 2).toNNReal) :
    TameOn V f := by
  refine .of_gaussian (hd.continuous_prints hV hS hx hp) (fun q hq ↦ ?_)
  obtain ⟨D,hD⟩ := hd.bound_prints hV hS hx w
  have e : ∀ᶠ z in q.cn, pt z ∈ V := tendsto_pt_cn q (hV.mem_nhds hq)
  exact ⟨D, e.mono fun z hz ↦ ⟨hD hp le_rfl z hz, hg z hz⟩⟩

theorem Stencil.Valid.uniformTame_prints {E : Type*} {T : E → LMS C}
    {f : (e : E) → Tilt p (Cp p) → T e B} (W : ℝ)
    (hp : ∀ e, ∃ w ≤ W, Prints s x (f e) w)
    (hg : ∀ e z, pt z ∈ V →
      displacement 0 (f e z) = gaussianReal 0 (dist (f e z) 0 ^ 2).toNNReal) :
    UniformTameOn V f := by
  refine .of_gaussian ?_ ?_
  · intro z hz δ d
    filter_upwards [hd.equi_prints hV hS hx W z hz δ d] with y hy
    intro e
    obtain ⟨w,hw,hp'⟩ := hp e
    rw [dist_comm]
    exact hy hp' hw
  · intro q hq
    obtain ⟨D,hD⟩ := hd.bound_prints hV hS hx W
    have eq : ∀ᶠ z in q.cn, pt z ∈ V := tendsto_pt_cn q (hV.mem_nhds hq)
    use D
    filter_upwards [eq] with z hz
    intro e
    obtain ⟨w,hw,hp'⟩ := hp e
    exact ⟨hD hp' hw z hz, hg e z hz⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
