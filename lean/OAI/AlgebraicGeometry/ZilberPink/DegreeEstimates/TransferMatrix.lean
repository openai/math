module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.PairedAreas
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.RootTangents
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.FixesTensor

/-!
# A transfer matrix

Matching the detectors and checking the fixed-group bound
on the resulting level set, toward a period leaf in the tiny locus.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates Set AG MumfordTate Filter _root_.Topology

namespace OptimizationInput

variable (q : OptimizationInput)

abbrev Mat := Matrix q.d q.d ℤ

structure TransferData (τ : Root q.b) (p : q.Joint) (v : q.Col) (C : q.Mat) : Prop where
  intertwines : Intertwines q.X.n q.e C
  cuts : Cuts (q.H τ p) q.e (C *ᵥ v)

abbrev F (p : q.Joint) : Submodule ℂ (q.d → ℂ) := ((q.M p).eval q.e).F 0

abbrev Fil : Submodule ℂ (q.d → ℂ) := FlagInterpolation.std (wt q.e q.X.grade) 0

lemma K_eq (p d) :
    q.K p d = q.right d + lieAction q.e (q.X.ω.atVec (p ∘ q.ρ) (d ∘ q.ρ)) *ᵥ q.right p := by
  rw [← Form.act_atVec]
  rfl

lemma dt_eq (p d) : q.dt p d = (q.P p).val *ᵥ q.K p d := rfl

namespace PairedAreas

variable {q} {bnd : ℕ} {σ : Root q.a} {τ θ : Root q.b} {p : q.Joint} {v : q.Col}
    (a : q.PairedAreas bnd σ τ θ p v)
include a

open scoped Matrix.Norms.Elementwise in
lemma gate {w} (k : Cuts (q.H τ p) q.e w) :
    ∃ C, q.TransferData τ p v C ∧ ‖C‖ ≤ allowance (Fintype.card q.d) (‖v‖ + ‖w‖) := by
  obtain ⟨C,m,hc,hm,e,le⟩ := a.solo.tensorDetector.find w (fun g hg => k.keeps g (a.bridge hg))
  exact ⟨C,⟨hc,e.symm ▸ k.zsmul hm⟩,(le_max_left ..).trans le⟩

lemma origin : q.right p ∈ q.Fil := by
  have eq : q.right p = (q.P p)⁻¹.val *ᵥ column v := congrArg q.right a.graph_left.symm
  rw [eq,q.P_eq]
  exact ((keeps_iff_std a.good).mp a.solo.keeps).2

lemma step {y} (hy : y ∈ θ.hull p) : q.right y ∈ q.Fil :=
  FlagInterpolation.mem_std.mpr fun i hi =>
    a.records.vanishes (j := Sum.inr i) (by omega) (FlagInterpolation.mem_std.mp a.origin i hi) hy

lemma advance {w} (hw : w ∈ q.Fil) (y) : (q.P y).val *ᵥ w ∈ q.F y := by
  rw [q.P_eq, F, M, piece, eval_F_push (a.good.F _)]
  exact ⟨_,hw,rfl⟩

lemma hears {C} (k : q.TransferData τ p v C) {y} (hy : y ∈ θ.hull p)
    (he : act C (q.t y) = act C (q.t p)) :
    (q.M y).mt ≤ q.H τ p := by
  have h : FixesTensor (q.M y).mt q.e (C *ᵥ v) := by
    rw [keeps_iff]
    constructor
    · have k0 : FixesTensor (q.M p).mt q.e (C *ᵥ v) :=
        fun g hg => k.cuts.keeps g (le_sym a.seat.self hg)
      have wp := (keeps_iff.mp k0).1
      rwa [M, piece, eval_W_std (a.good.W _)] at wp ⊢
    · rw [a.periodValue,act_cast] at he
      change column _ ∈ q.F y
      rw [← he]
      exact act_F k.intertwines (a.advance (a.step hy) y)
  exact fun g hg => (k.cuts.mem_iff g).mpr (h g hg)

lemma tan_step {d} (hd : d ∈ θ.tan p) : q.right d ∈ q.Fil := by
  refine FlagInterpolation.mem_std.mpr fun i hi => ?_
  have e := θ.annihilate a.tiny (MvPolynomial.X (R := ℂ) (Sum.inr i)) (by
    filter_upwards [θ.hull_germ a.tiny] with y hy
    rw [MvPolynomial.aeval_X]
    exact FlagInterpolation.mem_std.mp (a.step hy) i hi) hd
  simp only [MvPolynomial.aeval_X] at e
  erw [(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : q.b => ℂ) (Sum.inr i)).fderiv] at e
  exact e

lemma muted {d} (hd : d ∈ θ.tan p) (h : q.left d = 0) :
    q.dt p d ∈ q.F p := by
  have e : d ∘ q.ρ = 0 := congrArg (fun y => y ∘ q.π) h
  rw [q.dt_eq,q.K_eq]
  apply a.advance
  rw [e]
  simpa [Form.atVec,lieAction_zero] using a.tan_step hd

end PairedAreas
end OptimizationInput
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
