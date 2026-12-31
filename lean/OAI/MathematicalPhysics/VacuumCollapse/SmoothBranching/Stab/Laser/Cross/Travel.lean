module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Shard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeDefs

/-!
# WKB crossing tests for traveling among laser rays

Here are two properties we want on station wave coefficients.

* regular: short passages near an ordinary event, possibly on a laser ray
* red: short passage through an event on the marked ray and out of the wedge

This is in I Eulerian coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Filter Topology Ultra WJ Port.HJ Wedge
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {ι : Type} [Fintype ι]

/-- We can launch along sufficiently short trajectories near this event, in either time
direction and for the operator or its transpose. We allow crossings of laser rays in
`dirty`, but not launching there or tracking the singular phase tangentially. -/
def RegularCriterion (ω : Scale) (A : Principal) (dirty : Set (V 4)) (k : V 4 → V 4)
    (n : ℕ) (e : Hy (V 4 → LC ι ℂ)) (y : V 4) : Prop :=
  ∀ p : V 4, ∃ δ : ℝ, 0 < δ ∧
    ∀ P : Passage,
      P.Good →
      Trajectory A P.σ P.x P.p (Set.Icc 0 P.H) →
      P.H ≤ δ →
      (∀ s ∈ Set.Icc 0 P.H, dist (P.x s) y < δ ∧ dist (P.p s) p < δ) →
      P.x 0 ∉ dirty →
      (∀ s ∈ Set.Icc 0 P.H, P.x s ∈ dirty →
        P.p s ⬝ᵥ A (P.x s) *ᵥ k (P.x s) ≠ 0) →
      ∀ (τ : Bool) (b : Hy ℝ) (q : Hy (V 4)) (c : Hy (V 4 → ι → ℂ)),
        Mid ω b →
        ‖q - P.p 0‖ ≺ 1 →
        Kick ω.sub (P.x 0) c →
        ∃ w, Shard ω P τ {n} Set.univ e b (fun x => q ⬝ᵥ x) c w ∧
          ∀ s ∈ Set.Icc 0 P.H, P.x s ∉ dirty →
            ∀ z : Hy (V 5), P.Here z → z 0 - s ≺ 1 → Clean ω w z

/-- In the absence of a laser the symbol jet bounds degrade only in the tip band,
and can be recovered upon restricting to smooth comoving curves. -/
def QuietExtras (ω : Scale) (P : Passage) (n : ℕ)
    (Z : Hy (V 4 → V 4)) (S : Sector) (y : V 4) (w : Hy (Wavelet ι)) : Prop :=
  ∀ z : Hy (V 5), P.Here z →
    Clean ω w z ∨
      (Ev (Z (sp z) ∈ S.band) ∧ ‖sp z - y‖ ≺ 1 ∧
        ∀ (a : Hy (ℝ → V 4)) (t : Hy ℝ), Ev (a t = sp z) →
          AllJetAt .base 1 a t →
          AllJetAt .base 1 (fun t' =>
            (Z (a t') - Z (sp z)) / S.r.scale4 (S.ρ (sp (Z (sp z))))) t →
          Gentle ω (n+2) w (fun t' => tx (z 0) (a t')) t)

/-- At a transverse hit on the marked ray we can launch from a short distance away, travel
through the event and leave the equation region `D`. Tracks an actual trajectory up to the
hit. `Z` is conversion to the aligned chart (limit `Z₀`). -/
def RedCriterion (ω : Scale) (A : Principal) (n : ℕ)
    (D : Hy (Set (V 4))) (e : Hy (V 4 → LC ι ℂ)) (y : V 4)
    (Z₀ : V 4 → V 4) (Z : Hy (V 4 → V 4)) (S : Sector) (quiet : Bool) : Prop :=
  ∀ (p : V 4) (σ : ℝ), (σ = 1 ∨ σ = -1) →
    0 < σ * ((jacmat Z₀ y) *ᵥ (A y *ᵥ p)) 1 →
    ∀ δ : ℝ, 0 < δ →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ P : Passage,
      P.Good ∧ Trajectory A σ P.x P.p (Set.Icc 0 h) ∧
      P.σ = σ ∧ P.H = 2 * h ∧ P.x h = y ∧ P.p h = p ∧
      (∀ s ∈ Set.Icc 0 P.H, dist (P.x s) y < δ ∧ dist (P.p s) p < δ) ∧
      Z₀ (P.x 0) ∈ S.lower ∧
      (∀ x : Hy (V 4), ‖x - P.x P.H‖ ≺ 1 → Ev (x ∉ D)) ∧
      ∀ (b : Hy ℝ) (q : Hy (V 4)) (c : Hy (V 4 → ι → ℂ)),
        Mid ω b →
        ‖q - P.p 0‖ ≺ 1 →
        Kick ω.sub (P.x 0) c →
        ∃ w, Shard ω P false {n} D e b (fun x => q ⬝ᵥ x) c w ∧
          (∀ z : Hy (V 5), P.Here z → Ev (sp (Z (sp z)) = 0) → Clean ω w z) ∧
          (quiet = true → QuietExtras ω P n Z S y w)

/-! ### Reading a shard on a transverse curve -/

open MeasureTheory

class ProbeAPI : Prop where
  /-- A smooth read along a curve is negligible when, in the passage halo and on
  the support of the read, we are away from endpoints, the covector is transverse,
  and the relevant symbol derivatives are controlled along the curve. -/
  probe {ι : Type} [Fintype ι] {ω : Scale} {P : Passage}
      {τ : Bool} {L : Set ℕ} {F : Hy (Set (V 4))} {e : Hy (V 4 → LC ι ℂ)}
      {b : Hy ℝ} {ξ : Hy (V 4 → ℝ)} {c : Hy (V 4 → ι → ℂ)}
      {w : Hy (Wavelet ι)} {s t : ℝ} {n : ℕ} {l : List (Fin 4)}
      {y : Hy (ℝ → V 4)}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {m : Hy (ℝ → (ι → ℂ) →L[ℝ] E)} {r : Hy ℝ}
      (hw : Shard ω P τ L F e b ξ c w) (hP : P.Good) (hb : Mid ω b)
      (hn : n ∈ L) (hl : l.length ≤ n+2)
      (hy : ∀ v : Hy ℝ, Ev (v ∈ Set.Icc s t) → AllJetAt .base 1 y v)
      (hr : r ≲[ω.poly] 1)
      (hm : ∀ v : Hy ℝ, Ev (v ∈ Set.Icc s t) → AllJetAt ω.sub r m v)
      (hg : ∀ v : Hy ℝ, Ev (v ∈ Set.Icc s t) → Ev (v ∈ tsupport m) →
        ∀ u : Hy ℝ, P.Halo (tx u (y v)) →
          Ev (v ∈ Set.Ioo s t) ∧
          1 ≲ P.p u ⬝ᵥ deriv y v ∧
          (Clean ω w (tx u (y v)) ∨ Gentle ω (n+2) w (fun v' => tx u (y v')) v)) :
    ‖∫ v in Set.Icc s t, m v (pds l (w.u P b) (y v))‖ ≺[ω.poly] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross
