module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison

/-!
# Transfer of gentle geometry

Contracts in absolute ultrapower formulation, in chamber coordinates.
As in `Horizon.Comparison`, compare an internal geometry to an ordinary
model after centering at `τ`; around every center one sees such a model.
In each window use weak corrected ray comparison covering a closed shell;
the corrected lifted sheet converges through one derivative.

* Transfer of the exclusion of extra two-sided trapped rays, by compactness
  and normal contraction.
* For arenas (gentle toward the past), near starting phases give near
  past labels, and angular pullbacks from *any* infinite age are near the
  same label (Xc3.3). Label-rank and rail tests transfer. As in [V] B3.6
  this does not require convergence of label derivatives.

Also strong local comparison with a single model, yielding C¹ label convergence
and quantitative large-age bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
@[expose] public section
noncomputable section

open Bichar Set Filter Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Shell comparison against a model. -/
structure ShellWindow (r R : ℝ) (h : Hy Sheet) (g : Hy Met) (c : Hy Corr) (τ : Hy ℝ)
    (h₀ : Sheet) (g₀ : Met) : Prop where
  window : ∃ U, shell r R ⊆ U ∧ Window g c τ g₀ h₀ U
  tracks : Tracks 1 (h.corrected c) τ h₀

/-- Special case for arenas. -/
structure ArenaWindow (R : ℝ) (h : Hy Sheet) (g : Hy Met) (c : Hy Corr) (τ : Hy ℝ)
    (h₀ : Sheet) (g₀ : Met) : Prop extends ShellWindow 0 R h g c τ h₀ g₀ where
  arena : ∃ P ξ, h₀.Arena g₀ P R ξ

/-- Comparison through all translates. -/
structure Rolls (R : ℝ) (h : Hy Sheet) (g : Hy Met) (c : Hy Corr) : Prop where
  target : Ev (∃ P ξ, h.Arena g P R ξ ∧ c.shift P = c)
  freeze : ∀ τ : Hy ℝ, ∃ h₀ g₀, ArenaWindow R h g c τ h₀ g₀

/-- Conclusions for nearby starts in an arena window. Time `s` is global;
`s-τ` is local in the window. -/
structure Tail (R : ℝ) (h : Hy Sheet) (g : Hy Met) (c : Hy Corr) (τ : Hy ℝ)
    (h₀ : Sheet) (g₀ : Met) (s : Hy ℝ) (e : Hy Phase) (s₀ : ℝ) (e₀ : Phase) : Prop where
  label : Near (𝓝 (h₀.label g₀ s₀ e₀)) (h.label g s e)
  project (t : Hy ℝ) : Near atBot (t - τ) →
    Near (𝓝 (h₀.label g₀ s₀ e₀)) (h.project g s e t)
  defect (t : Hy ℝ) : Near atBot (t - τ) → Near (𝓝 0) (h.defect t (pRay g s e t))
  rank : h₀.SkyRank g₀ s₀ e₀ → Ev (h.SkyRank g s e)

  /-- Nondegeneracy along variations converging in corrected
  coordinates (it suffices that they converge there after normalizing). -/
  variation {v₀ : Phase} :
    fderiv ℝ (h₀.label g₀ s₀) e₀ v₀ ≠ 0 →
    ∀ v : Hy Phase,
    Near (𝓝 (fderiv ℝ normed e₀ v₀)) (fderiv ℝ (normed ∘ c.dress s) e v) →
    Ev (fderiv ℝ (h.label g s) e v ≠ 0) ∧
      ∀ t : Hy ℝ, Near atBot (t - τ) → Ev ((phaseD (ray g) s e t v).1 ≠ 0)
  /-- When comparing with the graph ray through a direction separated
  from the label, angular separation at any infinite age dominates
  radial gap. -/
  angular (t : Hy ℝ) : Near atBot (t - τ) →
    ∀ {x : Hy (V 3)}, Ev (rad x = 1) →
    ∀ {x₀ : V 3}, Near (𝓝 x₀) x → x₀ ≠ h₀.label g₀ s₀ e₀ →
    ∀ ε : ℝ, 0 < ε →
      Ev (|h.gap (tx t (ray g s e t).1)| <
        ε * dist (angle (ray g s e t).1) (h.step g s x t))
  /-- In the nontrapped case one cannot stay to infinite future. -/
  short : h₀.defect s₀ (normed e₀) ≠ 0 →
    ∀ t : Hy ℝ, Near atTop (t - τ) → ¬ Ev (Through g (shell 0 R) s e t)

class GentleTransferAPI : Prop where
  /-- Transfer uniqueness of trapped rays in the shell. -/
  transfer_only {r R : ℝ} {h : Hy Sheet} {g : Hy Met} (c : Hy Corr)
      {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
      (ht : Ev (∃ P, h.Setting g P r R))
      (hf : ∀ τ : Hy ℝ, ∃ h₀ g₀ P₀,
        ShellWindow r R h g c τ h₀ g₀ ∧
        h₀.Setting g₀ P₀ r R ∧ h₀.Strict g₀ σ 1 ∧ h₀.Only g₀ (shell r R)) :
    Ev (h.Only g (shell r R))

  /-- Similarly if testing only the closed overlap side of the sheet. -/
  transfer_only_exterior {r R : ℝ} {h : Hy Sheet} {g : Hy Met} (c : Hy Corr)
      {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
      (ht : Ev (∃ P, h.Setting g P r R))
      (hf : ∀ τ : Hy ℝ, ∃ h₀ g₀ P₀,
        ShellWindow r R h g c τ h₀ g₀ ∧
        h₀.Setting g₀ P₀ r R ∧ h₀.Strict g₀ σ 1 ∧
        h₀.Only g₀ (shell r R ∩ h₀.exterior σ)) :
    Ev (h.Only g (shell r R ∩ h.exterior σ))

  /-- Long-tail comparison. -/
  tail {R : ℝ} {h : Hy Sheet} {g : Hy Met} {c : Hy Corr} (hr : Rolls R h g c)
      {τ : Hy ℝ} {h₀ : Sheet} {g₀ : Met} (hw : ArenaWindow R h g c τ h₀ g₀)
      {s : Hy ℝ} {e : Hy Phase} {s₀ : ℝ} {e₀ : Phase}
      (hs : Near (𝓝 s₀) (s - τ)) (he : Near (𝓝 e₀) e)
      (hx : Ev (rad e.1 ≤ R)) (hp : e₀.2 ≠ 0) :
    Tail R h g c τ h₀ g₀ s e s₀ e₀

  /-- Transfer a rail (all vertex tests). -/
  transfer_rail {R : ℝ} {h : Hy Sheet} {g : Hy Met} (c : Hy Corr)
      {x₀ : V 3} {x : Hy (V 3)} (hx : Near (𝓝 x₀) x)
      (ht : Ev (∃ P ξ, h.Arena g P R ξ ∧ c.shift P = c))
      (hf : ∀ τ : Hy ℝ, ∃ h₀ g₀, ArenaWindow R h g c τ h₀ g₀ ∧ h₀.Rail g₀ R x₀) :
    Ev (h.Rail g R x)

export GentleTransferAPI (transfer_only transfer_only_exterior transfer_rail)

namespace Rolls
export GentleTransferAPI (tail)
end Rolls

/-! ## Strong comparison

Here metrics converge through two derivatives, three at the sheet.
No correction, a single model; the target periods remain limited.
We obtain C¹ convergence of labels and quantitative estimates through
infinite age, with rates expressed using the *model* value of ξ.
-/

/-- Strong local assumptions. -/
structure High (h : Hy Sheet) (g : Hy Met) (h₀ : Sheet) (g₀ : Met)
    (ξ : ℝ) (U : Set (V 4)) : Prop where
  labeling : ∃ P₀, h₀.Labeling g₀ P₀ ξ
  target : ∃ B : ℝ, Ev (∃ P ≤ B, ∃ ξ', h.Labeling g P ξ')
  inside : h₀.InRegion U
  base : BaseLimit uf (fun _ => g) g₀ U
  metric : TendsCOn 2 uf (fun _ => g) g₀ U
  better : ∀ s x, TendsCAt 3 uf (fun _ => g) g₀ (h₀.pt s x)
  sheet : TendsCOn 1 uf (fun _ => h.state) h₀.state {v | rad v.2 = 1}

/-- Model past ray in label basin and comparison region. -/
def RayHere (h₀ : Sheet) (g₀ : Met) (U : Set (V 4)) (s : ℝ) (e : Phase) : Prop :=
  h₀.Approaches g₀ s e ∧ ∀ t ≤ s, tx t (ray g₀ s e t).1 ∈ U

structure HighTail (h : Hy Sheet) (g : Hy Met) (h₀ : Sheet) (g₀ : Met)
    (ξ : ℝ) (s₀ : ℝ) (e₀ : Phase) (s : Hy ℝ) (e : Hy Phase) (t : Hy ℝ) : Prop where
  /-- Frequency and flow derivative bounds. -/
  upper : Near (𝓝 0) (Real.exp (0.9*ξ*(-t)) * mult g s e t)
  lower : Near atTop (Real.exp (1.1*ξ*(-t)) * mult g s e t)
  jac : Near (𝓝 0) (Real.exp (2*ξ*t) * ‖phaseD (ray g) s e t‖)
  /-- Slow lower bound for spatial derivative. -/
  slow {v : Hy Phase} {v₀ : Phase} :
    Near (𝓝 v₀) v → fderiv ℝ (h₀.label g₀ s₀) e₀ v₀ ≠ 0 →
      Near atTop (Real.exp (0.001*ξ*(-t)) * ‖(phaseD (ray g) s e t v).1‖)
  /-- A radial gap lower bound when starting inside the sheet. -/
  gap : h₀.gap (tx s₀ e₀.1) < 0 → Ev (∀ u x, 0 < h.facing u x) →
    Near atBot (Real.exp (2*ξ*(-t)) * h.gap (tx t (ray g s e t).1))

class GentleHighAPI : Prop where
  approaches {h : Hy Sheet} {g : Hy Met} {h₀ : Sheet} {g₀ : Met} {ξ U}
      (H : High h g h₀ g₀ ξ U) {s e} (ha : RayHere h₀ g₀ U s e)
      {s' : Hy ℝ} {e' : Hy Phase} (hs : Near (𝓝 s) s') (he : Near (𝓝 e) e') :
    Ev (h.Approaches g s' e')

  label {h : Hy Sheet} {g : Hy Met} {h₀ : Sheet} {g₀ : Met} {ξ U}
      (H : High h g h₀ g₀ ξ U) {s e} (ha : RayHere h₀ g₀ U s e) :
    TendsCAt 1 uf (fun _ (p : ℝ × Phase) => h.label g p.1 p.2)
      (fun p => h₀.label g₀ p.1 p.2) (s, e)

  project {h : Hy Sheet} {g : Hy Met} {h₀ : Sheet} {g₀ : Met} {ξ U}
      (H : High h g h₀ g₀ ξ U) {s e} (ha : RayHere h₀ g₀ U s e)
      {t : Hy ℝ} (ht : Near atBot t) :
    TendsCAt 1 uf (fun _ (p : ℝ × Phase) => h.project g p.1 p.2 t)
      (fun p => h₀.label g₀ p.1 p.2) (s, e)

  track {h : Hy Sheet} {g : Hy Met} {h₀ : Sheet} {g₀ : Met} {ξ U}
      (H : High h g h₀ g₀ ξ U) {s e} (ha : RayHere h₀ g₀ U s e)
      {t : Hy ℝ} (ht : Near atBot t) :
    TendsCAt 1 uf (fun _ (p : ℝ × Phase) =>
      Real.exp (0.7*ξ*(-t)) • (pRay g p.1 p.2 t - h.phase t (h.labelAt g p.1 p.2 t)))
      0 (s, e)

  tail {h : Hy Sheet} {g : Hy Met} {h₀ : Sheet} {g₀ : Met} {ξ U}
      (H : High h g h₀ g₀ ξ U) {s e} (ha : RayHere h₀ g₀ U s e)
      {s' : Hy ℝ} {e' : Hy Phase} (hs : Near (𝓝 s) s') (he : Near (𝓝 e) e')
      {t : Hy ℝ} (ht : Near atBot t) :
    HighTail h g h₀ g₀ ξ s e s' e' t

  /-- Angular separation lower bound for a pair with distinct labels. -/
  separates {h : Hy Sheet} {g : Hy Met} {h₀ : Sheet} {g₀ : Met} {ξ U}
      (H : High h g h₀ g₀ ξ U)
      {s e f} (ha : RayHere h₀ g₀ U s e) (hb : RayHere h₀ g₀ U s f)
      (hne : h₀.label g₀ s e ≠ h₀.label g₀ s f)
      {s' : Hy ℝ} {e' f' : Hy Phase}
      (hs : Near (𝓝 s) s') (he : Near (𝓝 e) e') (hf : Near (𝓝 f) f')
      {t : Hy ℝ} (ht : Near atBot t) :
    Near atTop (Real.exp (0.001*ξ*(-t)) *
      dist (angle (ray g s' e' t).1) (angle (ray g s' f' t).1))

namespace High
export GentleHighAPI (approaches label project track tail separates)
end High

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
