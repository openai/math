module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Tail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersCoeff

/-!
# Passive mismatch

In rebasing, on the *original* exterior (including even the new passive
packet diamonds), synchronize two wave residuals with the oscillatory
fields switched off. At the passive packets we want to make corrections
without using the stress tape; at the active packets we want to leave
an already exact match untouched.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Plain

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK WJ EAlg
open Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped ContDiff Topology

sb_fix_matrix

local notation "X4" => V 4
local notation "Cd" => ContDiffAt ℝ ∞

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Quiet (G : Hy (Set X4)) (p : Hy (ℝ → X4 → E)) : Prop :=
  Ev (∀ z ∈ G, ∀ ℓ, p ℓ z = 0)

structure Dot (w : Theater) (n : ℕ) (p : Hy (ℝ → X4 → E)) : Prop where
  poly : ∃ k : ℕ, Ev (P1 k p)
  fleck (ℓ : ℝ) : Fleck w (p ℓ)
  odd : Odd n → Ev (p = 0)

lemma Dot.tail {w : Theater} {n : ℕ} {p : Hy (ℝ → X4 → E)} (h : Dot w n p) :
    Tail w n (fun b => b^n • p (Real.log b)) := by
  rcases Nat.even_or_odd n with e | e
  · obtain ⟨k, hp⟩ := h.poly
    have t (m : ℕ) (hm : m ≤ k+1) : Tail w n
        (fun b => b^n • ∑ i ∈ Finset.range m, P1.pw k i (Real.log b) • p i) := by
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, smul_zero]
        exact Tail.zero
      | succ m ih =>
        simp only [Finset.sum_range_succ, smul_add]
        exact (ih (by omega)).add (.mon le_rfl e (P1.pw_poly (Nat.le_of_succ_le_succ hm)) (h.fleck m))
    exact (t (k+1) le_rfl).congr (hp.mono fun hp => funext fun b =>
      congrArg _ (hp.interp (Real.log b)).symm)
  · refine Tail.zero.congr ?_
    filter_upwards [h.odd e] with _ e
    funext b
    simp only [e, Pi.zero_apply, smul_zero]

end

def R (s : Site) (u : Film) : Fabric :=
  project fun c z => Bank.form.resid (s.mint.param c u.β (-u.j) z, j2 (u.g ∘ putAt c) z)

def Sync (w a : Theater) (n : ℕ) (y x : Hist Film) : Prop :=
  Ev (∀ z ∈ a.site.exterior, Weak n (fun b => R w.site (y b) z - R a.site (x b) z))

structure Diff (w : Theater) (y x : Hist Film) : Prop where
  g : Tail w 2 (fun b => (y b).g - (x b).g)
  β : Tail w 2 (fun b => (y b).β - (x b).β)
  j : Tail w 2 (fun b => (y b).j - (x b).j)

def row (n : ℕ) (g : ℝ → Fabric) (β : ℝ → Cmd) (j : ℝ → Fabric) : ℝ → Film :=
  fun b => b^n • Film.mk (g (Real.log b)) 0 0 (β (Real.log b)) (j (Real.log b)) 0

def Same (G : Hy (Set X4)) (y x : Hist Film) : Prop :=
  Ev (∀ z ∈ G, ∀ b, (y b).g z = (x b).g z ∧
    (y b).β z = (x b).β z ∧ (y b).j z = (x b).j z)

/-- Input mechanism: can solve onto U, avoiding G, B. -/
structure Map (w a : Theater) (G U B : Hy (Set X4)) : Prop where
  cover : Ev (IsOpen G ∧ Cyl.X ⊆ a.site.exterior ∪ G ∧
    Set.EqOn w.site.g a.site.g G ∧ Set.EqOn w.site.T a.site.T G)
  tile (f : Hy Fabric) (hf : Fleck w f) (hg : Ev (Set.EqOn f 0 G)) :
    ∃ g : Hy Fabric, Fleck w g ∧
      Ev (Set.EqOn g 0 G ∧ Set.EqOn g 0 B ∧ Set.EqOn (w.site.mint.baseLin g 0 0) f U)

class API : Prop where
  lift {w a : Theater} {side : Bool} {Γ : Hy WaveFn} {y x : Hist Film} :
    w.Online → a.Online → w.Inherits a side →
    Form a .run Γ 0 (fun b _ => x b) → Diff w y x →
    ∀ n : ℕ, Ev (∀ z ∈ a.site.exterior,
      ((∀ k < n, cf k (fun b => R w.site (y b) z) = 0) →
        Weak n (fun b => R w.site (y b) z)) ∧
      (∀ b, Cd (y b).g z) ∧
      ∀ᶠ b in 𝓝[≠] (0:ℝ), Bank.Sound (project w.site.mint.par z) ((y b).g z))
  start {w a : Theater} {side : Bool} {Γ : Hy WaveFn} {y x : Hist Film} :
    w.Online → a.Online → w.Inherits a side →
    Form a .run Γ 0 (fun b _ => x b) → Diff w y x → Sync w a 2 y x
  changeBoth {w a : Theater} {side : Bool} {Γ : Hy WaveFn} {y x : Hist Film}
      {δ : Hist Film} {n : ℕ} :
    w.Online → a.Online → w.Inherits a side → 2 ≤ n →
    Form a .run Γ 0 (fun b _ => x b) → Diff w y x → Sync w a n y x →
    Shift a .run n (fun b _ => δ b) → Sync w a n (y+δ) (x+δ)
  correct {w a : Theater} {side : Bool} {Γ : Hy WaveFn} {y x : Hist Film}
      {G U B : Hy (Set X4)} {β : Hy (ℝ → Cmd)} {n : ℕ} :
    w.Online → a.Online → w.Inherits a side → 2 ≤ n →
    Form a .run Γ 0 (fun b _ => x b) → Diff w y x → Sync w a n y x →
    Map w a G U B → Same G y x → Dot w n β → Quiet G β →
    ∃ g j : Hy (ℝ → Fabric), Dot w n g ∧ Dot w n j ∧
      Quiet G g ∧ Quiet G j ∧ Quiet U j ∧ Quiet B g ∧
      Sync w a (n+1) (y + row n g β j) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Plain
