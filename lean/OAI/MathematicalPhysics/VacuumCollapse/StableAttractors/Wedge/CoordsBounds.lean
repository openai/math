module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

-- internal

/-!
# Coordinate estimates on anisotropic shells

Depth and coordinate maps with natural derivative costs, radius comparisons
in a given gauge, and symbol bounds on powers of the radius.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open scoped Dominance

open Cyl Gauge

/-! ## Depth and coordinate maps -/

section
variable (G : Gauge) (b : Rates) (c : ℋ ℝ)

-- begin internal

private theorem sym_depth_comp {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] {f : ℋ (E → ℝ)} {p : ℋ E} {w : ℋ (ι → ℝ)}
    (hf : G.Drift ⊤ f p w 1) (a : ℝ) :
    G.Sym ⊤ (fun q => depth b c (f q) ^ a) p w (depth b c (f p) ^ a) := by
  simp only [depth_rpow]
  apply Drift.exp _ Dom.refl
  exact (hf.sub (.const c)).clm (ContinuousLinearMap.mul ℝ ℝ (a * b.κ))

private theorem depth_time (p : ℋ (X 4)) (w : ℋ (X 3)) (a : ℝ) :
    G.Sym ⊤ (fun q : X 4 => depth b c (q 0) ^ a) p
      (X.cons 1 w) (depth b c (p 0) ^ a) :=
  sym_depth_comp G b c (f := fun q : X 4 => q 0)
    (Drift.coord_self 0 (by simp only [X.cons_zero, mul_one]; exact Dom.refl)) a

-- end internal

theorem sym_depth (t : ℋ ℝ) (a : ℝ) :
    G.Sym ⊤ (fun s : ℝ => depth b c s ^ a) t 1 (depth b c t ^ a) := /-impl-/
  sym_depth_comp G b c (f := fun t => t)
    (Drift.coord_self () (by rw [Pi.one_apply, mul_one]; exact Dom.refl)) a

theorem sym_depth_first (p : ℋ (X 4)) (a : ℝ) :
    G.Sym ⊤ (fun q : X 4 => depth b c (q 0) ^ a) p
      (X.cons 1 0) (depth b c (p 0) ^ a) := /-impl-/
  depth_time ..

variable (o : ℋ (X 3)) {G} {p : ℋ (X 4)} (i : Fin 3)

/-- Expression in comoving coordinates of the aligned coordinate
difference has symbol cost 1 in that variable, 1 in time. -/
theorem sym_com (hp : G.Dom (p i.succ) 1) :
    G.Sym ⊤ (fun q : X 4 => com o b c q i.succ - o i) p
      (X.cons 1 (Pi.single i 1)) (depth b c (p 0) ^ wt b i) := /-impl-/ by
  simp only [com, X.cons_succ, Pi.add_apply, add_sub_cancel_left, dil_apply, X.tail_apply]
  let w := X.cons 1 (Pi.single i 1)
  have h : G.Sym ⊤ (fun q : X 4 => q i.succ) p w 1 := by
    refine Drift.sym (Drift.coord_self i.succ ?_) hp
    simp only [w, X.cons_succ, Pi.single_eq_same, mul_one]
    exact Dom.refl
  simpa only [mul_one] using (depth_time G b c p _ (wt b i)).mul h

/-- Comoving coordinate estimate as a function on aligned. -/
theorem sym_uncom (hp : G.Dom (uncom o b c p i.succ) 1) :
    G.Sym ⊤ (fun q : X 4 => uncom o b c q i.succ) p
      (X.cons 1 (Pi.single i (depth b c (p 0) ^ (-wt b i)))) 1 := /-impl-/ by
  simp only [uncom, X.cons_succ, dil_apply, Real.inv_rpow (depth_pos ..).le,
    ← Real.rpow_neg (depth_pos ..).le, Pi.sub_apply, X.tail_apply] at hp ⊢
  let s : ℋ ℝ := depth b c (p 0) ^ (-wt b i)
  have pos : Ev (0 < s) := Ev.all (Real.rpow_pos_of_pos (depth_pos ..) _)
  change G.Dom (s * _) _ at hp
  let w : ℋ (X 4) := X.cons 1 (Pi.single i s)
  have h : G.Sym ⊤ (fun q : X 4 => q i.succ - o i) p w s⁻¹ := by
    apply Drift.sym
    · refine Drift.sub (Drift.coord_self i.succ ?_) (.const _)
      simp only [w, X.cons_succ, Pi.single_eq_same]
      dominance
    · dominance
  refine ((depth_time G b c p _ (-wt b i)).mul h).mono ?_
  change G.Dom (s * s⁻¹) 1
  dominance

end

/-! ## Radius -/

namespace Weights

variable {b : Rates} (h : Weights b) {G : Gauge} {θ : ℋ (X 2)} {d : ℋ ℝ}
include h

-- begin internal

private theorem cmp :
    (G.Dom (rho b θ) 1 ↔ G.Dom θ 1) ∧
    (G.Dom (1 : ℋ ℝ) (rho b θ) ↔ G.Dom (1 : ℋ ℝ) ‖θ‖) := by
  have lo : Ev (min (rho b θ ^ αs b 0) (rho b θ ^ αs b 1) ≤ len θ) :=
    Ev.all (h.rho_compare θ).1
  have hi : Ev (len θ ≤ max (rho b θ ^ αs b 0) (rho b θ ^ αs b 1)) :=
    Ev.all (h.rho_compare θ).2
  constructor <;> constructor <;> intro <;>
    dominance [Ev.all (len_le θ), Ev.all (len_nonneg θ), Ev.all (h.rho_nonneg θ),
      Ev.all (norm_le_len θ), (h 0).1, (h 1).1]

-- end internal

theorem rho_dom_one : G.Dom (rho b θ) 1 ↔ G.Dom θ 1 := /-impl-/ h.cmp.1

theorem one_dom_rho : G.Dom (1 : ℋ ℝ) (rho b θ) ↔ G.Dom (1 : ℋ ℝ) ‖θ‖ := /-impl-/ h.cmp.2

theorem rho_dom (hd : Ev (0 < d)) :
    G.Dom (rho b θ) d ↔ G.Dom (adil b d⁻¹ θ) 1 := /-impl-/ by
  have eq : Ev (rho b (adil b d⁻¹ θ) = d⁻¹ * rho b θ) :=
    hd.mono fun pos => h.rho_adil (inv_nonneg.mpr pos.le)
  rw [← h.rho_dom_one]
  constructor <;> intro h' <;> dominance

theorem dom_rho (hd : Ev (0 < d)) :
    G.Dom d (rho b θ) ↔ G.Dom (1 : ℋ ℝ) ‖adil b d⁻¹ θ‖ := /-impl-/ by
  have eq : Ev (rho b (adil b d⁻¹ θ) = d⁻¹ * rho b θ) :=
    hd.mono fun pos => h.rho_adil (inv_nonneg.mpr pos.le)
  rw [← h.one_dom_rho]
  constructor <;> intro h' <;> dominance

theorem rho_dom_coord (hd : Ev (0 ≤ d)) :
    G.Dom (rho b θ) d ↔ ∀ i, G.Dom (θ i) (d ^ αs b i) := /-impl-/ by
  constructor
  · intro hr i
    dominance [(h i).1, Ev.all (h.rho_nonneg θ), Ev.all (h.coord_le θ i)]
  intro hb
  rcases Ev.or_iff.mp (hd.mono fun h => h.eq_or_lt) with hz | hp
  · have zero i : Ev (θ i = 0) := by dominance [(h i).1, hb i]
    have zr : Ev (rho b θ = 0) := by
      evt [zero 0, zero 1] with h₀ h₁
      have : θ = 0 := by ext i; fin_cases i <;> assumption
      simp [this]
    dominance
  rw [h.rho_dom hp]
  apply Dom.pi
  intro i
  simp only [adil_apply]
  dominance [hb i]

/-- Symbol bounds for powers of the radius. -/
theorem sym_rho (G : Gauge) (a : ℝ) (hne : Ev (θ ≠ 0)) :
    G.Sym ⊤ (fun y : X 2 => rho b y ^ a) θ
      (fun i => rho b θ ^ (-αs b i)) (rho b θ ^ a) := /-impl-/ by
  let d : ℋ ℝ := rho b θ
  have hp : Ev (0 < d) := hne.mono fun h' => h.rho_pos.mpr h'
  have safe : G.Safe (shell 2) (adil b d⁻¹ θ) :=
    Safe.of_compact (isCompact_shell 2) (hne.mono fun h' => h.rho_norm h')
  have reg : COn ⊤ (fun y => rho b y ^ a) (shell 2) := by
    intro y hy
    have ny := ne_zero_of_mem_shell hy
    exact (h.rho_smooth ny).rpow_const_of_ne (h.rho_pos.mpr ny).ne'
  let w : ℋ (X 2) := fun i => d ^ (-αs b i)
  have resc : G.Sym ⊤ (adil b d⁻¹) θ w 1 := by
    refine Sym.pi fun i => ?_
    have coord : G.Sym ⊤ (fun y : X 2 => y i) θ w (d ^ αs b i) := by
      refine Drift.sym (Drift.coord_self i (by unfold w; dominance)) ?_
      have : Ev (|θ i| ≤ d ^ αs b i) := Ev.all (h.coord_le θ i)
      dominance
    exact ((Sym.const (a := d⁻¹ ^ αs b i) Dom.refl).mul coord).mono (by dominance)
  have unit := resc.drift.smooth reg safe
  refine (((Sym.const (a := d ^ a) Dom.refl).mul unit).mono
    (by simp only [mul_one]; exact Dom.refl)).congr ?_
  evt [hp]
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  rw [h.rho_adil (inv_nonneg.mpr hp.le), ← Real.mul_rpow hp.le
    (mul_nonneg (by positivity) (h.rho_nonneg y)), mul_inv_cancel_left₀ hp.ne']

end Weights

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
