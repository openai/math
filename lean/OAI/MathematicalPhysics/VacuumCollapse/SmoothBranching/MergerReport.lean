module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManTendsMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Chamber information for downstream constructions

Convergence and joining, through high orders, on windows shifted by
numbers of periods.

In chamber I we work in the cylinder radius .1302 through a small
negative time margin (launched at 0). In chamber E the cylinder is
extended spatially to a torus, globally in time too. Matching on an
annular buffer is required just through a small positive time margin
(fold at 0). We give slicing and regularity also on the entire
extension.

The drift tends to zero **in increments**. Thus useful forms of
convergence are
(a) comparison of normalized fields (`tends`, `tends_c`), and
(b) comparison to the physical station in **constant** length units
chosen anew on each window (`window`). This file includes the
translations giving (b).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix

sb_fix_matrix

open Set Filter World BaseStation
open scoped Topology ContDiff Matrix.Norms.Elementwise

abbrev deepI := deeper (atTop : Filter ℕ)

def IField.unit [IField] (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (stamp (IField.c n) t)

lemma IField.unit_pos [IField] (n : ℕ) (t : ℝ) : 0 < IField.unit n t :=
  Real.exp_pos _

namespace Merger
open SmoothBranching.Extensions

variable [Run] [BaseStation] [IField]

/-- Comparison in chamber I. -/
class ITracks : Prop where
  tends {p : V 4} : -IField.margin < p 0 → rad (sp p) < 0.1302 →
    TendsCAt (order Run.r) deepI
      (fun nk p => IField.i nk.1 (tx (nk.2 * P) 0 + p))
      BaseStation.i p
  smooth : ∀ᶠ n in atTop, ∀ p : V 4, -IField.margin < p 0 → rad (sp p) < 0.1302 →
    ContDiffAt ℝ ∞ (IField.phys n) p ∧ Sliced (IField.phys n p)
  temporal : ∀ᶠ n in atTop, ∀ p : V 4, 0 ≤ p 0 → radClock (sp p) ∈ Icc 0 1 →
    ∀ v, (Cone.ofSlice (IField.phys n p)).causal v → v ≠ 0 →
      0 < fderiv ℝ (fun q => switch q 0) p v
  tends_c (t : ℝ) :
    TendsCAt (order Run.r) deep
      (fun nk s => IField.c nk.1 (-(nk.2 * P) + s) - IField.c nk.1 (-(nk.2 * P))) 0 t
  drift : ∀ᶠ n in atTop, IField.c n 0 = 0 ∧ ContDiff ℝ ∞ (IField.c n)

/-- Comparison and matching in chamber E. -/
class ETracks [EField] : Prop where
  tends (p : V 4) :
    TendsCAt (order Run.r) deep
      (fun nk p => EField.e nk.1 (tx (nk.2 * P) 0 + p))
      BaseStation.e p
  reg : ∀ᶠ n in atTop, ContDiff ℝ (order Run.r) (EField.phys n) ∧
    ∀ p, Sliced (EField.phys n p)
  over : 2 * EField.o < IField.margin
  short : EField.o < P
  matched : ∀ᶠ n in atTop, ∀ p : V 4, p 0 < EField.o →
    radClock (sp p) ∈ Icc (-EField.o) 1 →
    EField.phys n p = Coord.pullback switch (IField.phys n) p

omit [Run] [BaseStation] [IField] in
private lemma exp_sq (u : ℝ) : Real.exp u ^ 2 = Real.exp (2 * u) := by
  simpa using (Real.exp_nat_mul u 2).symm

variable [ITracks]
namespace ITracks

lemma increments (t : ℝ) :
    TendsCAt (order Run.r) deep
      (fun nk s =>
        stamp (IField.c nk.1) (-(nk.2 * P) + s) - stamp (IField.c nk.1) (-(nk.2 * P)))
      (stamp 0) t := by
  refine (contDiffAt_id.tendsCAt.neg.add (tends_c t)).congr ?_ ?_
  · filter_upwards with ⟨nk, s⟩
    simp only [stamp, id_eq]
    abel
  · filter_upwards with s
    rfl

lemma increments_I (t : ℝ) :
    TendsCAt (order Run.r) deepI
      (fun nk s =>
        stamp (IField.c nk.1) (nk.2 * P + s) - stamp (IField.c nk.1) (nk.2 * P))
      (stamp 0) t := by
  have h : Tendsto (fun k : ℕ => -(k : ℤ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  simpa using (increments t).reindex h.deeper

lemma unit_ratio (t : ℝ) :
    Tendsto (fun nk => IField.unit nk.1 (nk.2 * P + t) / IField.unit nk.1 (nk.2 * P))
      deepI (𝓝 (Real.exp (-t))) := by
  simpa only [IField.unit, stamp, Pi.zero_apply, add_zero, Real.exp_sub] using
    ((increments_I t).tendsto_apply tendsto_const_nhds).rexp

lemma window {p : V 4} (ht : -IField.margin < p 0)
    (hx : rad (sp p) < 0.1302) :
    TendsCAt (order Run.r) deepI
      (fun nk => Coord.window (IField.phys nk.1) (nk.2 * P) (IField.unit nk.1 (nk.2 * P)))
      BaseStation.gi p := by
  have h : ContDiffAt ℝ (order Run.r) (fun q : V 4 => q 0) p := by fun_prop
  have h' := h.tendsCAt.andThen (increments_I (p 0))
  have he := h'.post (g := fun z => Real.exp (2 * z)) (by fun_prop)
  refine (he.smul (tends ht hx)).congr ?_ (.refl ..)
  filter_upwards with ⟨nk, q⟩
  rw [Coord.window, IField.phys, contracting, smul_smul]
  dsimp only [IField.unit]
  rw [mul_sub, Real.exp_sub, exp_sq]
  rw [div_eq_inv_mul, Pi.add_apply, tx_zero]

lemma «local» {p : V 4} (ht : -IField.margin < p 0)
    (hx : rad (sp p) < 0.1302) :
    TendsCAt (order Run.r) atTop IField.phys BaseStation.gi p := by
  have h : Tendsto (fun n => (n, 0)) atTop deepI := tendsto_deeper_of_fst tendsto_id
  refine ((window ht hx).reindex h).congr ?_ (.refl ..)
  filter_upwards [tendsto_fst.eventually drift] with ⟨n, q⟩ hn
  simp [Coord.window, IField.unit, stamp, hn.1]

end ITracks

variable [EField] [ETracks]
namespace ETracks

lemma window (p : V 4) :
    TendsCAt (order Run.r) deep
      (fun nk => Coord.window (EField.phys nk.1) (nk.2 * P) (IField.unit nk.1 (-(nk.2 * P))))
      BaseStation.ge p := by
  have h : ContDiffAt ℝ (order Run.r) (fun q : V 4 => -(q 0)) p := by fun_prop
  have h' := h.tendsCAt.andThen (ITracks.increments (-(p 0)))
  have he := h'.post (g := fun z => Real.exp (2 * z)) (by fun_prop)
  refine (he.smul (tends p)).congr ?_ (.refl ..)
  filter_upwards with ⟨nk, q⟩
  rw [Coord.window, EField.phys, expanding, smul_smul]
  dsimp only [IField.unit]
  rw [mul_sub, Real.exp_sub, exp_sq]
  rw [div_eq_inv_mul, Pi.add_apply, tx_zero, neg_add]

lemma «local» (p : V 4) :
    TendsCAt (order Run.r) atTop EField.phys BaseStation.ge p := by
  have h : Tendsto (fun n => (n, 0)) atTop deep := tendsto_deeper_of_fst tendsto_id
  refine ((window p).reindex h).congr ?_ (.refl ..)
  filter_upwards [tendsto_fst.eventually ITracks.drift] with ⟨n, q⟩ hn
  simp [Coord.window, IField.unit, stamp, hn.1]

end ETracks
end Merger

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
