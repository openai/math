module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerReport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Chamber information (cycle-uniform, launch-asymptotic)

Weaker variant of `Merger.Report`: here we ask for convergence of windows
to the station as the launch index grows (uniformly over the cycle), but
*not* convergence at any fixed launch. In particular different launches
can approach different periodic states.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix

sb_fix_matrix

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter World BaseStation
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

def shallower (ι : Type*) : Filter (ℕ × ι) := comap Prod.fst atTop

abbrev shallow := shallower ℤ

abbrev shallowI := shallower ℕ

section

variable {ι α : Type*} {l : Filter α}

lemma eventually_shallower {p : ℕ × ι → Prop} :
    (∀ᶠ i in shallower ι, p i) ↔ (∀ᶠ n in atTop, ∀ k, p (n, k)) := by
  rw [shallower, eventually_comap]
  refine eventually_congr <| .of_forall fun n => ⟨fun h k => h (n, k) rfl, ?_⟩
  rintro h ⟨_, k⟩ rfl
  exact h k

lemma tendsto_shallower {f : α → ℕ × ι} :
    Tendsto f l (shallower ι) ↔ Tendsto (fun x => (f x).1) l atTop :=
  tendsto_comap_iff

lemma tendsto_shallower_fst : Tendsto Prod.fst (shallower ι) atTop :=
  tendsto_comap

instance [Nonempty ι] : (shallower ι).NeBot :=
  ((tendsto_shallower (f := fun n => (n, Classical.ofNonempty))).mpr tendsto_id).neBot

end

variable [Run] [BaseStation] [IField]

/-- Comparison in chamber I. -/
class IShallow : Prop where
  tends {p : V 4} : -IField.margin < p 0 → rad (sp p) < 0.1302 →
    TendsCAt (order Run.r) shallowI
      (fun nk p => IField.i nk.1 (tx (nk.2 * P) 0 + p))
      BaseStation.i p
  smooth : ∀ᶠ n in atTop, ∀ p : V 4, -IField.margin < p 0 → rad (sp p) < 0.1302 →
    ContDiffAt ℝ ∞ (IField.phys n) p ∧ Sliced (IField.phys n p)
  temporal : ∀ᶠ n in atTop, ∀ p : V 4, 0 ≤ p 0 → radClock (sp p) ∈ Icc 0 1 →
    ∀ v, (Cone.ofSlice (IField.phys n p)).causal v → v ≠ 0 →
      0 < fderiv ℝ (fun q => switch q 0) p v
  tends_c (t : ℝ) :
    TendsCAt (order Run.r) shallow
      (fun nk s => IField.c nk.1 (-(nk.2 * P) + s) - IField.c nk.1 (-(nk.2 * P))) 0 t
  drift : ∀ᶠ n in atTop, IField.c n 0 = 0 ∧ ContDiff ℝ ∞ (IField.c n)

/-- Comparison and matching in chamber E. -/
class EShallow [EField] : Prop where
  tends (p : V 4) :
    TendsCAt (order Run.r) shallow
      (fun nk p => EField.e nk.1 (tx (nk.2 * P) 0 + p))
      BaseStation.e p
  reg : ∀ᶠ n in atTop, ContDiff ℝ (order Run.r) (EField.phys n) ∧
    ∀ p, Sliced (EField.phys n p)
  over : 2 * EField.o < IField.margin
  short : EField.o < P
  matched : ∀ᶠ n in atTop, ∀ p : V 4, p 0 < EField.o →
    radClock (sp p) ∈ Icc (-EField.o) 1 →
    EField.phys n p = Coord.pullback switch (IField.phys n) p

/-- Launch-asymptotic convergence from prior, deep asymptotics. -/
instance (priority := 50) [ITracks] : IShallow where
  tends ht hx := (ITracks.tends ht hx).reindex (tendsto_id.mono_left comap_fst_le_deeper)
  smooth := ITracks.smooth
  temporal := ITracks.temporal
  tends_c t := (ITracks.tends_c t).reindex (tendsto_id.mono_left comap_fst_le_deeper)
  drift := ITracks.drift

instance (priority := 50) [EField] [ETracks] : EShallow where
  tends p := (ETracks.tends p).reindex (tendsto_id.mono_left comap_fst_le_deeper)
  reg := ETracks.reg
  over := ETracks.over
  short := ETracks.short
  matched := ETracks.matched

omit [Run] [BaseStation] [IField] in
private lemma exp_sq_shallow (u : ℝ) : Real.exp u ^ 2 = Real.exp (2 * u) := by
  simpa using (Real.exp_nat_mul u 2).symm

variable [IShallow]
namespace IShallow

lemma increments (t : ℝ) :
    TendsCAt (order Run.r) shallow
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
    TendsCAt (order Run.r) shallowI
      (fun nk s =>
        stamp (IField.c nk.1) (nk.2 * P + s) - stamp (IField.c nk.1) (nk.2 * P))
      (stamp 0) t := by
  have h : Tendsto (fun nk => (nk.1, -(nk.2 : ℤ))) shallowI shallow :=
    tendsto_shallower.mpr tendsto_shallower_fst
  simpa using (increments t).reindex h

lemma unit_ratio (t : ℝ) :
    Tendsto (fun nk => IField.unit nk.1 (nk.2 * P + t) / IField.unit nk.1 (nk.2 * P))
      shallowI (𝓝 (Real.exp (-t))) := by
  simpa only [IField.unit, stamp, Pi.zero_apply, add_zero, Real.exp_sub] using
    ((increments_I t).tendsto_apply tendsto_const_nhds).rexp

lemma window {p : V 4} (ht : -IField.margin < p 0)
    (hx : rad (sp p) < 0.1302) :
    TendsCAt (order Run.r) shallowI
      (fun nk => Coord.window (IField.phys nk.1) (nk.2 * P) (IField.unit nk.1 (nk.2 * P)))
      BaseStation.gi p := by
  have h : ContDiffAt ℝ (order Run.r) (fun q : V 4 => q 0) p := by fun_prop
  have h' := h.tendsCAt.andThen (increments_I (p 0))
  have he := h'.post (g := fun z => Real.exp (2 * z)) (by fun_prop)
  refine (he.smul (tends ht hx)).congr ?_ (.refl ..)
  filter_upwards with ⟨nk, q⟩
  rw [Coord.window, IField.phys, contracting, smul_smul]
  dsimp only [IField.unit]
  rw [mul_sub, Real.exp_sub, exp_sq_shallow]
  rw [div_eq_inv_mul, Pi.add_apply, tx_zero]

lemma «local» {p : V 4} (ht : -IField.margin < p 0)
    (hx : rad (sp p) < 0.1302) :
    TendsCAt (order Run.r) atTop IField.phys BaseStation.gi p := by
  have h : Tendsto (fun n => (n, 0)) atTop shallowI := tendsto_shallower.mpr tendsto_id
  refine ((window ht hx).reindex h).congr ?_ (.refl ..)
  filter_upwards [tendsto_fst.eventually drift] with ⟨n, q⟩ hn
  simp [Coord.window, IField.unit, stamp, hn.1]

end IShallow

variable [EField] [EShallow]
namespace EShallow

lemma window (p : V 4) :
    TendsCAt (order Run.r) shallow
      (fun nk => Coord.window (EField.phys nk.1) (nk.2 * P) (IField.unit nk.1 (-(nk.2 * P))))
      BaseStation.ge p := by
  have h : ContDiffAt ℝ (order Run.r) (fun q : V 4 => -(q 0)) p := by fun_prop
  have h' := h.tendsCAt.andThen (IShallow.increments (-(p 0)))
  have he := h'.post (g := fun z => Real.exp (2 * z)) (by fun_prop)
  refine (he.smul (tends p)).congr ?_ (.refl ..)
  filter_upwards with ⟨nk, q⟩
  rw [Coord.window, EField.phys, expanding, smul_smul]
  dsimp only [IField.unit]
  rw [mul_sub, Real.exp_sub, exp_sq_shallow]
  rw [div_eq_inv_mul, Pi.add_apply, tx_zero, neg_add]

lemma «local» (p : V 4) :
    TendsCAt (order Run.r) atTop EField.phys BaseStation.ge p := by
  have h : Tendsto (fun n => (n, 0)) atTop shallow := tendsto_shallower.mpr tendsto_id
  refine ((window p).reindex h).congr ?_ (.refl ..)
  filter_upwards [tendsto_fst.eventually IShallow.drift] with ⟨n, q⟩ hn
  simp [Coord.window, IField.unit, stamp, hn.1]

end EShallow
end

-- Scoped bridges for final assembly, which uses scoped (not global)
-- instances as its registry.

theorem iShallow [Run] [BaseStation] [IField] [ITracks] : IShallow := inferInstance

theorem eShallow [Run] [BaseStation] [IField] [EField] [ETracks] : EShallow := inferInstance

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.iShallow SmoothBranching.Merger.eShallow

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
