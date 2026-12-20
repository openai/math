module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Rounding real widths and thicknesses to rational. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Filter
open scoped Topology Quaternion
open Module

-- Like the span argument in C02.Tape.Radix, here fixing 1 exactly.
structure Round where
  scalar : ℕ → ℝ →ₗ[ℚ] ℝ
  tends (x : ℝ) : Tendsto (fun i ↦ scalar i x) atTop (𝓝 x)
  rat (i x) : RatReal (scalar i x)
  one (i) : scalar i 1 = 1

namespace Round



theorem exists_round : Nonempty Round := by
  have e (x : ℝ) : ∃ f : ℕ → ℚ, Tendsto (fun i ↦ (f i : ℝ)) atTop (𝓝 x) ∧
      (x = 1 → ∀ i, f i = 1) := by
    by_cases h : x = 1
    · subst x; exact ⟨fun _ ↦ 1, by simp, by simp⟩
    obtain ⟨f,_,hf⟩ := Real.exists_seq_rat_strictMono_tendsto x
    exact ⟨f,hf.2,fun hx ↦ (h hx).elim⟩
  choose f hf one using e
  have li : LinearIndepOn ℚ id {(1:ℝ)} := (linearIndepOn_singleton_iff _).mpr one_ne_zero
  let b := Basis.extend li
  let g (i : ℕ) := b.constr ℚ fun j ↦ f (b j) i
  let l i := (Algebra.linearMap ℚ ℝ).comp (g i)
  have ev i j : l i (b j) = (f (b j) i : ℝ) := by simp [l,g]
  refine ⟨l, ?_, fun i x ↦ ⟨g i x, by simp [l]⟩, ?_⟩
  · intro x
    have hx : x ∈ Submodule.span ℚ (Set.range b) := by simp
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨j,rfl⟩ := h; simp only [ev]; exact hf _
    | zero => simp
    | add x y _ _ u v => simp only [map_add]; exact u.add v
    | smul a x _ h => simp only [map_smul]; exact h.const_smul a
  · intro i
    have h := ev i ⟨1,Basis.subset_extend li rfl⟩
    simpa [b, one _ rfl] using h



variable (r : Round) (i : ℕ) {A : HMat ℕ} {k : Kinds} {s : Finset ℕ}

theorem fixed {x} (h : RatReal x) : r.scalar i x = x := by
  obtain ⟨q,rfl⟩ := h
  simpa [Rat.smul_def, r.one] using (r.scalar i).map_smul q 1

def mat (A : HMat ℕ) : HMat ℕ :=
  ⟨A.mat.map (fun x ↦ (r.scalar i x.re : ℍ)) (by simp), by
    apply QMat.ext
    intro j l
    change star (r.scalar i (A l j).re : ℍ) = _
    rw [← A.star_apply j l]; simp⟩

theorem apply (A j l) :
    r.mat i A j l = (r.scalar i (A j l).re : ℍ) := rfl

theorem add (A B) : r.mat i (A+B) = r.mat i A + r.mat i B := by
  apply HMat.ext_apply; intros; simp [apply]

theorem zero : r.mat i 0 = 0 := by
  apply HMat.ext_apply; intros; simp [apply]

theorem mat_rat (h : A.EntriesIn qRat) : r.mat i A = A := by
  refine HMat.ext_apply fun j l ↦ ?_
  obtain ⟨q,hq⟩ := mem_qRat.mp (h j l)
  rw [apply, ← hq, ← qcoe_ratCast, Quaternion.re_coe, r.fixed i (RatReal.cast q)]


theorem valid (h : k.Valid s true A) : k.Valid s false (r.mat i A) := by
  have nz {j l} (e : r.mat i A j l ≠ 0) : A j l ≠ 0 :=
    fun he ↦ e (by simp [apply, he])
  refine ⟨⟨fun _ _ e ↦ h.on.rows (nz e), fun _ _ e ↦ h.on.cols (nz e)⟩,
    fun _ _ e ↦ h.width.color (nz e), fun j l ↦ mem_qRat.mpr ?_⟩
  obtain ⟨q,hq⟩ := r.rat i (A j l).re
  exact ⟨q, by rw [← qcoe_ratCast, hq]; rfl⟩

theorem tendsto (h : A.EntriesIn qReal) (s : Finset ℕ) :
    Tendsto (fun n ↦ (r.mat n A).restr s) atTop (𝓝 (A.restr s)) := by
  refine HMat.tendsto_iff_apply.mpr fun j l ↦ ?_
  simp only [HMat.restr_apply, apply]
  obtain ⟨x,hx⟩ := mem_qReal.mp (h j l)
  rw [← hx, Quaternion.re_coe]
  exact (Quaternion.continuous_coe.tendsto _).comp (r.tends _)

theorem smul (h : A.EntriesIn qRat) (x : ℝ) :
    r.mat i (x • A) = r.scalar i x • A := by
  refine HMat.ext_apply fun j l ↦ ?_
  obtain ⟨q,hq⟩ := mem_qRat.mp (h j l)
  rw [apply]
  change (r.scalar i (x • A j l).re : ℍ) = r.scalar i x • A j l
  rw [← hq, ← qcoe_ratCast]
  have mul : r.scalar i (x * q) = r.scalar i x * q := by
    rw [mul_comm, ← Rat.smul_def, map_smul, Rat.smul_def, mul_comm]
  simp [mul]; rw [Algebra.smul_def]; rfl


variable {p : Wall ℤ}

def step (p : Wall ℤ) := p.setT (r.scalar i p.t)

theorem step_wt (h : (k.dom s true).Step p) :
    r.mat i p.wt = (r.step i p).wt :=
  r.smul i (Kinds.RayOn.sq h.ray).entries _

theorem step_rat (h : (WallDom.rat s).Step p) : r.step i p = p := by
  rw [step, r.fixed i h.scalar, Wall.setT_self]

theorem step_add (p q) : r.step i (p+q) = r.step i p + r.step i q := by
  ext <;> simp [step]

theorem step_zero (z : p.t = 0) : (r.step i p).t = 0 := by simp [step,z]

theorem eventually_step (h : (k.dom s true).Step p) :
    ∀ᶠ n in atTop, (k.dom s false).Step (r.step n p) := by
  have : ∀ᶠ n in atTop, 0 ≤ r.scalar n p.t := by
    rcases h.nonneg.eq_or_lt with e|e
    · simp [← e]
    exact (r.tends _).eventually (le_mem_nhds e)
  exact this.mono fun n hn ↦ ⟨h.ray, r.rat n p.t, hn⟩

end Round
end OAI.NumberTheory.BSD.RADCOM.C05
