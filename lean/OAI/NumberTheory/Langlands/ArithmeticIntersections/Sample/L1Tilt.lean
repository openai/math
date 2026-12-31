module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.L1Tilt.L1Layer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Report

import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArgStability
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Optimizers with general scored-flag tilts

P1 `transfer:optimization`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.L1Tilt

open Filter Topology TimeGroup

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
variable {s : Sample P G} {A : R.Bundle} {a b : A.Cut}

/-- Translated objective, given a bonus in translated coordinates. -/
def objective (f : TimeGroup G → A.Cut → ℝ)
    (z : TimeGroup G) (x : A.Cut) : EReal :=
  (↑((scale z)⁻¹) : EReal) * A.d x + ↑(f z x)

def bonus (v : ℝ) (J : CutTilt A.Cut) (F : List (Flag s a b))
    (z : TimeGroup G) (x : A.Cut) : ℝ :=
  v * rk x - (J.refMap (s.act A z)).charge x + (F.map (·.pair z x)).sum

def Conclusion (s : Sample P G) (a b : A.Cut) (f : TimeGroup G → A.Cut → ℝ) : Prop :=
  ∃ base best least greatest, s.Core A least ∧ s.Core A greatest ∧ ∀ z,
    s.Core A (s.act A z least) ∧ s.Core A (s.act A z greatest) ∧
    Maxima A (objective f z) (s.act A z a) (s.act A z b)
      base best (s.act A z least) (s.act A z greatest)

variable [Arith.Ambient R]
variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {k : KernelSource R G} {m : ℝ}

open ArgStability

structure Setup (k : KernelSource R G) (s : Sample P G) (m : ℝ) (a b : A.Cut)
    (f : TimeGroup G → A.Cut → ℝ) : Prop where
  results : k.Results s m
  lo : s.Code A a
  hi : s.Core A b
  le : a ≤ b
  approx : Approx s a b f

namespace Setup

variable {f : TimeGroup G → A.Cut → ℝ} (h : Setup k s m a b f)

include h

private lemma cov {x} (hx : s.Core A x) (xm : x ∈ Set.Icc a b) (z : TimeGroup G) :
    objective f z (s.act A z x) = objective f 1 x := by
  rw [objective, objective, h.results.sections.d_act hx,
    h.approx.covariant h.results.action h.lo.core h.hi hx xm z,
    ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ (scale_pos z).ne', scale_one, inv_one]

private lemma base_ne_bot : objective f 1 a ≠ ⊥ := by
  rw [objective, scale_one, inv_one, EReal.coe_one, one_mul]
  exact EReal.add_ne_bot_iff.mpr ⟨Arith.Bundle.d_ne_bot.mpr h.lo.rational,
    EReal.coe_ne_bot _⟩

private lemma regular (z : TimeGroup G) : Regular (objective f z) (s.act A z a) (s.act A z b) := by
  have fin : objective f z (s.act A z a) ≠ ⊥ := by
    rw [h.cov h.lo.core ⟨le_rfl, h.le⟩ z]; exact h.base_ne_bot
  let c : NNReal := ⟨_, inv_nonneg.mpr (scale_pos z).le⟩
  let D := c • A.degree
  have e : objective f z = fun x => D x + ↑(f z x) := by
    funext x; rw [objective, Degree.smul_apply, Arith.Bundle.degree_apply]; rfl
  rw [e] at fin ⊢
  refine ⟨?_, fun x => EReal.add_ne_top (D.ne_top x) (EReal.coe_ne_top _),
    ⟨_, ⟨le_rfl, (h.results.action.act_le_act h.lo.core h.hi z).mpr h.le⟩, fin⟩, ?_⟩
  · exact (D.upperSemicontinuous.upperSemicontinuousOn _).add'
      (continuous_coe_real_ereal.comp_continuousOn (h.approx.continuousOn z)).upperSemicontinuousOn
      (fun _ _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
  · intro x hx y hy
    rw [add_add_add_comm, add_add_add_comm (D (x ⊔ y)), ← EReal.coe_add, ← EReal.coe_add]
    exact add_le_add (D.supermod x y) (EReal.coe_le_coe_iff.mpr (h.approx.supermod z hx hy))

private lemma near (t : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ x, s.Core A x ∧ ∀ z,
      Near (objective f z) (s.act A z a) (s.act A z b) t e (s.act A z x) := by
  obtain ⟨g, ⟨v, c, J, hJ, hg⟩, bd⟩ := h.approx _ (half_pos he)
  obtain ⟨_, best, _, x, H⟩ := h.results.optimization h.lo h.hi h.le hJ [] (v + t)
  refine ⟨x, (H 1).2.2.2.1, fun z => ?_⟩
  have M := (H z).2.2.2.2
  let X := s.act A z x
  have hx : X ∈ dom s a b z := M.isGreatest.1.1
  refine ⟨hx, fun y hy => ?_⟩
  change _ ≤ objective f z X + ↑(t * (rk X - rk y) + e)
  let d (w) := f z w - g z w + c - t * rk w
  have eq (w) : objective f z w = s.objective A (v + t) J [] z w + ↑(d w) := by
    rw [objective, Sample.objective, add_assoc, ← EReal.coe_add]
    congr 2
    rw [List.map_nil, List.sum_nil]
    unfold d
    rw [hg]; ring
  have xb : _ = (best : EReal) := M.isGreatest.1.2
  rw [eq y, eq X, add_assoc, ← EReal.coe_add]
  refine add_le_add ((M.upper y hy).trans_eq xb.symm) (EReal.coe_le_coe_iff.mpr ?_)
  unfold d
  linarith [abs_le.mp (bd z X hx), abs_le.mp (bd z y hy)]

/-- Transport a limit-of-near choice. Used for both extremal optimizers. -/
private lemma transport (t : ℕ → ℝ) (q : TimeGroup G → A.Cut → Prop)
    (hq : ∀ z (xs : ℕ → A.Cut), (∀ n, Near (objective f z) (s.act A z a) (s.act A z b)
      (t n) (δ n^2) (xs n)) → ∃ x, q z x ∧ Tendsto xs atTop (𝓝 x)) :
    ∃ x, s.Core A x ∧ ∀ z, q z (s.act A z x) := by
  choose xs core hn using fun n => h.near (t n) (pow_pos (δ_pos n) 2)
  obtain ⟨x, _, ht⟩ := hq 1 _ (fun n => hn n 1)
  simp only [(core _).act_one] at ht
  have hx : s.Core A x :=
    (h.results.action.closed A).mem_of_tendsto ht (.of_forall core)
  refine ⟨x, hx, fun z => ?_⟩
  obtain ⟨y, hy, ht'⟩ := hq z _ (fun n => hn n z)
  have hu : Tendsto (fun n => s.act A z (xs n)) atTop (𝓝 (s.act A z x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [h.results.action.dist_act (core _) hx z]
    exact tendsto_iff_dist_tendsto_zero.mp ht
  rwa [tendsto_nhds_unique hu ht']

private lemma finish : Conclusion s a b f := by
  let S z := Opt (objective f z) (s.act A z a) (s.act A z b)
  obtain ⟨x, hx, hx'⟩ := h.transport δ (fun z => IsGreatest (S z))
    (fun z _ => (h.regular z).greatest)
  obtain ⟨y, hy, hy'⟩ := h.transport (-δ) (fun z => IsLeast (S z))
    (fun z _ => (h.regular z).least)
  let best := (objective f 1 x).toReal
  refine ⟨(objective f 1 a).toReal, best, y, x, hy, hx, fun z =>
    ⟨hy.act_core z, hx.act_core z, ?_⟩⟩
  have hu : x ∈ Opt (objective f 1) a b := by
    obtain h1 := (hx' 1).1
    unfold S at h1
    rwa [h.lo.core.act_one, h.hi.act_one, hx.act_one] at h1
  have xb : objective f z (s.act A z x) = best := by
    rw [h.cov hx hu.1 z]
    exact (EReal.coe_toReal ((h.regular 1).ne_top _)
      (ne_bot_of_le_ne_bot h.base_ne_bot (hu.2 a ⟨le_rfl, h.le⟩))).symm
  have hu' (u) (hm : u ∈ dom s a b z) : objective f z u ≤ best :=
    ((hx' z).1.2 u hm).trans_eq xb
  have e : {u ∈ Set.Icc (s.act A z a) (s.act A z b) | objective f z u = best} = S z := by
    ext u
    exact ⟨fun hu => ⟨hu.1, fun w hw => (hu' w hw).trans_eq hu.2.symm⟩,
      fun hu => ⟨hu.1, (hu' u hu.1).antisymm (xb.symm.trans_le (hu.2 _ (hx' z).1.1))⟩⟩
  refine ⟨?_, hu', by rw [e]; exact hy' z, by rw [e]; exact hx' z⟩
  rw [h.cov h.lo.core ⟨le_rfl, h.le⟩ z, EReal.coe_toReal ((h.regular 1).ne_top a) h.base_ne_bot]

end Setup

/-- Translation invariance and core extremal optimizers, allowing simultaneous
(relative or absolute) integrable scored-flag tilts. -/
theorem optimization (h : k.Results s m)
    (ha : s.Code A a) (hb : s.Core A b) (hab : a ≤ b)
    (v : ℝ) {J : CutTilt A.Cut} (hJ : J.Uses (s.Core A))
    (F : List (Flag s a b)) :
    Conclusion s a b (bonus v J F) := by
  apply Setup.finish (k := k) (m := m)
  refine ⟨h, ha, hb, hab, Approx.add ?_ ?_⟩
  · exact Bid.approx ⟨v, 0, J, hJ, fun _ _ => (add_zero _).symm⟩
  · induction F with
    | nil => exact Bid.zero.approx
    | cons f F ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (f.approx h.action ha.core hb).add ih

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.L1Tilt
