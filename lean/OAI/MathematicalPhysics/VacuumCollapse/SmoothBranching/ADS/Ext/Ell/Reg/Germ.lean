module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
import Mathlib.Data.Set.Finite.List

/-!
# Hölder estimates in the ultrapower

For internal functions and possibly external domains.
`HC α k U f C` says f has derivatives through order k dominated
by C (up to standard constants), also in Hölder norm, throughout U.
On an internal domain this amounts to an `HB` bound.
On a halo (infinitesimal neighborhood) it gives such a bound on
a whole standard neighborhood.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg

set_option autoImplicit false

noncomputable section

open Filter Set Ultra
open scoped ContDiff Topology

@[expose] public section

variable {n k : ℕ} {α : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {X : Type*} [PseudoMetricSpace X] {x y z : Hy X}

/-- Points y infinitely close to x. -/
def Halo (x y : Hy X) : Prop := dist y x ≺ 1

theorem halo_iff : Halo x y ↔ ∀ r : ℝ, 0 < r → Ev (y ∈ Metric.ball x r) := by
  refine ⟨fun h r hr => ?_, fun h => little_one_iff.mp (fun r hr => ?_)⟩
  · filter_upwards [StrictBound.lt_mul h hr] with i hi
    simpa only [abs_of_nonneg dist_nonneg, abs_one, mul_one, Metric.mem_ball] using hi
  · filter_upwards [h r hr] with i hi
    simpa only [abs_of_nonneg dist_nonneg, abs_one, mul_one] using (Metric.mem_ball.mp hi).le

theorem Halo.ball (h : Halo x y) {r : ℝ} (hr : 0 < r) : Ev (y ∈ Metric.ball x r) :=
  halo_iff.mp h _ hr

theorem Halo.refl (x : Hy X) : Halo x x :=
  halo_iff.mpr fun _ hr => .of_forall (Metric.mem_ball_self hr)

theorem Halo.symm (h : Halo x y) : Halo y x :=
  halo_iff.mpr fun _ hr => (h.ball hr).mono Metric.mem_ball'.mpr

theorem Halo.trans (h : Halo x y) (h' : Halo y z) : Halo x z :=
  (Bound.of_le (.of_forall dist_nonneg) (.of_forall (dist_triangle z y x))).trans_strict
    (StrictBound.add h' h)

theorem halo_std (a : X) (x : Hy X) : Halo a x ↔ Near (𝓝 a) x :=
  halo_iff.trans Metric.tendsto_nhds.symm

end

structure HC (α : ℝ) (k : ℕ) (U : Hy (V n) → Prop)
    (f : Hy (V n → E)) (C : Hy ℝ) : Prop where
  cd : ∀ x : Hy (V n), U x → Ev (ContDiffAt ℝ k f x)
  bound : ∀ l : List (Fin n), l.length ≤ k →
    ∀ x : Hy (V n), U x → ‖pds l f x‖ ≲ C
  holder : ∀ l : List (Fin n), l.length ≤ k →
    ∀ x : Hy (V n), U x → ∀ y : Hy (V n), U y →
      ‖pds l f x - pds l f y‖ ≲ C * dist x y ^ α

abbrev HAt (α : ℝ) (k : ℕ) (x : Hy (V n)) (f : Hy (V n → E)) : Prop :=
  HC α k (Halo x) f 1

variable {U W : Hy (V n) → Prop} {f g : Hy (V n → E)} {x : Hy (V n)} {C D : Hy ℝ}
  {s : Hy (Set (V n))}

namespace HC
open Extensions

theorem mono (h : HC α k U f C) (hCD : C ≲ D) : HC α k U f D where
  cd := h.cd
  bound l hl x hx := (h.bound l hl x hx).trans hCD
  holder l hl x hx y hy := (h.holder l hl x hx y hy).trans (hCD.mul .rfl)

theorem lower (h : HC α k U f C) {m : ℕ} (hm : m ≤ k) : HC α m U f C where
  cd x hx := (h.cd x hx).mono fun hd => hd.of_le (by exact_mod_cast hm)
  bound l hl := h.bound l (hl.trans hm)
  holder l hl := h.holder l (hl.trans hm)

theorem subset (h : HC α k U f C) (hw : ∀ x : Hy (V n), W x → U x) :
    HC α k W f C where
  cd x hx := h.cd x (hw x hx)
  bound l hl x hx := h.bound l hl x (hw x hx)
  holder l hl x hx y hy := h.holder l hl x (hw x hx) y (hw y hy)

theorem val (h : HC α k U f C) : ∀ x : Hy (V n), U x → ‖f x‖ ≲ C :=
  h.bound [] k.zero_le

theorem diff (h : HC α k U f C) :
    ∀ x : Hy (V n), U x → ∀ y : Hy (V n), U y → ‖f x - f y‖ ≲ C * dist x y ^ α :=
  h.holder [] k.zero_le

protected theorem pds (h : HC α k U f C) {m : ℕ} (l : List (Fin n))
    (hl : m + l.length ≤ k) : HC α m U (pds l f) C where
  cd x hx := (h.cd x hx).mono fun hd => hd.pds l (by exact_mod_cast hl)
  bound o ho := by
    simp_rw [← pds_append]
    exact h.bound _ (by simpa using (Nat.add_le_add_right ho _).trans hl)
  holder o ho := by
    simp_rw [← pds_append]
    exact h.holder _ (by simpa using (Nat.add_le_add_right ho _).trans hl)

protected theorem pd (h : HC α (k+1) U f C) (i : Fin n) :
    HC α k U (pd i f) C := h.pds [i] le_rfl

/-! ## Saturation -/

theorem of_ev (h : Ev (HB α k s f C)) :
    HC α k (fun x => Ev (x ∈ s)) f C where
  cd x hx := by
    filter_upwards [h, hx] with _ h hx using h.cd x hx
  bound l hl x hx := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [h, hx] with _ h hx using h.bound l hl x hx
  holder l hl x hx y hy := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [h, hx, hy] with _ h hx hy using h.holder l hl x hx y hy

private theorem enlarge {a b : Hy ℝ} (h : a ≲ b) (hD : Near atTop D) : Ev (a ≤ D * |b|) := by
  obtain ⟨d, _, h⟩ := h
  filter_upwards [h, near_atTop.mp hD d] with _ h hD
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hD (abs_nonneg _)))

theorem ev (h : HC α k (fun x => Ev (x ∈ s)) f C)
    (hD : Near atTop D) : Ev (HB α k s f (D * |C|)) := by
  have hd : Ev (∀ x ∈ s, ContDiffAt ℝ k f x) :=
    ev_forall.mpr fun x => ev_imp.mpr (h.cd x)
  have hb : Ev (∀ l, List.length l ≤ k → ∀ x ∈ s, ‖pds l f x‖ ≤ D * |C|) :=
    (eventually_all_finite (List.finite_length_le (Fin n) k)).mpr fun l hl =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => enlarge (h.bound l hl x hx) hD
  have he : Ev (∀ l, List.length l ≤ k → ∀ x ∈ s, ∀ y ∈ s,
      ‖pds l f x - pds l f y‖ ≤ D * |C| * dist x y ^ α) := by
    refine (eventually_all_finite (List.finite_length_le (Fin n) k)).mpr fun l hl =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    filter_upwards [enlarge (h.holder l hl x hx y hy) hD] with _ he
    rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg dist_nonneg _), ← mul_assoc] at he
  filter_upwards [hd, hb, he] with _ h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

theorem saturate (h : HC α k U f C) (sets : Hy (ℕ → Set (V n)))
    (hU : ∀ N : Hy ℕ, Near atTop N → ∀ y : Hy (V n), Ev (y ∈ sets N) → U y) :
    ∃ i : ℕ, ∃ d : ℝ, 0 < d ∧ Ev (HB α k (sets i) f (d * |C|)) := by
  by_contra h'
  obtain ⟨N, hN, hbad⟩ :=
    overspill (fun i => ¬ HB α k (sets i) f (((i : ℝ) + 1) * |C|))
      fun i => ev_not.mpr fun hi => h' ⟨i, i + 1, by positivity, hi⟩
  apply ev_not.mp hbad
  apply (h.subset (hU N hN)).ev
  exact hN.map (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

end HC

theorem hc_internal_iff :
    HC α k (fun y => Ev (y ∈ s)) f C ↔ ∃ d : ℝ, 0 < d ∧ Ev (HB α k s f (d * |C|)) := by
  constructor
  · intro h
    obtain ⟨_, hd⟩ := h.saturate (fun _ => s) (fun _ _ _ => id)
    exact hd
  · rintro ⟨d, _, h⟩
    exact (HC.of_ev h).mono (Bound.rfl.abs.const_mul d)

theorem hc_halo_on_iff :
    HC α k (fun y => Halo x y ∧ Ev (y ∈ s)) f C ↔
      ∃ r : ℝ, 0 < r ∧ ∃ d : ℝ, 0 < d ∧ Ev (HB α k (Metric.ball x r ∩ s) f (d * |C|)) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.saturate (fun i => Metric.ball x (1 / (i + 1 : ℝ)) ∩ s) (by
      intro N hN y hy
      refine ⟨halo_iff.mpr fun r hr => ?_, hy.right⟩
      filter_upwards [hy, hN.ev
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hr))]
        with _ hy hle using Metric.ball_subset_ball hle hy.1)
    exact ⟨1 / (i + 1), by positivity, hi⟩
  · rintro ⟨r, hr, h⟩
    exact (hc_internal_iff.mpr h).subset fun _ hy => (hy.1.ball hr).and hy.2

theorem hc_halo_iff :
    HC α k (Halo x) f C ↔
      ∃ r : ℝ, 0 < r ∧ ∃ d : ℝ, 0 < d ∧ Ev (HB α k (Metric.ball x r) f (d * |C|)) := by
  simpa only [mem_univ, ev_const, and_true, inter_univ] using
    (hc_halo_on_iff (α := α) (k := k) (x := x) (f := f) (C := C) (s := univ))

theorem hAt_iff :
    HAt α k x f ↔
      ∃ r : ℝ, 0 < r ∧ ∃ d : ℝ, 0 < d ∧ Ev (HB α k (Metric.ball x r) f d) := by
  simp only [HAt, hc_halo_iff, abs_one, mul_one]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg
