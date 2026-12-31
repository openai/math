module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap
public import Mathlib.Order.Hom.Order

/-!
# Detector splitting

Given a shift-invariant gap, split it into the part surviving arbitrarily
many applications of a positive shift, and a residual part. The residual
is only intended where the gap is finite; at an infinite gap we set it
to infinity too to keep gap additivity. Thus each shift-test yields two
invariant gaps summing to the original.

This elementary Fitting decomposition is used in the construction of
phase-local jet gaps.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section
open scoped ENNReal

variable {D F : Type} [AddCommMonoid D] [Lattice F]

/-- Commuting shifts. -/
structure Motion (D F : Type) [AddCommMonoid D] [Lattice F] where
  cut : D → F ≃o F
  cut_zero (x) : cut 0 x = x
  cut_add (d e x) : cut (d+e) x = cut d (cut e x)

attribute [simp] Motion.cut_zero

lemma Motion.cut_comm (A : Motion D F) (d e x) : A.cut d (A.cut e x) = A.cut e (A.cut d x) := by
  rw [← A.cut_add, add_comm, A.cut_add]

variable {A : Motion D F}

/-- Shift-invariant gap. -/
@[ext] structure Sensor (A : Motion D F) where
  gap : Gap F
  cut (d : D) (x y) : gap (A.cut d x) (A.cut d y) = gap x y

/-- Input of a detector test. -/
abbrev Test (A : Motion D F) := { d // ∀ x, A.cut d x ≤ x }

namespace Sensor

variable (g : Sensor A) (q : Test A)

private theorem le_step (n : ℕ) (x : F) : A.cut (n • q.val) x ≤ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul', A.cut_add]
    exact (q.prop _).trans ih

/-- Surviving branch. -/
def live : Sensor A where
  gap := {
    run := fun x y => ⨅ n : ℕ, g.gap (A.cut (n • q.val) x) y
    zero := by
      intro x y h
      exact le_zero_iff.mp (iInf_le_of_le 0 (by simp [g.gap.zero h]))
    add := by
      intro x y z h k
      apply le_antisymm
      · refine le_iInf fun n => ?_
        rw [g.gap.split _ k]
        refine add_le_add (iInf_le _ n) (iInf_le_of_le n (g.gap.mono_left ?_))
        exact le_inf ((A.cut _).monotone h) (le_step ..)
      · rw [ENNReal.iInf_add]
        refine le_iInf fun n => ?_
        rw [ENNReal.add_iInf]
        refine le_iInf fun m => iInf_le_of_le (m+n) ?_
        rw [add_nsmul, A.cut_add]
        exact (g.gap.triangle _ (A.cut (m • q.val) y) _).trans_eq
          (by rw [g.cut])
    sup := by
      intro x y
      exact iInf_congr fun n => by rw [OrderIso.map_sup, g.gap.trim_sup _ (le_step ..)]
    inf := by
      intro x y
      exact iInf_congr fun n => by rw [inf_comm, g.gap.trim_inf (le_step ..)]
  }
  cut d x y := iInf_congr fun n => by rw [A.cut_comm _ d, g.cut]

theorem live_gap (x y) :
    (g.live q).gap x y = ⨅ n : ℕ, g.gap (A.cut (n • q.val) x) y := by rfl

theorem live_le (x y) : (g.live q).gap x y ≤ g.gap x y := by
  rw [live_gap]
  exact iInf_le_of_le 0 (by simp)

/-- Residual length. -/
def rem (a x : ℝ≥0∞) : ℝ≥0∞ := if a = ⊤ then ⊤ else a - x

theorem add_rem {a x} (h : x ≤ a) : x + rem a x = a := by
  rw [rem]
  split
  · subst a; simp
  · exact add_tsub_cancel_of_le h

private theorem rem_add_rem {a x b y} (h : x ≤ a) (k : y ≤ b) :
    rem a x + rem b y = rem (a+b) (x+y) := by
  by_cases ha : a = ⊤
  · simp [ha, rem]
  by_cases hb : b = ⊤
  · simp [hb, rem]
  have hxy := add_le_add h k
  have htop : x+y ≠ ⊤ := (hxy.trans_lt (ENNReal.add_lt_top.mpr
    ⟨lt_top_iff_ne_top.mpr ha, lt_top_iff_ne_top.mpr hb⟩)).ne
  apply (ENNReal.add_right_inj htop).mp
  rw [add_rem hxy, add_add_add_comm, add_rem h, add_rem k]

/-- Residual branch. -/
def dead : Sensor A where
  gap := {
    run := fun x y => rem (g.gap x y) ((g.live q).gap x y)
    zero := by intro x y h; simp [g.gap.zero h, rem]
    add := by
      intro x y z h k
      rw [rem_add_rem (g.live_le ..) (g.live_le ..), g.gap.add h k, (g.live q).gap.add h k]
    sup := by simp
    inf := by simp
  }
  cut d x y := congrArg₂ rem (g.cut ..) ((g.live q).cut ..)

theorem dead_gap (x y) :
    (g.dead q).gap x y = rem (g.gap x y) ((g.live q).gap x y) := by rfl

theorem live_add_dead (x y) :
    (g.live q).gap x y + (g.dead q).gap x y = g.gap x y :=
  add_rem (g.live_le ..)

theorem dead_le (x y) : (g.dead q).gap x y ≤ g.gap x y := by
  rw [← g.live_add_dead q]; exact le_add_self

/-- If shift eventually kills, the residual branch keeps everything. -/
theorem dead_eq {n : ℕ} {x y} (h : A.cut (n • q.val) x ≤ y) :
    (g.dead q).gap x y = g.gap x y := by
  have hl : (g.live q).gap x y = 0 := by
    rw [live_gap]
    exact le_zero_iff.mp (iInf_le_of_le n (g.gap.zero h).le)
  simpa only [hl, zero_add] using g.live_add_dead q x y

/-- If the image covers, the surviving branch keeps everything. -/
theorem live_eq {x y} (h : ∀ n : ℕ, g.gap x (A.cut (n • q.val) x ⊔ y) = 0) :
    (g.live q).gap x y = g.gap x y := by
  refine le_antisymm (g.live_le ..) ?_
  rw [live_gap]
  exact le_iInf fun n => (g.gap.mono_left_zero (h n)).trans_eq (g.gap.sup _ _)

section Compatibility

variable {D' F' : Type} [AddCommMonoid D'] [Lattice F'] {A' : Motion D' F'} {g} {g' : Sensor A'}

/-- Same reading along a map. -/
@[expose] def Along (f : F → F') (g : Sensor A) (g' : Sensor A') : Prop :=
  ∀ x y, g'.gap (f x) (f y) = g.gap x y

variable {q} {q' : Test A'} {f : F → F'}

theorem Along.live (h : Along f g g')
    (hf : ∀ (n : ℕ) x,
      A'.cut (n • q'.val) (f x) = f (A.cut (n • q.val) x)) :
    Along f (g.live q) (g'.live q') := by
  intro x y
  rw [live_gap, live_gap]
  exact iInf_congr fun n => by rw [hf, h]

theorem Along.dead (h : Along f g g')
    (hf : ∀ (n : ℕ) x,
      A'.cut (n • q'.val) (f x) = f (A.cut (n • q.val) x)) :
    Along f (g.dead q) (g'.dead q') := by
  intro x y
  rw [dead_gap, dead_gap, h, h.live hf]

end Compatibility

lemma live_off (x) : (g.live q).gap x (A.cut q.val x) = 0 := by
  rw [live_gap]
  exact le_zero_iff.mp (iInf_le_of_le 1 (by simp))

instance : LE (Sensor A) where le g h := ∀ x y, g.gap x y ≤ h.gap x y

instance : PartialOrder (Sensor A) where
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k x y := (h x y).trans (k x y)
  le_antisymm _ _ h k := Sensor.ext (Gap.ext fun x y => le_antisymm (h x y) (k x y))

/-- A symmetry to be preserved. -/
structure Sym (g : Sensor A) (f : F → F) : Prop where
  comm (d x) : A.cut d (f x) = f (A.cut d x)
  inv : Along f g g

variable {g} {f : F → F}

lemma Sym.live (h : g.Sym f) : (g.live q).Sym f :=
  ⟨h.comm,h.inv.live (fun _ => h.comm _)⟩

lemma Sym.dead (h : g.Sym f) : (g.dead q).Sym f :=
  ⟨h.comm,h.inv.dead (fun _ => h.comm _)⟩

end Sensor

end OAI.NumberTheory.Langlands.BlochKato.Transverse
