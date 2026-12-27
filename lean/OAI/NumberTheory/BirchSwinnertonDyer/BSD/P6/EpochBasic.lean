module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Dilation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Dock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open P3.Stars P4

structure Epoch extends Context where
  S : Finset Nat.Primes
  hs : Guarded S
  M : Entries S

namespace Epoch

abbrev V (e : Epoch) : Primary := e.M.obj

lemma entry (e : Epoch) : Entry e.S e.V := e.M.property

def horizon : ℝ := 1 / 2

lemma horizon_pos : 0 < horizon := by unfold horizon; norm_num

lemma horizon_lt_one : horizon < 1 := by unfold horizon; norm_num

def space (s : Finset ℝ) : Base ℝ Unit :=
  ⟨s, Palette.mono _⟩

/-- Fixed horizon. -/
abbrev short (s : Finset ℝ) := (space s).Short horizon

abbrev Short (s : Finset ℝ) := Subtype (short s)

variable {s t : Finset ℝ}

lemma short_mono (h : s ⊆ t) : short s ≤ short t :=
  fun _ a => ⟨⟨fun _ hi => h (a.1.1 hi), a.1.2⟩, a.2⟩

end Epoch

open Motion (Dock)

/-- Placement of all axes. We only look inside a zone.
`none` is a definitional identity. -/
abbrev Docking := Option (ℝ → Dock)

namespace Docking

abbrev dock (k : Docking) : ℝ → Dock := k.getD (fun _ => Dock.full)


abbrev plate (p : Motion.Place) : Docking := some p.dock

@[simp] lemma dock_none : dock none = fun _ => Dock.full := rfl
@[simp] lemma dock_some (m) : dock (some m) = m := rfl

variable (k : Docking)

def logLen (i : ℝ) : ℝ := (k.dock i).logLen

/-- Log cutoff shift. -/
@[instance_reducible] def cut (i : ℝ) (q : ℝ) : ℝ :=
  k.elim q fun m => q + (m i).logLen

lemma cut_eq (i q : ℝ) : k.cut i q = q + k.logLen i := by cases k; simp [cut,logLen]; rfl

@[simp] lemma exp_cut (i q : ℝ) :
    Real.exp (k.cut i q) = Real.exp q * (k.dock i).len := by
  rw [cut_eq, Real.exp_add]; rfl

/-- The physical star. -/
@[instance_reducible] def physical (A : Aster ℝ Unit) : Aster ℝ Unit :=
  { A with wind := k.elim A.wind fun _ => (A.scale k.logLen).wind }

@[simp] lemma physical_root (A) : (k.physical A).root = A.root := rfl
@[simp] lemma physical_face (A) : (k.physical A).face = A.face := rfl
@[simp] lemma physical_leaf (A i) : (k.physical A).Leaf i ↔ A.Leaf i := Iff.rfl

lemma physical_eq (A) : k.physical A = A.scale k.logLen := by
  cases k; exact (A.scale_zero).symm; rfl

lemma physical_wind (A i t) :
    (k.physical A).wind i () t =
      (k.dock i).len * A.wind i () (t + (k.logLen i - k.logLen A.root)) := by
  rw [physical_eq]; rfl


@[simp] lemma physical_none (A) : physical none A = A := rfl

@[simp] lemma physical_le (A B) :
    k.physical A ≤ k.physical B ↔ A ≤ B := by simp [physical_eq]

@[simp] lemma physical_mask_empty (A) :
    (k.physical A).mask = ∅ ↔ A.mask = ∅ := by
  rw [physical_eq]; exact A.scale_mask_empty_iff _

lemma physical_short {s : Finset ℝ} {A} (hA : Epoch.short s A) :
    Epoch.short s (k.physical A) := by rw [physical_eq]; exact hA.scale _

lemma physical_switch {A B : Aster ℝ Unit} {q r}
    (h : A.CanSwitch B q r) :
    (k.physical A).CanSwitch (k.physical B) (k.cut A.root q) (k.cut B.root r) := by
  rw [cut_eq,cut_eq]
  constructor
  · intro h'
    change A.root = B.root at h'
    rw [h']
    gcongr; exact h.same h'
  · rintro n ⟨⟩ t ht
    rw [physical_wind] at ht ⊢
    change _ * ((k.dock A.root).len * _) ≤ _ ∧ _
    let l := t + (k.logLen A.root - k.logLen B.root)
    obtain ⟨h₁,h₂⟩ := h.move n () l
      (pos_of_mul_pos_right ht (k.dock _).len_pos.le)
    constructor
    · rw [Real.exp_add, ← mul_assoc]
      have ht : Real.exp t * (k.dock A.root).len =
          Real.exp l * Real.exp (k.logLen B.root) := by
        change _ * Real.exp (k.logLen A.root) = _
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [l]; ring
      rw [ht, mul_right_comm]
      exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    · dsimp [l] at h₂; linarith


/-- Root scale for the nominal Wide. -/
@[instance_reducible] def dil (i : ℝ) : Wide.Dilation :=
  k.elim 1 fun m => Wide.Dilation.ofPos (m i).len_pos

abbrev scale (i : ℝ) : ℝ := (k.dil i).s

lemma scale_pos (i : ℝ) : 0 < k.scale i := (k.dil i).pos

lemma scale_eq (i : ℝ) : k.scale i = (k.dock i).len := by
  cases k <;> [exact Dock.full_len.symm; rfl]

lemma exp_logLen (i : ℝ) : Real.exp (k.logLen i) = k.scale i := (k.scale_eq i).symm

@[simp] lemma dil_none (i : ℝ) : dil none i = 1 := rfl

@[simp] lemma scale_none (i : ℝ) : scale none i = 1 := rfl



@[simp] lemma scale_plate (p : Motion.Place) (i) : (plate p).scale i = p.len := rfl

@[simp] lemma logLen_plate (p : Motion.Place) (i) :
    (plate p).logLen i = p.logLen := rfl

@[simp] lemma wind_plate (p : Motion.Place) (A i t) :
    ((plate p).physical A).wind i () t = p.len * A.wind i () t := by
  simp [physical_wind]

variable (R : P2.Realization)

/-- Actual bases; full off the zone. -/
@[instance_reducible] def pole (s : Finset ℝ) : ℝ → P2.Pole :=
  k.elim (fun _ => R.ref) fun _ i =>
    if i ∈ s then (k.dock i).pole R else R.ref

@[simp] lemma pole_none (s) : pole none R s = fun _ => R.ref := rfl


variable {s : Finset ℝ} {i : ℝ}

lemma pole_in (hi : i ∈ s) : k.pole R s i = (k.dock i).pole R := by
  cases k <;> simp [pole,hi]

lemma pole_out (hi : i ∉ s) : k.pole R s i = R.ref := by
  cases k <;> simp [pole,hi]

lemma width (hi : i ∈ s) : (k.pole R s i).width = k.scale i * R.b := by
  rw [k.pole_in R hi, scale_eq]
  simp [Dock.pole, Dock.offset, Dock.F, P2.Realization.ref]

lemma width_pos : 0 < (k.pole R s i).width := by
  by_cases hi : i ∈ s
  · rw [k.width R hi]
    exact mul_pos (k.scale_pos i) R.b_pos
  rw [k.pole_out R hi]
  simpa [P2.Realization.ref] using R.b_pos

end Docking

namespace Epoch

variable (e : Epoch)

/-- Ribbon geometry used for all stellar operations.
All arguments nominal (log cutoff).
In the trivial docking case this literally matches nominal Ribbon prim.
-/
@[instance_reducible]
def ribbon (s : Finset ℝ) (k : Docking) (q : ℝ) (A : Aster ℝ Unit) : Ribbon where
  star := (k.physical A).uniform
  base := k.pole e.R s
  coeff := .ins (.plus e.V) () (k.cut A.root q)
  scale := k.scale A.root

section

variable (s : Finset ℝ) (k : Docking) (q : ℝ) (A : Aster ℝ Unit)

@[simp] lemma star_ribbon : (e.ribbon s k q A).star = (k.physical A).uniform := rfl

@[simp] lemma base_ribbon : (e.ribbon s k q A).base = k.pole e.R s := rfl


@[simp] lemma coeff_ribbon :
    (e.ribbon s k q A).coeff = .ins (.plus e.V) () (k.cut A.root q) := rfl

@[simp] lemma scale_ribbon : (e.ribbon s k q A).scale = k.scale A.root := rfl

@[simp] lemma leaves_ribbon : (e.ribbon s k q A).leaves = A.face.erase A.root := rfl

lemma width_ribbon {i} (hi : i ∈ s) :
    (e.ribbon s k q A).width i = k.scale i * e.R.b := k.width e.R hi

lemma width_ribbon_pos (i) : 0 < (e.ribbon s k q A).width i := k.width_pos e.R

lemma ribbon_passive : (e.ribbon s k q A).Passive :=
  fun i _ => (e.width_ribbon_pos s k q A i).le

end

variable {s : Finset ℝ} {A : Aster ℝ Unit}

lemma axes_ribbon (h : A.face ⊆ s) (k : Docking) (q : ℝ) :
    (e.ribbon s k q A).axes e.toContext ⊆ (s : Set ℝ) := by
  rintro i (hi|hi)
  · exact h hi
  · exact of_not_not fun hs => hi (k.pole_out e.R hs)

lemma ribbon_valid_of (hs : e.Zone s) (h : A.face ⊆ s) (k : Docking) (q : ℝ) :
    (e.ribbon s k q A).Valid e.toContext :=
  ⟨s.finite_toSet.subset (e.axes_ribbon h k q),
   (e.axes_ribbon h k q).trans hs.subset,
   (k.physical A).arithmetic_uniform,
   fun i _ => (e.width_ribbon_pos s k q A i).le,
   k.scale_pos _⟩


lemma ribbon_valid (hs : e.Zone s) (k : Docking) (q : ℝ) (A : Short s) :
    (e.ribbon s k q A).Valid e.toContext :=
  e.ribbon_valid_of hs (fun _ hi => A.property.1.1 hi) k q

end Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
