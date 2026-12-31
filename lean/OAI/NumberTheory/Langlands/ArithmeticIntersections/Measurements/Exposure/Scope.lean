module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.State

/-!
# Aperture at a letter through arbitrary surroundings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open scoped ENNReal

/-- One background against which a passive effect is tested. -/
structure Socket (D : ProbeData) (X : Type) where
  L : Type
  [finite : Finite L]
  key : L → X
  load : Probe D L

attribute [instance] Socket.finite

variable {D : ProbeData} {X Y : Type}

/-- Family of sockets for letter type X. -/
def Scope (D : ProbeData) (X : Type) := Set (Socket D X)

instance : SetLike (Scope D X) (Socket D X) := ⟨id,fun _ _ => id⟩

instance : PartialOrder (Scope D X) := .ofSetLike (Scope D X) _

namespace Scope

variable (A : Scope D X)

/-- Change letters. -/
def focus (f : X → Y) : Scope D Y :=
  (fun s : Socket D X => Socket.mk s.L (f ∘ s.key) s.load) '' A

variable [Finite X] [Finite Y]

/-- Backgrounds tolerate insertion of x at cost r. -/
def Budget (x : Probe D X) (r : ℝ) : Prop :=
  ∀ s ∈ A, s.load * x.pull s.key ≤ s.load.shift r


def Fits (x : Probe D X) : Prop :=
  (∀ i, x.point i ≤ 0) ∧ A.Budget x 0

lemma fits_one : A.Fits 1 :=
  ⟨by simp, by intro s _; simp⟩

lemma fits_mul {x y : Probe D X} (hx : A.Fits x) (hy : A.Fits y) :
    A.Fits (x * y) := by
  refine ⟨fun i => ?_, fun s hs => ?_⟩
  · rw [Probe.point_mul]
    simpa using add_le_add (hx.1 i) (hy.1 i)
  · have h := hx.2 s hs
    simp only [EReal.coe_zero,Probe.shift_zero] at h
    rw [Probe.pull_mul, ← mul_assoc]
    exact (mul_le_mul_left h _).trans (hy.2 s hs)

def core := ⨆ x, ⨆ (_ : A.Fits x), x

lemma fits_core : A.Fits A.core := by
  refine ⟨fun i => ?_, fun s hs => ?_⟩
  · simp_rw [core, Probe.point_iSup]
    exact iSup₂_le fun _ h => h.1 i
  · simp_rw [core, Probe.pull_iSup, Probe.mul_iSup]
    exact iSup₂_le fun _ h => h.2 s hs

lemma le_core {x} (h : A.Fits x) : x ≤ A.core :=
  le_iSup₂_of_le x h le_rfl

/-- Largest state free against these backgrounds. -/
def state : State D X :=
  .mk' A.core (A.le_core A.fits_one)
    (A.le_core (A.fits_mul A.fits_core A.fits_core))
    (fun i => ((A.fits_core.1 i).trans_lt (by simp)).ne)


theorem free : A.Budget A.state.val 0 := A.fits_core.2

theorem state_budget {z : State D X} {r : ℝ} (hr : 0 ≤ r) :
    A.Budget z.val r ↔ A.state.gap z ≤ ENNReal.ofReal r := by
  rw [State.gap, Probe.gap_le_ofReal_iff hr]
  refine ⟨fun h => ?_, fun h s hs => ?_⟩
  · rw [← neg_neg r, EReal.coe_neg, ← Probe.shift_le_iff]
    refine A.le_core ⟨?_, fun s hs => ?_⟩
    · simpa using (fun _ : X => hr)
    · rw [Probe.pull_shift, Probe.mul_shift, Probe.shift_le_iff]
      simpa using h s hs
  · have g := A.free s hs
    refine (mul_le_mul_right (Probe.pull_mono s.key h) _).trans ?_
    rw [Probe.pull_shift, Probe.mul_shift]
    exact Probe.shift_mono (by simpa using g) le_rfl

theorem gap (z : State D X) :
    A.state.gap z = ⨆ s ∈ A, s.load.gap (s.load * z.val.pull s.key) := by
  refine eq_of_forall_ge_iff fun b => ?_
  obtain rfl | hb := eq_or_ne b ⊤
  · simp
  rw [← ENNReal.ofReal_toReal hb, ← A.state_budget ENNReal.toReal_nonneg]
  simp only [iSup_le_iff, Probe.gap_le_ofReal_iff ENNReal.toReal_nonneg]
  exact Iff.rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem gap_focus (f : X → Y) (z : State D Y) :
    (A.focus f).state.gap z = A.state.gap (z.pull f) := by
  simp_rw [gap]
  let F (s : Socket D X) := Socket.mk s.L (f ∘ s.key) s.load
  change (⨆ s ∈ F '' A, _) = _
  rw [iSup_image]
  simp [F,Probe.pull_comp]
  rfl


variable {A}

/-- More permissive scopes yield higher effective states. -/
lemma state_le {B : Scope D X}
    (h : ∀ z, A.Budget z 0 → B.Budget z 0) : A.state ≤ B.state :=
  B.le_core ⟨by simp, h _ A.free⟩

end Scope

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
