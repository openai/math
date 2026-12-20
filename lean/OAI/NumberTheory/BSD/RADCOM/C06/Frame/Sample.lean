module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Countable

/-!
# Sample space of joint Euler data

Use a countable product indexed by allowed perturbations (those not usable
on the given position universe are set to zero). Continuous readout by a
perturbation not known to be allowed: `Sample.v`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Sheet
open scoped Classical

/-- Space of readouts of frame probes. -/
abbrev Sample := {W : HMat ℕ // W.Allowed} → ℝ

namespace Sample

variable {W : HMat ℕ} {Ω : Set Pos}

/-- Readout at any perturbation (by zero outside allowed). -/
def v (s : Sample) (W : HMat ℕ) : ℝ := if h : W.Allowed then s ⟨W,h⟩ else 0

lemma v_of_allowed (s : Sample) (h : W.Allowed) : s.v W = s ⟨W,h⟩ := dite_eq_left h

@[simp] lemma v_val (s : Sample) (w : {W : HMat ℕ // W.Allowed}) : s.v w = s w :=
  v_of_allowed s w.2

lemma v_of_not_allowed (s : Sample) (h : ¬ W.Allowed) : s.v W = 0 := dite_eq_right h

lemma ext {s t : Sample} (h : ∀ W, s.v W = t.v W) : s = t := by
  funext w
  simpa using h w

@[fun_prop] lemma continuous_v (W) : Continuous (fun s : Sample => s.v W) := by
  by_cases h : W.Allowed
  · simp only [v_of_allowed _ h]
    exact continuous_apply _
  simp only [v_of_not_allowed _ h]
  exact continuous_const

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Sample} :
    Continuous f ↔ ∀ W, Continuous (fun x => (f x).v W) := by
  refine ⟨fun h W => (continuous_v _).comp h, fun h => continuous_pi fun w => ?_⟩
  simpa only [v_val] using h w

@[simp] lemma v_zero (W) : v 0 W = 0 := by simp [v]

@[simp] lemma v_add (s t : Sample) (W) : v (s+t) W = s.v W + t.v W := by
  unfold v; split <;> simp

@[simp] lemma v_smul (s : Sample) (r : ℝ) (W) : v (r • s) W = r * s.v W := by
  unfold v; split <;> simp

/-- Zero at perturbations not available. -/
def Supported (s : Sample) (Ω : Set Pos) : Prop := ∀ ⦃W⦄, ¬ Good Ω W → s.v W = 0

/-- Restricting the position universe. -/
def trim (s : Sample) (Ω : Set Pos) : Sample :=
  fun w => if Good Ω w then s w else 0

lemma v_trim (s : Sample) (Ω : Set Pos) (W) :
    v (s.trim Ω) W = if Good Ω W then s.v W else 0 := by
  unfold v
  split
  · exact rfl
  · simp

@[fun_prop] lemma continuous_trim (Ω) : Continuous (fun s : Sample => s.trim Ω) := by
  refine continuous_iff.mpr fun W => ?_
  by_cases h : Good Ω W
  · simp only [v_trim, ite_eq_left h]
    exact continuous_v W
  simp only [v_trim, ite_eq_right h]
  exact continuous_const

lemma supported_trim (s : Sample) (Ω) : Supported (s.trim Ω) Ω :=
  fun _ h => by rw [v_trim, ite_eq_right h]

lemma Supported.ext {s t : Sample} (hs : Supported s Ω) (ht : Supported t Ω)
    (h : ∀ W, Good Ω W → s.v W = t.v W) : s = t := by
  refine Sample.ext fun W => ?_
  by_cases hW : Good Ω W
  · exact h _ hW
  · rw [hs hW, ht hW]

lemma trim_trim (s : Sample) {Ω' : Set Pos} (h : Ω' ⊆ Ω) :
    trim (s.trim Ω) Ω' = s.trim Ω' :=
  (supported_trim _ _).ext (supported_trim _ _) fun _ hW => by
    simp [v_trim, hW, hW.mono h]

lemma trim_eq_self {s : Sample} : s.trim Ω = s ↔ Supported s Ω := by
  constructor
  · intro h; rw [← h]; exact supported_trim _ _
  · intro h; exact (supported_trim ..).ext h fun _ hW => by rw [v_trim, ite_eq_left hW]

lemma isClosed_supported (Ω : Set Pos) : IsClosed {s : Sample | s.Supported Ω} := by
  simp_rw [← trim_eq_self]
  exact isClosed_eq (continuous_trim Ω) continuous_id

/-- Disjoint probes multiply at this sample. -/
def Multiplicative (s : Sample) (Ω : Set Pos) : Prop :=
  ∀ ⦃p q : Finset Pos⦄, (↑p : Set Pos) ⊆ Ω → (↑q : Set Pos) ⊆ Ω → Disjoint p q →
    ∀ ⦃U V⦄, Ok p U → Ok q V → s.v (U+V) = s.v U * s.v V

lemma isClosed_multiplicative (Ω : Set Pos) :
    IsClosed {s : Sample | s.Multiplicative Ω} := by
  unfold Multiplicative
  simp_rw [Set.ofPred_forall]
  iterate 9 refine isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_v _) ((continuous_v _).mul (continuous_v _))

end Sample

variable {Ω : Set Pos}

lemma Good.allowed {W} (h : Good Ω W) : W.Allowed :=
  let ⟨_,_,h⟩ := h; h.allowed

namespace Frame

variable {T : Tower} {C : Sheet} [C.Length] (F : Frame T C)

/-- Sample data gotten from a frame's ranks. -/
def sample (Ω : Set Pos) : Sample :=
  Sample.trim (fun w => F.r w) Ω

lemma supported_sample (Ω) : Sample.Supported (F.sample Ω) Ω :=
  Sample.supported_trim _ _

lemma v_sample {W} (h : Good Ω W) : (F.sample Ω).v W = F.r W := by
  rw [sample, Sample.v_trim, ite_eq_left h, Sample.v_of_allowed _ h.allowed]

lemma trim_sample {Ω' : Set Pos} (h : Ω' ⊆ Ω) : (F.sample Ω).trim Ω' = F.sample Ω' :=
  Sample.trim_trim _ h

lemma sample_eq {s : Sample} (hs : s.Supported Ω)
    (hr : ∀ W, Good Ω W → F.r W = s.v W) : F.sample Ω = s :=
  (F.supported_sample _).ext hs fun _ h => (F.v_sample h).trans (hr _ h)

/-- A unit-rank ready frame with multiplicative probes. -/
structure Pure [C.Linear KB] (Ω : Set Pos) : Prop extends F.Ready Ω where
  one : F.r 0 = 1
  mult : Sample.Multiplicative (F.sample Ω) Ω

end Frame

/-- Sample realized by a pure frame. -/
def Sample.Realized (s : Sample) (T : Tower) (C : Sheet) [C.Linear KB] [C.Length]
    (Ω : Set Pos) : Prop :=
  ∃ F : Frame T C, F.Pure Ω ∧ F.sample Ω = s

end OAI.NumberTheory.BSD.RADCOM.SF
