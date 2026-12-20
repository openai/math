module

public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import Mathlib.Analysis.Quaternion

/-!
# Waves exposed as signals

In query semantics the individual's wave may depend on both limiting
indices. This is needed when comparing pressure for different translations
and wave window choices. The mixed quaternion always refers to the wave
**from** the individual **to** an anchor. We spread the latter; the
mixed quaternion in a signal is the **unexpanded** one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter
open scoped Quaternion Topology Classical

/-- Lexicographic limiting indices: spread size then wave. -/
abbrev NW := ℕ × ℕ

namespace NW

/-- Spread size. -/
def n (x : NW) : ℕ := x.1 + 1

/-- Wave window width. -/
def w (x : NW) : ℝ := x.2 + 2

lemma n_pos (x : NW) : 0 < n x := Nat.succ_pos _

lemma one_lt_w (x : NW) : 1 < w x := by
  unfold w
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_add_of_nonneg_left (Nat.cast_nonneg _))

def f : Ultrafilter ℕ := Ultrafilter.of atTop

lemma f_le : (f : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

instance : FreeUl f := FreeUl.of_nat f_le

def ul : Ultrafilter NW := fubiniUl f (fun _ => f)

instance : FreeUl ul := by unfold ul; infer_instance

end NW

/-- A query pulse. Window left endpoint `NW.w + offset` if active. -/
@[ext] structure Pulse where
  q : ℍ
  offset : ℝ
  zero_offset : q = 0 → offset = 0

namespace Pulse

instance : Zero Pulse := ⟨⟨0, 0, fun _ => rfl⟩⟩

@[simp] lemma q_zero : q 0 = 0 := rfl
@[simp] lemma offset_zero : offset 0 = 0 := rfl

lemma q_eq_zero {p : Pulse} : p.q = 0 ↔ p = 0 :=
  ⟨fun h => Pulse.ext h (p.zero_offset h), fun h => h ▸ rfl⟩

def make (q : ℍ) (offset : ℝ) : Pulse :=
  ⟨q, if q = 0 then 0 else offset, fun h => ite_eq_left h⟩

@[simp] lemma q_make (q : ℍ) (s : ℝ) : (make q s).q = q := rfl
lemma offset_make {q : ℍ} (h : q ≠ 0) (s : ℝ) : (make q s).offset = s := ite_eq_right h
@[simp] lemma make_zero (s : ℝ) : make 0 s = 0 := q_eq_zero.mp rfl

end Pulse

/-- Bounded query signal; allows windows moving farther right. -/
@[ext] structure Signal where
  val : NW → Pulse
  norm_bdd : ∃ C : ℝ, ∀ x, ‖(val x).q‖ ≤ C
  offset_bdd : ∃ C : ℝ, ∀ x, C ≤ (val x).offset

namespace Signal

def const (p : Pulse) : Signal := ⟨fun _ => p, ⟨_, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩⟩

instance : Zero Signal := ⟨const 0⟩

@[simp] lemma val_zero (x) : val 0 x = 0 := rfl
@[simp] lemma val_const (p : Pulse) (x) : (const p).val x = p := rfl
@[simp] lemma const_zero : const 0 = 0 := rfl

def std (q : ℍ) : Signal := const ⟨q, 0, fun _ => rfl⟩
@[simp] lemma std_zero : std 0 = 0 := rfl

/-- Limiting mixed quaternion. -/
def q (s : Signal) : ℍ := limUnder NW.ul fun x => (s.val x).q

lemma tendsto_q (s : Signal) : Tendsto (fun x => (s.val x).q) NW.ul (𝓝 s.q) := by
  obtain ⟨C, hC⟩ := s.norm_bdd
  let g := fun x => (s.val x).q
  have mem : Metric.closedBall (0 : ℍ) C ∈ (NW.ul.map g) := by
    change g ⁻¹' _ ∈ (NW.ul : Filter _)
    apply Filter.mem_of_superset Filter.univ_mem
    intro x _
    change g x ∈ Metric.closedBall 0 C
    exact Metric.mem_closedBall.mpr (by simpa [g] using hC x)
  obtain ⟨r, -, hr⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds (NW.ul.map g) (le_principal_iff.mpr mem)
  have h : Tendsto g NW.ul (𝓝 r) := by
    rw [Tendsto, ← Ultrafilter.coe_map]
    exact hr
  have hq : s.q = r := h.limUnder_eq
  rw [hq]
  exact h

@[simp] lemma q_const (p : Pulse) : (const p).q = p.q :=
  tendsto_nhds_unique (tendsto_q (const p)) tendsto_const_nhds

@[simp] lemma q_zero : q 0 = 0 := q_const _
@[simp] lemma q_std (u : ℍ) : (std u).q = u := q_const _

end Signal

end OAI.NumberTheory.BSD.RADCOM.C10
