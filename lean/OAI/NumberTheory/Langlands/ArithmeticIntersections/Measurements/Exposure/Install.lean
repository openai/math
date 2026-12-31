module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Lens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Abode

/-!
# Implementations of resident states
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator Filter

variable {p : ℕ} [Fact p.Prime] {N X : Type} [Finite X]
variable (w : Window p N)

/-- Context *after* installation, allowing arbitrary passive background
and legally querying oscillator variables with stamps. -/
def Installed (c : LocalScene p N) (K : Kit c.s p N X) (s : Socket c.D.data X) : Prop :=
  ∃ e : Equiv.Perm Var, ∃ H T, ∃ P : Probe c.D.data s.L, H.Good ∧ ((K.rename e).pull s.key).Sub H ∧
    T.Legal H.osc ∧ s.load = P * total c 1 H T

structure Sale where
  K (n : ℕ) : Kit (w.c n).s p N X
  t : ℕ → ℝ

variable {w} (m : Sale (X:=X) w)

def Sale.ask (m : Sale (X:=X) w) (n) := output (w.c n) (m.K n) (m.t n)

/-- Sale represents z, at infinitesimal robust distance (passive).
Furthermore through all apertures it costs nothing if z is free
there, and gives any observation condition equivalent to z. -/
structure Implements (z : w.State X) : Prop where
  good n : (m.K n).Good
  printed n : Printed (w.c n) (m.K n)
  lower n : (z n).val ≤ m.ask n
  upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in w.U, m.ask n ≤ (z n).val.shift ε
  free (v : Lens w X) (hz : w.Free v.state z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in w.U, (v n).Budget (m.ask n) ε
  gives (v : Lens w X)
      (past : ∀ᶠ n in w.U, ∀ s ∈ v n, Installed (w.c n) (m.K n) s) :
    w.Free v.state z

variable [Process] [Literal.Helpers]

lemma absorbs {c : LocalScene p N} {K : Kit c.s p N X} {s : Socket c.D.data X}
    (i : Installed c K s) {x : State c.D.data X} {d t} (a : Abode c x d K t) :
    s.load * x.val.pull s.key ≤ s.load.shift d := by
  obtain ⟨e,H,T,P,h,hk,l,eq⟩ := i
  have g := (a.through.rename e) s.key h hk l
  rw [Probe.pull_one] at g
  rw [eq, mul_assoc, ← Probe.mul_shift]
  exact mul_le_mul_right g _

lemma implements {z : w.State X} {K : (n : ℕ) → Kit (w.c n).s p N X}
    {d t : ℕ → ℝ} (e : Tendsto d atTop (nhds 0))
    (a : ∀ n, Abode (w.c n) (z n) (d n) (K n) (t n)) :
    Implements ⟨K,fun n => t n + d n⟩ z := by
  have ev (r : ℝ) (hr : 0 < r) : ∀ᶠ n in w.U, d n ≤ r :=
    (e.mono_left w.hU).eventually (ge_mem_nhds hr)
  let b : Sale w := ⟨K,t⟩
  let m : Sale w := ⟨K,fun n => t n + d n⟩
  have eq (n) : m.ask n = (b.ask n).shift (d n) := by
    simp [m,b,Sale.ask,output,Probe.shift_shift]

  have up (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in w.U, m.ask n ≤ (z n).val.shift ε := by
    filter_upwards [ev _ (half_pos he)] with n hn
    rw [eq]
    refine (Probe.shift_mono (a n).upper le_rfl).trans ?_
    rw [Probe.shift_shift,← EReal.coe_add]
    exact Probe.shift_mono le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))
  show Implements m z
  refine ⟨fun n => (a n).good,fun n => (a n).printed,fun n => ?_,up,?_,?_⟩
  · rw [eq]
    exact (a n).lower
  · intro v hz ε he
    filter_upwards [up _ (half_pos he), (v.free_iff z).mp hz _ (half_pos he)] with n hu hz
    intro s hs
    refine (mul_le_mul_right (Probe.pull_mono _ hu) _).trans ?_
    rw [Probe.pull_shift,Probe.mul_shift]
    refine (Probe.shift_mono (hz s hs) le_rfl).trans ?_
    rw [Probe.shift_shift, ← EReal.coe_add,add_halves]
  · intro v past
    rw [Lens.free_iff]
    intro ε he
    filter_upwards [past,ev _ he] with n hp hd
    intro s hs
    exact (absorbs (hp s hs) (a n)).trans (Probe.shift_mono le_rfl (by exact_mod_cast hd))

theorem implementation {z : w.State X} (h : ∀ n, Resident (w.c n) (z n)) :
    ∃ m : Sale w, Implements m z := by
  obtain ⟨d,-,hd,e⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose K t a using fun n => h n _ (hd n)
  exact ⟨_,implements e a⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
