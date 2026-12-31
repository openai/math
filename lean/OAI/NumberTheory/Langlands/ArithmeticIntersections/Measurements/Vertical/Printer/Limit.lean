module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ExactAddAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Absorb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Uniform convergence of trial probes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N M L : Type} [Finite L]

variable [Finite M] [Nontrivial N]
variable [RawLaw] [Assembly.Theorem]
variable {a : Apt N} {P : UpgradeProgram p M}

namespace Printer

variable (A : Printer P a)

/-- Candidate limit probe. -/
def limit (c : LocalScene p N) (r : P.R → QpBar p) (b : ℝ) :=
  Probe.netLimit fun m => A.trial c m r b

variable [Process] [Helpers]

lemma record_le_limit (c : LocalScene p N) (r : P.R → QpBar p) (b : ℝ) :
    (c.D.record (0,0) id).val ≤ A.limit c r b :=
  Probe.le_netLimit 0 (fun _ _ => A.record_le_trial ..)

lemma one_le_limit (c : LocalScene p N) (r : P.R → QpBar p) (b : ℝ) :
    1 ≤ A.limit c r b := (c.D.record (0,0) id).one_le.trans (A.record_le_limit ..)

variable [ExactAddAPI]

lemma uniform_absorb (d b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ k, ∀ m ≥ k, ∀ m' ≥ k, ∀ c r, (∀ j, Grade (r j) d) →
      A.trial c m r b * A.trial c m' r b ≤ (A.trial c m r b).shift ε := by
  by_contra! h
  choose m hm m' hm' c r hr ha using h
  let D : Stage p N (.fixed M) := ⟨.of atTop,id,tendsto_id.mono_left (Ultrafilter.of_le _),c,1⟩
  obtain ⟨i,hi⟩ := (A.absorb (D := D) ((tendsto_atTop_mono hm tendsto_id).mono_left D.thick)
    ((tendsto_atTop_mono hm' tendsto_id).mono_left D.thick) rfl hr b ε he).exists
  exact ha i hi

lemma uniform (d b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ c r, (∀ j, Grade (r j) d) →
      A.trial c m r b ≤ (A.limit c r b).shift ε ∧
      A.limit c r b ≤ (A.trial c m r b).shift ε := by
  obtain ⟨k,h⟩ := A.uniform_absorb d b he
  filter_upwards [eventually_ge_atTop k] with m hm c r hr
  have cmp (i) (hi : k ≤ i) (j) (hj : k ≤ j) :
      A.trial c i r b ≤ (A.trial c j r b).shift ε :=
    ((one_mul _).symm.le.trans (mul_le_mul_left (A.one_le_trial ..) _)).trans
      (h j hj i hi c r hr)
  refine ⟨?_,Probe.netLimit_le k (fun i hi => cmp i hi m hm)⟩
  have hc : (A.trial c m r b).shift (-ε : ℝ) ≤ A.limit c r b :=
    Probe.le_netLimit k (fun i hi => (Probe.shift_le_iff _).mpr (by simpa using cmp m hm i hi))
  simpa using (Probe.shift_le_iff _).mp hc

variable (r : P.R → QpBar p)

omit [Finite M] [Process] [Helpers] [RawLaw] [Assembly.Theorem] [ExactAddAPI] in
private lemma bounded : ∃ d, ∀ j, Grade (r j) d := by
  choose d hd using fun j => exists_grade (r j)
  obtain ⟨y,hy⟩ := (Set.finite_range d).bddBelow
  exact ⟨y,fun j => (hd j).mono (hy (Set.mem_range_self j))⟩


lemma uniform_fixed (b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ c, A.trial c m r b ≤ (A.limit c r b).shift ε ∧
      A.limit c r b ≤ (A.trial c m r b).shift ε := by
  obtain ⟨d,hd⟩ := bounded r
  exact (A.uniform d b he).mono fun _ h c => h c r hd

lemma approx_limit (b) {Ω : Type} {F : Filter Ω} {rank : Ω → ℕ}
    (hF : Tendsto rank F atTop) (c : Ω → LocalScene p N) :
    Probe.Approx F (fun n => A.trial (c n) (rank n) r b) (fun n => A.limit (c n) r b) :=
  ⟨fun _ he => (hF.eventually (A.uniform_fixed r b he)).mono fun n h => (h (c n)).1,
   fun _ he => (hF.eventually (A.uniform_fixed r b he)).mono fun n h => (h (c n)).2⟩

variable (c : LocalScene p N)

lemma limit_sq_le (b) : A.limit c r b * A.limit c r b ≤ A.limit c r b := by
  obtain ⟨d,hd⟩ := bounded r
  have h : Probe.WeakLE atTop (fun n => A.trial c n r b * A.trial c n r b)
      (fun n => A.trial c n r b) := by
    intro ε he
    obtain ⟨k,hk⟩ := A.uniform_absorb d b he
    exact (eventually_ge_atTop k).mono fun n hn => hk n hn n hn c r hd
  have ha := A.approx_limit r b tendsto_id (fun _ => c)
  exact (Probe.weakLE_const ..).mp ((ha.ge.mul ha.ge).trans (h.trans ha.le))

lemma blend_limit {ι : Type} [Finite ι] (w : Weight ι) (b : ι → ℝ) :
    c.D.Blend w (A.limit c r (w.bary b)) (fun i => A.limit c r (b i)) := by
  refine Scene.Blend.of_shift (fun ε he => ?_)
  obtain ⟨m,hm,h⟩ := ((A.uniform_fixed r (w.bary b) (half_pos he)).and
    (eventually_all.mpr fun i => A.uniform_fixed r (b i) (half_pos he))).exists
  refine (((A.ticket c m r).blend w b).shift (w.bary_const (-(ε/2))).symm).mono ?_ (fun i => ?_)
  · rw [Probe.shift_le_iff,Probe.shift_shift, ← EReal.coe_neg, ← EReal.coe_add,
      show -(ε/2) + - -ε = ε/2 by ring]
    exact (hm c).2
  · rw [Probe.shift_le_iff, ← EReal.coe_neg,neg_neg]
    exact (h i c).1

end Printer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
