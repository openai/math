module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stone

/-!
# Rubbed clips: availability of all positive digits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Stone Digit Real Filter Measurements
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {U : DShell p D} {B t : ℝ}

structure Stony (U : DShell p D) : Prop where
  shell : IsShell U
  bounded : ∃ B, 0 ≤ B ∧ BetweenOn 0 B U (-logP p) 0

structure Rubbing (rs : ℕ → List (Row p D)) (U : DShell p D) : Prop where
  clear : ∃ B, ∀ n, Clear B (rs n)
  stony : Stony U
  approx : Tendsto (fun n => (physical p D).rank (rows (rs n)) U) atTop (𝓝 0)

variable [Finite D] [PPower p D]

lemma Stone.Clear.stony [Digit.API] {rs : List (Row p D)} (h : Clear B rs) :
    Stony (rows rs) :=
  ⟨h.shell,_,h.nonneg,h.between⟩

lemma Stone.Clear.rubbing [Digit.API] {rs : List (Row p D)} (h : Clear B rs) :
    Rubbing (fun _ => rs) (rows rs) where
  clear := ⟨_, fun _ => h⟩
  stony := h.stony
  approx := by
    simp only [(physical p D).rank_self h.shell]
    exact tendsto_const_nhds

/-- Approximate by a sequence of clear packets in a bounded window. -/
lemma Stony.rubbing [RowAPI] (h : Stony U) : ∃ rs, Rubbing rs U := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  have hd := hb.bDepth le_rfl hB
  rw [zero_mul] at hd
  obtain ⟨q,hq⟩ := exists_rat_gt ((B * exp (- -logP p)) / logP p)
  have hp := logP_pos p
  have hq0 : 0 ≤ q := by
    exact_mod_cast show (0:ℝ) ≤ q from le_trans (by positivity) hq.le
  obtain ⟨k,hk⟩ := PPower.exists_kill (p := p) (D := D)
  obtain ⟨ε,-,he,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hb' := hd.mono le_rfl ((div_lt_iff₀ hp).mp hq).le
  choose rs hr ha using fun n =>
    RowFacts.dense hk hq0 h.shell hb' Set.finite_empty (he n)
  have hc n : Clear (q * logP p) (rs n) :=
    ⟨by positivity,fun r h => .of_profile (hr n r h).2⟩
  refine ⟨rs, ⟨_,hc⟩, h, squeeze_zero (fun n => ?_) (fun n => (ha n).le) ht⟩
  exact (physical p D).rank_nonneg (hc n).shell h.shell

variable {rs : ℕ → List (Row p D)}

omit [Finite D] [PPower p D] in
lemma Rubbing.comp (h : Rubbing rs U) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Rubbing (rs ∘ f) U :=
  ⟨h.clear.imp fun _ hc n => hc (f n), h.stony, h.approx.comp hf⟩

lemma Rubbing.plate [PeriodAPI] (h : Rubbing rs U) (t : ℝ) :
    Plate (fun n => cut t (rs n)) (rescale t U) := by
  obtain ⟨B,hc⟩ := h.clear
  refine ⟨fun n => (hc n).valid t, ?_, ?_⟩
  · obtain ⟨C,_,hC⟩ := h.stony.bounded
    have key {W : DShell p D} (hw : IsShell W) (hb : BetweenOn 0 (max B C) W (-logP p) 0) :
        (physical p D).Window 0 (exp t * max B C) (rescale t W) := by
      have hd := hb.rescale t
      rw [mul_zero] at hd
      exact hd.window (hw.rescale t)
    refine ⟨_, key h.stony.shell (hC.mono le_rfl (le_max_right ..)),fun n => ?_⟩
    rw [Stone.lattice]
    exact key (hc n).shell ((hc n).between.mono le_rfl (le_max_left ..))
  · have ht := h.approx.const_mul (exp t)
    rw [mul_zero] at ht
    refine ht.congr fun n => ?_
    rw [Stone.lattice, Geometry.rank,Geometry.rank, gap_rescale (hc n).shell h.stony.shell,
      gap_rescale h.stony.shell (hc n).shell,mul_add]

private lemma slow {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ s in atTop, P s n) :
    ∃ f, Tendsto f atTop atTop ∧ ∀ᶠ s in atTop, P s (f s) := by
  classical
  refine ⟨fun s => Nat.findGreatest (P s) s, tendsto_atTop.mpr fun n => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop n, h n] with s hs hp
    exact Nat.le_findGreatest hs hp
  · filter_upwards [h 0] with s hs
    exact Nat.findGreatest_spec (Nat.zero_le _) hs


structure RubbedSeq (t : ℝ) (rs : ℕ → List (Row p D)) (U : DShell p D) : Prop
    extends Rubbing rs U where
  brace : ∀ᶠ s in atTop, Braced (cut t (rs s)) (reach s)

def Stony.seq (t : ℝ) (U : DShell p D) : ℕ → List (Row p D) :=
  Classical.epsilon (fun rs => RubbedSeq t rs U)

lemma Stony.seq_rubbed [RowAPI] (h : Stony U) (t : ℝ) :
    RubbedSeq t (Stony.seq t U) U := by
  apply Classical.epsilon_spec (p := fun rs => RubbedSeq t rs U)
  obtain ⟨rs,hr⟩ := h.rubbing
  obtain ⟨_,hc⟩ := hr.clear
  obtain ⟨f,hf,hb⟩ := slow (P := fun s n => Braced (cut t (rs n)) (reach s))
    (fun n => (hc n).eventually_braced t)
  exact ⟨_,hr.comp hf,hb⟩

namespace Epoch

variable {N : Type} [Nontrivial N] [VerticalSystem]
variable (r : Epoch p N)

/-- A rubbed clip reads a stony lattice. -/
structure Rubbed (t : ℝ) (x : r.Clip (fun _ => D)) (U : DShell p D) : Prop where
  cert : ∃ rs, Rubbing rs U ∧ x = r.sketch (fun s => cut t (rs s))
  mosaic : ∀ᶠ s in atTop, Patchwork.Mosaic (r.guard s) (x s)

def rub (t : ℝ) (U : DShell p D) : r.Clip (fun _ => D) :=
  r.sketch fun s => cut t (Stony.seq t U s)


variable {r}

lemma Rubbed.etch [PeriodAPI] {x} (h : r.Rubbed t x U) :
    r.Etch x (rescale t U) := by
  obtain ⟨rs,hr,hx⟩ := h.cert
  exact ⟨⟨_,hr.plate t,hx⟩,h.mosaic⟩

variable [TestAPI] (r)

omit [PPower p D] in
lemma rubbed (h : RubbedSeq t rs U) :
    r.Rubbed t (r.sketch (fun s => cut t (rs s))) U := by
  obtain ⟨_,hc⟩ := h.clear
  exact ⟨⟨_,h.toRubbing,rfl⟩,
    h.brace.mono fun s hs => r.mosaic_sketch s ((hc s).valid t) hs⟩

lemma rub_rubbed [RowAPI] (t : ℝ) (h : Stony U) : r.Rubbed t (r.rub t U) U :=
  r.rubbed (h.seq_rubbed t)

lemma rubbed_const [Digit.API] (t : ℝ) {rs : List (Row p D)} (h : Clear B rs) :
    r.Rubbed t (r.sketch (fun _ => cut t rs)) (rows rs) :=
  r.rubbed ⟨h.rubbing,h.eventually_braced t⟩

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
