module

public import OAI.Analysis.AsymptoticField.Hyperfinite.ScheduleSignatures
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Recipe


open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Hyper Action

namespace ShortSample

variable [Scale] {j : Hyper ℕ} {x y : Excursion.Schedule ℕ}

theorem nil : Excursion.ShortSample j Hyper.nil := ⟨ScheduleFits.nil, by simp [positive_iff], by simp⟩

theorem append (hx : Excursion.ShortSample j x)
    (hy : Excursion.ShortSample j y) : Excursion.ShortSample j (x ++ y) := by
  refine ⟨ScheduleFits.append hx.fits hy.fits, positive_iff.mpr (fun e he => ?_), fun e he => ?_⟩
  · exact (Hyper.mem_append.mp he).elim (positive_iff.mp hx.pos e) (positive_iff.mp hy.pos e)
  · exact (Hyper.mem_append.mp he).elim (hx.inv ·) (hy.inv ·)

end ShortSample

namespace Peel

namespace Ore

/-!
## Fraction recipe

`extra d x y` after x, or similarly after y with roles swapped,
gives the same action (for an unlimited d): the common right multiple.

To update the fraction, write it as A B⁻¹, and the next event as
P Q⁻¹ by splitting on sign. With B U ∼ P V from the two extras,
the product has fraction with numerator A U and denominator Q V.
-/

namespace Raw

def p (e : Excursion.Evt ℕ) : Excursion.Word ℕ := if 0 < e.dur then [e] else []
def q (e : Excursion.Evt ℕ) : Excursion.Word ℕ := if 0 < e.dur then [] else [e.flip]

def extra : ℕ → Excursion.Word ℕ → Excursion.Word ℕ → Excursion.Word ℕ
  | 0, _, _ => []
  | n + 1, x, y => extra n x y ++ (y ++ extra n y x)

def fraction (d : ℕ) (w : Excursion.Word ℕ) : ℕ → Excursion.Word ℕ × Excursion.Word ℕ
  | 0 => ([], [])
  | n + 1 =>
    let f := fraction d w n
    let e := w.getD n default
    (f.1 ++ extra d f.2 (p e), q e ++ extra d (p e) f.2)

end Raw

def p (e : Excursion.Event ℕ) : Excursion.Schedule ℕ := ⌜Raw.p ↧e⌝
def q (e : Excursion.Event ℕ) : Excursion.Schedule ℕ := ⌜Raw.q ↧e⌝

def extra (d : Hyper ℕ) (x y : Excursion.Schedule ℕ) : Excursion.Schedule ℕ :=
  ⌜Raw.extra ↧d ↧x ↧y⌝

def num (d : Hyper ℕ) (w : Excursion.Schedule ℕ) (n : Hyper ℕ) : Excursion.Schedule ℕ :=
  ⌜(Raw.fraction ↧d ↧w ↧n).1⌝

def den (d : Hyper ℕ) (w : Excursion.Schedule ℕ) (n : Hyper ℕ) : Excursion.Schedule ℕ :=
  ⌜(Raw.fraction ↧d ↧w ↧n).2⌝

theorem split (e : Excursion.Event ℕ) : e.pureList = p e ++ (q e).back := by
  transfer i
  unfold Raw.p Raw.q
  split <;> simp [Excursion.Word.back]

theorem extra_zero (x y) : extra 0 x y = Hyper.nil := by transfer i; rfl

theorem extra_step (n x y) : extra (n + 1) x y = extra n x y ++ (y ++ extra n y x) := by
  transfer i; rfl

theorem num_zero (d w) : num d w 0 = Hyper.nil := by transfer i; rfl
theorem den_zero (d w) : den d w 0 = Hyper.nil := by transfer i; rfl

theorem num_step (d w n) :
    num d w (n + 1) = num d w n ++ extra d (den d w n) (p (w.get n)) := by
  transfer i; rfl

theorem den_step (d w n) :
    den d w (n + 1) = q (w.get n) ++ extra d (p (w.get n)) (den d w n) := by
  transfer i; rfl

/-! ## Budget -/

variable [Scale]
variable {x y w : Excursion.Schedule ℕ} {j d : Hyper ℕ}

theorem short (h : Sound (ShortRange j) x) (pos : x.Positive) : Excursion.ShortSample j x :=
  ⟨h.fits, pos, fun _ he => (h.member he).1.inv⟩

theorem split_short {e : Excursion.Event ℕ} (h : Tight e.dur ∧ ShortRange j e.atom) :
    Excursion.ShortSample j (p e) ∧ Excursion.ShortSample j (q e) := by
  rcases lt_or_gt_of_ne (Ne.symm h.1.ne) with hp | hn
  · rw [show p e = e.pureList by transfer i [hp]; exact ite_eq_left hp,
        show q e = Hyper.nil by transfer i [hp]; exact ite_eq_left hp]
    exact ⟨short (.pureList h) (by simpa [positive_iff]), ShortSample.nil⟩
  · rw [show p e = Hyper.nil by transfer i [hn]; exact ite_eq_right hn.not_gt,
        show q e = e.pureList.back by transfer i [hn]; exact ite_eq_right hn.not_gt]
    exact ⟨ShortSample.nil, short (Sound.pureList h).back
      (by transfer i [hn]; simpa [Excursion.Word.back, Excursion.Word.Positive])⟩

theorem extra_short (hd : d.FiniteN) :
    ∀ x y, Excursion.ShortSample j x → Excursion.ShortSample j y →
      Excursion.ShortSample j (extra d x y) := by
  refine hd.induction ?_ fun i _ ih x y hx hy => ?_
  · intro x y _ _
    rw [extra_zero]; exact ShortSample.nil
  rw [extra_step]
  exact ShortSample.append (ih x y hx hy) (ShortSample.append hy (ih y x hy hx))

def Cost (j d : Hyper ℕ) (w : Excursion.Schedule ℕ) : Prop :=
  ∀ n ≤ w.length, Excursion.ShortSample j (num d w n) ∧ Excursion.ShortSample j (den d w n)

theorem budget (hd : d.FiniteN) (hw : Sound (ShortRange j) w) : Cost j d w := by
  intro n hn
  refine (hw.len.mono hn).induction ?_ fun k hk ih => ?_
  · rw [num_zero, den_zero]; exact ⟨ShortSample.nil, ShortSample.nil⟩
  obtain ⟨a, b⟩ := split_short (hw.member (Hyper.get_mem (hk.trans_le hn)))
  rw [num_step, den_step]
  exact ⟨ShortSample.append ih.1 (extra_short hd _ _ ih.2 a),
         ShortSample.append b (extra_short hd _ _ a ih.2)⟩

/-! ## Equivalence -/

variable {S I : Type} {a : Excursion.Action ℕ S I}
variable (l : a.Laws)
include l

theorem meet (n : ℕ) (hd : Hyper.std n ≤ d)
    (hx : a.Fits (x ++ extra d x y)) (hy : a.Fits (y ++ extra d y x)) :
    (Laws.full l).Cut n (x ++ extra d x y) (y ++ extra d y x) := by
  induction n generalizing d with
  | zero => exact (Laws.pair l hx hy).cut_one.mono (by omega)
  | succ n ih =>
    obtain ⟨k, rfl, le⟩ : ∃ k, d = k + 1 ∧ Hyper.std n ≤ k :=
      ⟨d - 1, (Hyper.hsucc_hpred ((Hyper.hsucc_pos (Hyper.std n)).trans_le hd)).symm,
        le_tsub_of_add_le_right hd⟩
    rw [extra_step, ← Hyper.append_assoc] at hx
    rw [extra_step, ← Hyper.append_assoc, extra_step (x := y), ← Hyper.append_assoc y]
    exact (ih le (ScheduleFits.left hx) (ScheduleFits.right hx)).swap

theorem cancel (hx : a.Fits x) (n) : (Laws.full l).Cut n (x ++ x.back) Hyper.nil :=
  ⟨(Laws.full l).one (ScheduleFits.append hx (ScheduleFits.back hx)),
    fun t _ _ => t.diff_same (Laws.same_cancel l hx) _⟩

theorem solve {u v n} (c : (Laws.full l).Cut n (x ++ u) (y ++ v)) :
    (Laws.full l).Cut n (x.back ++ y) (u ++ v.back) := by
  -- Multiply on left by x⁻¹, cancel.
  have hx := ScheduleFits.left c.left
  have hv := ScheduleFits.right c.right
  have e := (cancel l (ScheduleFits.back hx) n).append (Laws.refl l (ScheduleFits.right c.left) n)
  rw [back_back, Hyper.append_assoc, Hyper.nil_append] at e
  have f := ((Laws.refl l (ScheduleFits.back hx) n).append c.symm).trans e
  rw [← Hyper.append_assoc] at f
  -- Multiply on right by v⁻¹, cancel.
  have g := (Laws.refl l (ScheduleFits.left f.left) n).append (cancel l hv n)
  rw [Hyper.append_nil, ← Hyper.append_assoc] at g
  exact g.symm.trans (f.append (Laws.refl l (ScheduleFits.back hv) n))

theorem step (r : ℕ) (hd : Hyper.std r ≤ d) {n}
    (he : a.Fits (w.get n).pureList) (hx : a.Fits (den d w n))
    (hu : a.Fits (num d w (n + 1))) (hv : a.Fits (den d w (n + 1))) :
    (Laws.full l).Cut r (num d w n ++ (den d w n).back ++ (w.get n).pureList)
      (num d w (n + 1) ++ (den d w (n + 1)).back) := by
  rw [split] at he
  rw [num_step] at hu
  rw [den_step] at hv
  have s := solve l (meet l r hd (ScheduleFits.append hx (ScheduleFits.right hu))
    (ScheduleFits.append (ScheduleFits.left he) (ScheduleFits.right hv)))
  have t := ((Laws.refl l (ScheduleFits.left hu) r).append s).append
    (Laws.refl l (ScheduleFits.right he) r)
  rw [split, num_step, den_step, back_append]
  simpa only [Hyper.append_assoc] using t

/-- Factorization: telescope as each new event is folded into the fraction. -/
theorem fraction (hd : d.Big) (hw : a.Fits w)
    (fit : ∀ n ≤ w.length, a.Fits (num d w n) ∧ a.Fits (den d w n)) :
    a.Same w (num d w w.length ++ (den d w w.length).back) := by
  let f n := num d w n ++ (den d w n).back ++ w.drop n
  suffices a.Same (f 0) (f w.length) by simpa [f, num_zero, den_zero]
  refine Laws.same_chain l hw.length.poly (by unfold f; ni_hyper) ?_ ?_
  · exact fun n hn => ScheduleFits.append
      (ScheduleFits.append (fit n hn).1 (ScheduleFits.back (fit n hn).2)) (ScheduleFits.drop hw _)
  intro n hn
  have D := ScheduleFits.drop hw n
  rw [Hyper.drop_eq hn] at D
  unfold f
  rw [Hyper.drop_eq hn, ← Hyper.append_assoc]
  obtain ⟨hu, hv⟩ := fit _ (Hyper.hsucc_le hn)
  exact Laws.same l fun r => (step l r (hd r) (ScheduleFits.left D)
    (fit n hn.le).2 hu hv).append (Laws.refl l (ScheduleFits.right D) r)

end Ore

/-! ## Assembly -/

variable [Scale]

mk_iff_of_inductive_prop OAI.Analysis.AsymptoticField.Hyperfinite.Excursion.ShortSample
  OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.shortSample_iff

def Costs (j : Hyper ℕ) (z : Frame) : Prop :=
  Within z j ∧ Ore.Cost j z.d (z.ledger j z.d)

theorem closed (j) : Hyper.Closed (fun z => Costs j (unpack z)) := by
  refine closed_within.and ?_
  simp only [Ore.Cost, shortSample_iff, fits_iff]
  hyper_closed

variable {j N : Hyper ℕ} {z : Frame}

theorem finite (hj : j.Big) (f : FiniteFrame z) : Costs j z :=
  ⟨f.within hj, Ore.budget f.d (f.sound hj z.d le_rfl).2⟩

theorem peels (b : Budget j N z) (c : Costs j z)
    (le : j ≤ N) (big : z.d.Big) : ∃ h k, Excursion.Peels j N z.s h k := by
  let w := z.ledger j z.d
  let k := Ore.num z.d w w.length
  let h := Ore.den z.d w w.length
  refine ⟨h, k, ?_⟩
  obtain ⟨sk, sh⟩ : Excursion.ShortSample j k ∧ Excursion.ShortSample j h := c.2 _ le_rfl
  refine ⟨sh, sk, ?_⟩
  intro S I a pl bad law allowed patch rates
  let L : Lens a := ⟨law, pl, bad, patch⟩
  have s : Setup j N z L := ⟨b, c.1, big, le, allowed, rates⟩
  have fw : a.Fits w := s.short_fit (c.1.ledger _ le_rfl)
  have frac : a.Same w (k ++ h.back) :=
    Ore.fraction law big fw (fun n hn =>
      ⟨s.short_fit (c.2 n hn).1.fits, s.short_fit (c.2 n hn).2.fits⟩)
  have fit := ScheduleFits.append (s.short_fit sk.fits) (ScheduleFits.back (s.short_fit sh.fits))
  have cut (n) : L.Cut n (N.unit ++ k ++ h.back) Hyper.nil := by
    rw [Hyper.append_assoc]
    exact (s.peeled n).same_left (ScheduleFits.append s.start_fit fit)
      (Laws.same_append law s.start_fit fit s.start_fit fw (Action.same_refl a _) (Same.symm frac))
  refine ⟨Lens.good cut, Lens.good (L := L) (fun n => ?_)⟩
  simpa only [back_append (N.unit ++ k), back_back] using (cut n).back0

end Peel

public theorem Peeling.works [Scale] {negative positive}
    (hr : Excursion.SeparatedRoots negative positive) {j N : Hyper ℕ}
    (hj : j.Big) (h : j ≤ N) (hN : N.Small) :
    ∃ s h k, s.Valid j negative positive ∧ Excursion.Peels j N s h k := by
  obtain ⟨z, b, v, c⟩ := Peel.frame hr hj hN (Peel.closed _) (fun _ => Peel.finite hj)
  obtain ⟨_, _, p⟩ := Peel.peels b c h v.large
  exact ⟨z.s, _, _, v, p⟩

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
