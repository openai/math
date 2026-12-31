module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sweep
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# Bundled common-profile tests with full baseline,
and a criterion comparing them via horizontal implications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements

structure Battery (p : ℕ) [Fact p.Prime] (X : Type) [Finite X] where
  I : Type
  [finite : Finite I]
  test : I → Measurements.Reading p X
  valid : ∀ i, (test i).Valid

attribute [instance] Battery.finite

namespace Battery

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {X Y : Type} [Finite X] [Finite Y]

def empty : Battery p X :=
  ⟨Empty, Empty.elim, fun e => Empty.elim e⟩

def one (r : Measurements.Reading p X) (h : r.Valid) : Battery p X :=
  ⟨Unit, fun _ => r, fun _ => h⟩

def also (b b' : Battery p X) : Battery p X :=
  ⟨b.I ⊕ b'.I, Sum.elim b.test b'.test, by
    rintro (i|i)
    exact b.valid i
    exact b'.valid i⟩

def pull (b : Battery p X) (f : Y → X) : Battery p Y :=
  ⟨b.I, fun i => (b.test i).pull f, fun i => (b.valid i).pull f⟩

def pair (b : Battery p X) (b' : Battery p Y) : Battery p (X × Y) :=
  (b.pull Prod.fst).also (b'.pull Prod.snd)

def Holds (b : Battery p X) (z : X → AinfC p) (d : ℝ) : Prop :=
  ∀ i, z ∈ (b.test i).ball d

variable {z : X → AinfC p} {d : ℝ}

lemma holds_empty : empty.Holds z d := fun e => Empty.elim e

lemma holds_one {r} {h} : (one r h).Holds z d ↔ z ∈ r.ball d :=
  ⟨fun g => g (), fun g _ => g⟩

lemma holds_also {b b' : Battery p X} :
    (b.also b').Holds z d ↔ b.Holds z d ∧ b'.Holds z d :=
  Sum.forall

lemma holds_pull {b : Battery p Y} {f : X → Y} :
    (b.pull f).Holds z d ↔ b.Holds (Measurements.Reading.gather p f z) d := Iff.rfl

lemma holds_pair {b : Battery p X} {b' : Battery p Y} {z} :
    (b.pair b').Holds z d ↔ b.Holds (Measurements.Reading.gather p Prod.fst z) d ∧ b'.Holds (Measurements.Reading.gather p Prod.snd z) d :=
  by rw [pair,holds_also,holds_pull,holds_pull]

def Same (b b' : Battery p X) (cap : ℝ) : Prop :=
  ∀ z d, 0 ≤ d → d ≤ cap → (b.Holds z d ↔ b'.Holds z d)

variable {N : Type} [Nontrivial N] [VerticalSystem]
variable (c : LocalScene p N) (ap : Apt N) (m : ℝ) (s : Rise) (w : Sweep p)

def assays (b : Battery p X) : State c.D.data X :=
  ⨆ i, c.test ap 0 (b.test i) (peak s w.a w.b m w.h)

def run (b : Battery p X) : State c.D.data X :=
  putHeat c ap X 0 m ⊔ assays c ap m s w b

lemma run_one (r : Measurements.Reading p X) (h) :
    run c ap m s w (one r h) = putRead c ap r s w.a w.b 0 m w.h := by
  change _ ⊔ (⨆ _ : Unit, c.test _ _ r _) = _
  rw [iSup_const]
  rfl

lemma run_empty :
    run c ap m s w empty = putHeat c ap X 0 m := by
  simp [run,assays,empty]

lemma assays_also (b b' : Battery p X) :
    assays c ap m s w (b.also b') = assays c ap m s w b ⊔ assays c ap m s w b' :=
  iSup_sum

lemma run_also (b b' : Battery p X) :
    run c ap m s w (b.also b') = run c ap m s w b ⊔ run c ap m s w b' := by
  rw [run,assays_also,run,run,sup_sup_sup_comm (putHeat ..) (assays ..),sup_idem]

variable [TestAPI]

lemma run_pull_aux (b : Battery p X) (f : Y → X) :
    run c ap m s w (b.pull f) =
      putHeat c ap Y 0 m ⊔ (assays c ap m s w b).pull f := by
  rw [run,assays,assays,State.pull_iSup]
  apply le_antisymm
  · refine sup_le le_sup_left (iSup_le fun i => ?_)
    change c.test _ _ ((b.test i).pull f) _ ≤ _
    rw [c.test_pull _ _ f (b.valid i) (isDepth_peak _ _ _ _ _)]
    exact sup_le_sup (record_le_putHeat ..) (le_iSup_of_le (i : b.I) le_rfl)
  · refine sup_le_sup le_rfl (iSup_le fun i => le_iSup_of_le i ?_)
    change _ ≤ c.test _ _ ((b.test i).pull f) _
    rw [c.test_pull _ _ f (b.valid i) (isDepth_peak _ _ _ _ _)]
    exact le_sup_right

lemma run_pull (b : Battery p X) (f : Y → X) (hf : Function.Injective f) :
    run c ap m s w (b.pull f) = (run c ap m s w b).pull f := by
  rw [run_pull_aux,run,State.pull_sup,putHeat_pull _ _ _ _ _ hf]

lemma run_pair (b : Battery p X) (b' : Battery p Y) :
    run c ap m s w (b.pair b') =
      (run c ap m s w b).pull Prod.fst ⊔ (run c ap m s w b').pull Prod.snd := by
  rw [pair,run_also,run_pull_aux,run_pull_aux,sup_sup_sup_comm,sup_idem,
    putHeat_prod,run,run,State.pull_sup,State.pull_sup,sup_sup_sup_comm]

open scoped ENNReal

lemma run_le [Nonempty X] (hm : 0 ≤ m) (b b' : Battery p X)
    (imp : ∀ z d, 0 ≤ d → d ≤ w.b*w.h → b.Holds z d → b'.Holds z d) :
    run c ap m s w b' ≤ run c ap m s w b := by
  let f := peak s w.a w.b m w.h
  have hf : IsDepth f := isDepth_peak _ _ _ _ _
  let v := run c ap m s w b
  let S := c.spectrum v
  have he : putHeat c ap X 0 m ≤ v := le_sup_left
  have h0 : c.Held v (0,0) id := c.held_iff.mpr (le_sup_left.trans he)
  have h1 : c.Held v (ap.atTime 0 m) id := c.held_iff.mpr (le_sup_right.trans he)
  have h (i) : S.Accepts ap 0 id (b.test i) f :=
    (c.test_le_iff_id (b.valid i) hf).mp (le_trans (b := assays c ap m s w b)
      (le_iSup_of_le i le_rfl) le_sup_right)
  refine sup_le he (iSup_le fun i => (c.test_le_iff_id (b'.valid i) hf).mpr
    ⟨h0,fun q hq => ?_⟩)
  let C := S.capacity ap 0 id q
  let g := m*q.re⁺
  let d := w.h*tent s w.a w.b q.re
  have hg : 0 ≤ g := mul_nonneg hm (posPart_nonneg _)
  have base : C.Baseline g := by
    rcases le_total q.re 0 with e | e
    · rw [show g = 0 by simp [g,posPart_eq_zero.mpr e]]
      exact C.baseline_zero
    · have hh := S.baseline h0 h1 q
      rw [real_inner_plane] at hh
      simpa [g,posPart_of_nonneg e] using hh
  have e : f q = d + g := add_comm g d
  have hd : 0 ≤ d := mul_nonneg w.nonneg (tent_nonneg ..)
  have hd' : d ≤ w.b*w.h := by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ w.nonneg
    by_cases hq : q.re ∈ Set.Ioo w.a w.b
    · exact (tent_le _ _ _ (w.pos.trans hq.1).le).trans hq.2.le
    · rw [tent_of_out _ hq]; exact w.b_pos.le
  rw [e]
  refine C.baseline_imp hg base b.valid (b'.valid i) (fun _ => d) d
    (fun j => by rw [← e]; exact (h j).2 q hq) ?_
  apply boxOut_zero
  intro z hz
  exact imp z d hd hd' (Submodule.mem_iInf _ |>.mp hz) i

lemma Same.run_eq [Nonempty X] (hm : 0 ≤ m) {b b' : Battery p X}
    (h : b.Same b' (w.b*w.h)) :
    run c ap m s w b = run c ap m s w b' :=
  le_antisymm
    (run_le c ap m s w hm b' b fun z d hd hd' => (h z d hd hd').mpr)
    (run_le c ap m s w hm b b' fun z d hd hd' => (h z d hd hd').mp)

end Battery
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
