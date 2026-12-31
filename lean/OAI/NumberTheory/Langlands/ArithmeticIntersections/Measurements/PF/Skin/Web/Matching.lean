module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Pair

/-!
# Matching lemmas
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

namespace Web

open OC Oscillator
variable {s : Scale} {f : Frame s}
variable {p : ℕ} [Fact p.Prime] {N : Type} {c d : FixedScene f p N}
variable {L K : Type} [Finite L] [Finite K]

variable {w : Web c d} {x : Probe c.D.data L} {y : Probe d.D.data L}

theorem Match.iSup {ι : Sort*} {x : ι → Probe c.D.data L} {y : ι → Probe d.D.data L}
    (h : ∀ i, w.Match (x i) (y i)) : w.Match (⨆ i, x i) (⨆ i, y i) := by
  intro u v huv
  have k i := h i u v (fun t a b => huv t (a.trans (le_iSup x i)) (b.trans (le_iSup y i)))
  exact ⟨iSup_le fun i => (k i).1, iSup_le fun i => (k i).2⟩

@[elab_as_elim]
theorem Match.induction {motive : Probe c.D.data L → Probe d.D.data L → Prop}
    (h : w.Match x y)
    (trial : ∀ t, motive (c.D.ofTrial t) (w.ascend t))
    (sup : ∀ {ι : Type 1} (x : ι → Probe c.D.data L) (y : ι → Probe d.D.data L),
      (∀ i, motive (x i) (y i)) → motive (⨆ i, x i) (⨆ i, y i)) :
    motive x y := by
  let ι := {t // c.D.ofTrial t ≤ x ∧ w.ascend t ≤ y}
  let a (i : ι) := c.D.ofTrial i.val
  let b (i : ι) := w.ascend i.val
  obtain ⟨u,v⟩ := h _ _ (fun t ht gt => ⟨le_iSup a ⟨t,ht,gt⟩,le_iSup b ⟨t,ht,gt⟩⟩)
  rw [u.antisymm (iSup_le fun i => i.property.1), v.antisymm (iSup_le fun i => i.property.2)]

  exact sup _ _ (fun _ => trial _)

theorem Match.price (h : w.Match x y) : x.price = y.price := by
  refine Match.induction h (fun _ => (w.pres_price _).symm) ?_
  intro ι x y ih
  rw [Probe.price_iSup, Probe.price_iSup]
  exact iSup_congr ih

theorem Match.pull (h : w.Match x y) (g : K → L) : w.Match (x.pull g) (y.pull g) := by
  refine Match.induction h ?_ ?_
  · intro t
    rw [← Scene.ofTrial_pull, ← w.pres_pull]
    exact w.match_trial _
  · intro ι x y ih
    rw [Probe.pull_iSup, Probe.pull_iSup]
    exact Match.iSup ih

theorem Match.push (h : w.Match x y) (g : L → K) : w.Match (x.push g) (y.push g) := by
  refine Match.induction h ?_ ?_
  · intro t
    rw [← Scene.ofTrial_push, ← w.pres_push]
    exact w.match_trial _
  · intro ι x y ih
    rw [Probe.push_iSup, Probe.push_iSup]
    exact Match.iSup ih

theorem Match.vert (h : w.Match x y) (u : ℝ) : w.Match (c.D.vert u x) (d.D.vert u y) := by
  refine Match.induction h ?_ ?_
  · intro t
    rw [Scene.vert_ofTrial, ← w.pres_vert]
    exact w.match_trial _
  · intro ι x y ih
    rw [Scene.vert_iSup, Scene.vert_iSup]
    exact Match.iSup ih

theorem Match.mul {x' y'} (h : w.Match x y) (k : w.Match x' y') :
    w.Match (x * x') (y * y') := by
  refine Match.induction h ?_ ?_
  · intro t
    refine Match.induction k ?_ ?_
    · intro t'
      rw [← Scene.ofTrial_mul, ← w.pres_mul]
      exact w.match_trial _
    · intro ι x y ih
      rw [Probe.mul_iSup, Probe.mul_iSup]
      exact Match.iSup ih
  · intro ι x y ih
    rw [Probe.iSup_mul, Probe.iSup_mul]
    exact Match.iSup ih

variable (w)

theorem left_total (x : Probe c.D.data L) : ∃ y, w.Match x y := by
  induction x using c.D.induction with
  | trial t => exact ⟨_, w.match_trial t⟩
  | iSup x ih =>
    choose y hy using ih
    exact ⟨_, Match.iSup hy⟩

theorem scalar (r : EReal) : w.Match (L := L) (Probe.scalar r) (Probe.scalar r) := by
  obtain ⟨z,h⟩ := w.left_total (L := Unit) (Probe.scalar r)
  obtain rfl : z = Probe.scalar r :=
    Probe.ext_unit (by rw [← h.price, Probe.price_unit_scalar, Probe.price_unit_scalar])
  simpa only [Probe.pull_scalar] using h.pull (fun _ : L => ())

theorem one : w.Match (L := L) 1 1 := by simpa only [Probe.scalar_zero] using w.scalar (L := L) 0

variable {w}

theorem Match.shift (h : w.Match x y) (r : EReal) : w.Match (x.shift r) (y.shift r) := by
  rw [Probe.shift_eq, Probe.shift_eq]
  exact h.mul (w.scalar _)

theorem Match.approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ x' y', w.Match x' y' ∧
      x' ≤ x.shift ε ∧ x ≤ x'.shift ε ∧ y' ≤ y.shift ε ∧ y ≤ y'.shift ε) :
    w.Match x y := by
  intro u v huv
  suffices ∀ ε : ℝ, 0 < ε → x ≤ u.shift ε ∧ y ≤ v.shift ε from
    ⟨Probe.le_of_le_shift (fun ε he => (this ε he).1),
     Probe.le_of_le_shift (fun ε he => (this ε he).2)⟩
  intro ε he
  obtain ⟨x',y',m,hx,kx,hy,ky⟩ := h _ (half_pos he)
  have hx' : x'.shift (-(ε/2) : ℝ) ≤ x := by rwa [Probe.shift_le_iff,EReal.coe_neg,neg_neg]
  have hy' : y'.shift (-(ε/2) : ℝ) ≤ y := by rwa [Probe.shift_le_iff,EReal.coe_neg,neg_neg]
  obtain ⟨a,b⟩ := m.shift _ u v (fun t xt yt => huv t (xt.trans hx') (yt.trans hy'))
  rw [Probe.shift_le_iff,EReal.coe_neg,neg_neg] at a b
  rw [← add_halves ε,EReal.coe_add]
  exact ⟨Probe.le_shift_trans kx a, Probe.le_shift_trans ky b⟩

theorem Match.states {ι : Type*} {x : ι → State c.D.data L} {y : ι → State d.D.data L}
    (h : ∀ i, w.Match (x i).val (y i).val) :
    w.Match (⨆ i, x i).val (⨆ i, y i).val := by
  classical
  rw [State.val_iSup,State.val_iSup]
  refine Match.iSup fun t => ?_
  induction t using Finset.induction_on with
  | empty => simpa using w.one (L := L)
  | @insert i t hn ih =>
    rw [Finset.sup_insert,Finset.sup_insert,State.val_sup,State.val_sup]
    exact (h i).mul ih

end Web
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin
