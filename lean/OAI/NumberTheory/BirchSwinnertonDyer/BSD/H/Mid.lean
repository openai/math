module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.TransferDepth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DeskLens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Join
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Ops

/-!
# Intermediate pressure systems, built from stocks

This is the interface to through-price, the arithmetic inequality giving
height control of the extent to which pressures at different places disagree.
A particular use of it, `Mid.gap`, compares one network across places **and**
dilations. We will apply this with a context `W` made up of tables (certified
matrices).

At the center of the transfer proof is this idea: when we want to compare
pressures of left systems at different places and scales, we may be able
to interpolate between them such a stock with records adjoined. This
intermediary `Mid` can be proved to work by purely local comparisons to the
left systems, but in arbitrary contexts, via the preorder `Depth`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open scoped NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ M A I : Type}

namespace Config

/-- Fixed billing, even in bigger systems. -/
def Fixed (W : Config F Λ) (p : ℝ) : Prop :=
  ∀ ⦃A : Type⦄ (X : Stock F A) (f : A → Λ) (a : Base) (V : Config F A),
    markSum ((W.pull f).shift a) (fun o T => X.chargeObs o (T + V)) = p

namespace Fixed

lemma zero : Fixed (0 : Config F Λ) 0 := by
  intro A X f a V
  simp

variable {W V : Config F Λ} {p q : ℝ}

lemma add (h : W.Fixed p) (k : V.Fixed q) : Fixed (W+V) (p+q) := by
  intro A X f a S
  rw [pull_add_config,shift_add_config,markSum_add]
  simp_rw [add_comm (shift a (pull f W)) _, add_assoc]
  rw [h,k]

lemma sum (s : Finset I) {W : I → Config F Λ} {p : I → ℝ}
    (h : ∀ i, (W i).Fixed (p i)) :
    Fixed (∑ i ∈ s, W i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h _).add ih

lemma record (x) (f : Λ → M) : Fixed ({Obs.record x f} : Config F Λ) 0 := by
  intro A X g a S; rw [pull_singleton,shift_singleton,markSum_singleton,Stock.chargeObs,_root_.ite_eq_left]; rfl

lemma table (x) (f : Λ → M) (d : Table F M) :
    Fixed ({(⟨_,f,.tab d⟩,⟨x,1⟩)} : Config F Λ) d.charge := by
  intro A X g a S
  rw [pull_singleton,shift_singleton,markSum_singleton,Stock.chargeObs,_root_.ite_eq_right]
  · rfl
  · exact one_ne_zero

lemma pull (h : W.Fixed p) (g : M → Λ) : (W.pull g).Fixed p := by
  intro A X f a S
  rw [pull_pull]; exact h X _ a S

lemma bill (h : W.Fixed p) (X : Stock F Λ) (a) : X.bill (W.shift a) = p := by
  simpa [Stock.bill] using h X id a 0

end Fixed

/-- Run a static configuration at a given dilation factor. -/
def play (W : Config F Λ) (d : ℝ≥0) (v : FPlace F) := (W.dilate d).reel v

variable (d : ℝ≥0) (v : FPlace F)

lemma play_pull (W : Config F Λ) (f : M → Λ) :
    (W.pull f).play d v = Reel.pull f (W.play d v) := by
  simp [play,dil_pull]

lemma play_add (W V : Config F Λ) :
    play (W+V) d v = W.play d v * V.play d v := by simp [play]

lemma play_sum (s : Finset I) (W : I → Config F Λ) :
    play (∑ i ∈ s, W i) d v = ∏ i ∈ s, (W i).play d v := by simp [play,dil_sum,reel_sum]

lemma play_record (x : Base) (f : Λ → M) :
    play {Obs.record x.place f} d v = Reel.record (fun _ => Base.place ((d:ℝ) • x)) f := by
  simp only [play,dil_singleton,Obs.dil_record_base,reel_record]
  rfl

end Config

namespace Approx

/-- A stock equipped with outgoing label, and zero-cost static records.
The records are placed absolutely at unit dilation; the stock's anchor is
an input parameter. -/
structure Mid (F : Type) [Field F] [NumberField F] [Places F] (Λ : Type) where
  sym : Type
  X : Stock F sym
  tag : sym → Λ
  extra : Config F sym
  paid : extra.Fixed 0

namespace Mid

variable (Y : Mid F Λ) (Z : Mid F M)

def height := Y.X.height

def base (u : Submean F) := u.lens.press (Y.X.reel u.place)

def run (a : Base) (d : ℝ≥0) (v : FPlace F) : Reel DeskIx (CPlus v.p) Λ :=
  Reel.push (Y.tag ∘ Y.X.sym) (Reel.shift (fun _ => (d:ℝ) • a) (Y.X.reel v) *
    Reel.pull Y.X.sym (Y.extra.play d v))

@[instance_reducible] def change (e : M ≃ Λ) : Mid F M :=
  { Y with tag := e.symm ∘ Y.tag }

lemma run_change (e : M ≃ Λ) (a d v) :
    (Y.change e).run a d v = Reel.pull e (Y.run a d v) :=
  Reel.push_emerge ..

@[instance_reducible] def pair : Mid F (Λ × M) where
  sym := Y.sym × Z.sym
  X := Y.X.prod Z.X
  tag t := (Y.tag t.1,Z.tag t.2)
  extra := Y.extra.pull Prod.fst + Z.extra.pull Prod.snd
  paid := (add_zero (0:ℝ)) ▸ (Y.paid.pull Prod.fst).add (Z.paid.pull Prod.snd)

lemma height_pair : (Y.pair Z).height ≤ Y.height + Z.height := Y.X.height_prod Z.X

lemma base_pair (u) : (Y.pair Z).base u = Y.base u + Z.base u := by
  unfold base pair; dsimp only
  rw [Y.X.reel_prod]
  exact ((Y.X.good u).prod (Z.X.good u)).2

lemma run_pair (a d v) :
    (Y.pair Z).run a d v = Reel.pair (Y.run a d v) (Z.run a d v) := by
  simp only [run, pair, Config.play_add, Config.play_pull, Stock.reel_prod]
  rw [← Reel.push_pair]
  conv_rhs => rw [← Reel.pair_mul, ← Reel.shift_pair]; simp only [Reel.pair, Reel.pull_pull]
  rw [map_mul (Reel.pull _), Reel.pull_pull, Reel.pull_pull]
  rfl

def socket (a : Base) (W : Config F Λ) : Config F Y.sym :=
  (Y.extra + W.pull Y.tag).shift (-a)

lemma socket_bill (a : Base) {W : Config F Λ} {p : ℝ} (h : W.Fixed p) :
    Y.X.bill (Y.socket a W) = p := by
  simpa only [socket,zero_add] using (Y.paid.add (h.pull Y.tag)).bill Y.X (-a)

variable [Finite Λ]

lemma runs_through (a d) (u : Submean F) (W : Config F Λ) :
    u.lens.press (Y.run a d u.place * W.play d u.place) - Y.base u =
      Y.X.through (some u) ((Y.socket a W).dilate d) := by
  rw [run, ← Reel.push_mul,Lens.press_push]
  rw [← u.lens.press_shift _ (fun _ => d • (-a))]
  rw [← (Y.X.range u _).eq, Lens.inc, socket,Config.dil_shift,
    Config.reel_shift, Reel.pull_shift,Config.dil_add,Config.dil_pull,Config.reel_add,
    Config.reel_pull,map_mul (Reel.pull _), Reel.pull_pull]
  have e : (fun _ : DeskIx => (d:ℝ) • a) + (fun _ => d • (-a)) = 0 :=
    funext fun _ => show d • a + d • (-a) = 0 by rw [smul_neg,add_neg_cancel]
  rw [mul_assoc,map_mul,Reel.shift_shift,e,Reel.shift_zero]
  rfl

def gain (a : Base) (W : Config F Λ) (d : ℝ≥0) (u : Submean F) :=
  u.lens.press (Y.run a d u.place * W.play d u.place) - Y.base u

/-- Arithmetic comparison, in two coordinated inequalities.

All gains lie under a line through zero, and at unit dilation and the full local
means, the sum of gaps is controlled by height and the charge on the context.
This uses both the cap inequality and height accounting of [H]; see
`Stock.cost` and `Stock.through_le_global`. -/
theorem gap (a : Base) (s : Finset (FPlace F)) {W : Config F Λ} {p : ℝ} (h : W.Fixed p) :
    ∃ r : ℝ,
      (∀ (d : ℝ≥0) (u : Submean F), Y.gain a W d u ≤ d*r) ∧
      (∑ v : s, wf v.val * (r - Y.gain a W 1 (.full v.val))) ≤ Y.height + p := by
  refine ⟨Y.X.through none (Y.socket a W), fun d u => ?_, ?_⟩
  · rw [gain,runs_through, ← Stock.through_dilate]
    exact Stock.through_le_global ..
  · simp only [gain, runs_through, Config.dil_one]
    rw [← Y.socket_bill a h]
    exact (le_of_eq (Finset.sum_attach s _)).trans (Y.X.cost _ s)

end Mid

namespace Mid

variable {W : Config F Λ} [Finite Λ] [Nonempty Λ]

@[instance_reducible] def full (h : W.Fixed 0) : Mid F Λ where
  sym := Λ
  X := Stock.full F Λ
  tag := id
  extra := W
  paid := h

@[simp] lemma height_full (h : W.Fixed 0) : (full h).height = 0 :=
  Stock.height_full

@[simp] lemma base_full (h : W.Fixed 0) (u) : (full h).base u = 0 := by
  unfold base full
  dsimp only
  rw [Stock.reel_full]
  exact (u.lens.record_id _).2

lemma run_full (h : W.Fixed 0) (a d v) :
    (full h).run a d v =
      Reel.record (fun _ => Base.place ((d:ℝ) • a)) id * W.play d v := by
  simp only [run,full,Stock.reel_full, Reel.shift_record_zero]
  change Reel.push (id : Λ → Λ) (_ * Reel.pull id _) = _
  rw [Reel.push_id, Reel.pull_id]; rfl

/-- Add packet stock to the full stock. -/
@[instance_reducible] def plus (X : Stock F A) {V : Config F (Λ × A)} (h : V.Fixed 0) :
    Mid F Λ where
  sym := Λ × A
  X := (Stock.full F Λ).prod X
  tag := Prod.fst
  extra := V
  paid := h

variable (X : Stock F A) {V : Config F (Λ × A)} (h : V.Fixed 0)

lemma height_plus : (plus X h).height ≤ X.height := by
  simpa only [plus,height,Stock.height_full,zero_add] using (Stock.full F Λ).height_prod X

lemma base_plus (u) : (plus X h).base u = u.lens.press (X.reel u.place) := by
  unfold base plus
  dsimp only
  rw [Stock.reel_prod, Stock.reel_full]
  refine ((u.lens.record_id (L:=Λ) 0).1.prod (X.good u)).2.trans ?_
  rw [(u.lens.record_id _).2, zero_add]

lemma run_plus (a d v) :
    (plus X h).run a d v =
      Reel.push Prod.fst
        (Reel.record (fun _ => Base.place ((d:ℝ) • a)) Prod.fst *
          Reel.pull Prod.snd (Reel.shift (fun _ => (d:ℝ) • a) (X.reel v)) *
          Reel.pull (fun p => (p.1, X.sym p.2)) (V.play d v)) := by
  simp only [run, plus, Stock.reel_prod,Stock.reel_full,
    Reel.pull_record,Reel.pull_shift]
  erw [map_mul (Reel.shift (fun _ => (d : ℝ) • a)), Reel.shift_record_zero]
  rfl

end Mid
end Approx
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
