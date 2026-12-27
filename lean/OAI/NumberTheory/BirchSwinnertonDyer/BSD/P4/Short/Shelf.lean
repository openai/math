module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Vote.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seen

/-!
# Slots at a plot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Short
open P2 SharedCat Log

variable {α I : Type} [Finite I] [LinearOrder I] {b : Budget α}
variable (R : Realization) [R.World] (B : α → AxBlock ℝ I)
variable {x y z x' y' : OTb b I} {P Q U : Panel b I}
variable {w u v : α → Wrd I}
variable {f : ∀ i, WOp (w i) (u i)} {g : ∀ i, WOp (u i) (v i)}

def seat (w : α → Wrd I) (x : OTb b I) (P : Panel b I) : Seen R b B :=
  fun s => QSlot.seat (s.sense.X (w s.i)) (plate s x) (P.on s)

structure Step (x : OTb b I) (P : Panel b I) (y : OTb b I) (Q : Panel b I) : Prop where
  le : x ≤ y
  on (s : Sonde R b B) (a : Wrd I) :
    QSlot.Step (s.sense.X a) (plate s x) (P.on s) (plate s y) (Q.on s)

structure Vote (P : Panel b I) (x y : OTb b I)
    (f : ∀ i, WOp (w i) (u i)) : Prop where
  on (s : Sonde R b B) :
    s.sense.Vote (P.on s) (plate s x) (plate s y) (f s.i)


variable {R B}

namespace Step

theorem stamp (h : QSlot.Stamp x P.cuts y Q.cuts) :
    Step R B x P y Q :=
  ⟨h.le,fun s a => by
    rw [P.on_eq,Q.on_eq]
    exact (h.map (plate s)).step⟩

theorem inc (h : x ≤ y) : Step R B x P y P := stamp (.inc h)

theorem refl (R : Realization) [R.World] (B x P) : Step R B (I:=I) (b:=b) x P x P :=
  inc le_rfl

theorem sub (h : P.cuts ⊆ Q.cuts) : Step R B x P x Q := stamp (.sub h le_rfl)

theorem trans (h : Step R B x P y Q) (k : Step R B y Q z U) :
    Step R B x P z U :=
  ⟨h.le.trans k.le,fun s a => (h.on s a).trans (k.on s a)⟩

theorem append (h : Step R B x P y Q) (U) :
    Step R B x (P.append U) y (Q.append U) :=
  ⟨h.le,fun s a => (h.on s a).append (U.on s)⟩

theorem restr (h : Step R B x P x Q) (s : Sonde R b B) :
    s.sense.Restr (P.on s) (Q.on s) :=
  fun a => QSlot.Step.self.mp (h.on s a)

theorem shift (h : Step R B x P y Q) (hxy : y-x ≤ y'-x') :
    Step R B x' P y' Q :=
  ⟨sub_nonneg.mp ((sub_nonneg.mpr h.le).trans hxy), fun s a =>
    (h.on s a).shift (by rw [TMap.sub_apply,TMap.sub_apply]; exact (plate s).lin.monotone' hxy)⟩


def arrow (h : Step R B x P y Q) (w : α → Wrd I) :
    seat R B w x P ⟶ seat R B w y Q :=
  fun s => (h.on s (w s.i)).arrow

@[simp]
theorem arrow_id (h : Step R B x P x P) (w : α → Wrd I) :
    h.arrow w = 𝟙 _ :=
  funext fun s => (h.on s (w s.i)).arrow_id

@[reassoc (attr := simp)]
theorem arrow_trans (h : Step R B x P y Q) (k : Step R B y Q z U) (w : α → Wrd I) :
    h.arrow w ≫ k.arrow w = (h.trans k).arrow w :=
  funext fun s => (h.on s (w s.i)).arrow_trans (k.on ..)

theorem isIso (h : Step R B x P y Q) (k : Step R B y Q x P) (w : α → Wrd I) :
    IsIso (h.arrow w) :=
  ⟨k.arrow w, by simp, by simp⟩

theorem arrow_eq_zero (h : Step R B x P y Q) {p : Cut (OTb b I)}
    (hk : ∀ s : Sonde R b B, s.sense.Killed (Q.on s) ((plate s).cut p))
    (hxy : x + p ≤ y) (w : α → Wrd I) :
    h.arrow w = 0 :=
  funext fun s => (h.on s (w s.i)).arrow_eq_zero (hk s _) (by
    rw [TMap.coe_cut,← TMap.add]; exact (plate s).monotone hxy)

end Step


namespace Vote

theorem comp (h : Vote R B P x y f) (k : Vote R B P y z g) :
    Vote R B P x z (fun i => (f i).comp (g i)) :=
  ⟨fun s => (h.on s).comp (k.on s)⟩

theorem id (h : x ≤ y) :
    Vote R B P x y (fun i => .id (w i)) :=
  ⟨fun s => .id ((plate s).monotone h)⟩

theorem res (h : Vote R B P x y f) (h' : Step R B z P z Q) :
    Vote R B Q x y f :=
  ⟨fun s => (h.on s).res (h'.restr s)⟩

theorem shift (h : Vote R B P x y f) (hxy : y-x ≤ y'-x') :
    Vote R B P x' y' f := by
  refine ⟨fun s => ⟨(h.on s).heard,?_⟩⟩
  have hc := (h.on s).cost
  rw [← le_sub_iff_add_le', TMap.sub_apply] at hc ⊢
  exact hc.trans ((plate s).lin.monotone' hxy)

def arrow (h : Vote R B P x y f) :
    seat R B w x P ⟶ seat R B u y P :=
  fun s => (h.on s).arrow

theorem arrow_id (h : Vote R B P x y (fun i => .id (w i))) (hxy : x ≤ y) :
    h.arrow = (Step.inc hxy).arrow w :=
  funext fun s => (h.on s).arrow_id

@[reassoc (attr := simp)]
theorem arrow_comp (h : Vote R B P x y f) (k : Vote R B P y z g) :
    h.arrow ≫ k.arrow = (h.comp k).arrow :=
  funext fun s => (h.on s).arrow_comp (k.on s)

@[reassoc]
theorem step (hp : Vote R B P x y f) (hq : Vote R B Q x' y' f)
    (h : Step R B x P x' Q) (k : Step R B y P y' Q) :
    h.arrow w ≫ hq.arrow = hp.arrow ≫ k.arrow u :=
  funext fun s => (hp.on s).step_arrow (hq.on s) (h.on ..) (k.on ..)

end Vote

variable (R B)

def Regular (P : Panel b I) : Prop :=
  ∀ (s : Sonde R b B) a, QSlot.Regular (s.sense.X a) (P.on s)

def Lit (w : α → Wrd I) (x : OTb b I) (P : Panel b I) : Prop :=
  ∀ s : Sonde R b B, Concentrated (s.sense.slot (w s.i) (P.on s)) (plate s x)


def Stripe (x y : OTb b I) (P Q U : Panel b I) : Prop :=
  QSlot.Stripe x y P.cuts Q.cuts U.cuts

namespace Stripe

omit [Finite I] [LinearOrder I] in
theorem append [Finite I] [LinearOrder I] {b : Budget α} {x y : OTb b I} {P Q U : Panel b I}
    (h : Stripe x y P Q U) (V) :
    Stripe x y (P.append V) (Q.append V) (U.append V) :=
  QSlot.Stripe.append h V.cuts

theorem fst (h : Stripe x y P Q U) : Step R B x P y Q :=
  .stamp (QSlot.Stripe.fst h)

theorem snd (h : Stripe x y P Q U) : Step R B y Q y U :=
  .stamp (QSlot.Stripe.snd h)

variable {R B} (h : Stripe x y P Q U)
include h

omit [Finite I] [LinearOrder I] [R.World] h in
theorem on [Finite I] [LinearOrder I] {b : Budget α} {R : Realization} [R.World]
    {B : α → AxBlock ℝ I} {x y : OTb b I} {P Q U : Panel b I} (h : Stripe x y P Q U)
    (s : Sonde R b B) :
    QSlot.Stripe (plate s x) (plate s y) (P.on s) (Q.on s) (U.on s) := by
  rw [P.on_eq,Q.on_eq,U.on_eq]
  exact QSlot.Stripe.map h (plate s)


theorem mono (hr : Regular R B U) (w : α → Wrd I) :
    Mono ((h.fst R B).arrow w) :=
  (Pi.mono_iff _).mpr fun s => (h.on s).arrow_mono (hr s _)

theorem exact (hr : Regular R B U) (w : α → Wrd I) :
    ExactPair ((h.fst R B).arrow w) ((h.snd R B).arrow w) :=
  ⟨funext fun s => ((h.on s).arrow_exact (hr s _)).1,
    (Pi.exact_iff _).mpr fun s => ((h.on s).arrow_exact (hr s _)).exact⟩

theorem ses (hr : Regular R B U) (hc : Lit R B w x P) :
    IsSES ((h.fst R B).arrow w) ((h.snd R B).arrow w) :=
  ⟨h.exact hr w, h.mono hr w,
    (Pi.epi_iff _).mpr fun s => ((h.on s).arrow_ses (hr s _) (hc s)).epi⟩

end Stripe
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
