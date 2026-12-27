module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Actions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Nibble

/-!
# Etching: presentation in degree one

`c.Etch w` means that the arithmetic Čech class `c` is in degree one and
presented by the explicit cocycle `w` (on a finite étale cover). This
predicate is how the `engrave` constructor should be used. We include:
* detection by checking values on pairs;
* operations (including varying the cover under pullback);
* trace: criterion using fiber sums of values.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

namespace Scint

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]
variable {τ σ : GalAbs k →* A} {m n : ℕ}
variable {A' A'' : Type} [CommRing A'] [CommRing A'']
variable {c d : Scint B X A} {a b : P.net A}

open Filter


variable {Y Y' : QP k} {p : Y ⟶ X} {q : Y' ⟶ X'}

/-- A presentation of an arithmetic class by a difference cocycle. -/
structure Etch (c : Scint B X A) (w : Nibble B p A) : Prop where
  deg : c.deg = 1
  cov : p.IsEtCover
  surj : Function.Surjective (B.map p)
  mark : c.Mark ⟨Y,p,cov,surj⟩ w.stroke

namespace Etch

variable {w : Nibble B p A}

def canopy (h : c.Etch w) : Canopy B X :=
  ⟨Y,p,h.cov,h.surj⟩

lemma respects (h : c.Etch w) : w.Respects c.tw := by
  intro t y z e
  have a := h.mark.respects t 1 (Tuple.pair y z e)
  rw [Nibble.val_stroke, Nibble.val_stroke] at a
  exact a

lemma eq (h : c.Etch w) (k : d.Etch w) (t : c.tw = d.tw) : c = d :=
  ext (h.deg.trans k.deg.symm) t h.mark k.mark


lemma congr (h : c.Etch w) {w' : Nibble B p A}
    (e : ∀ y z H, w.val y z H = w'.val y z H) : c.Etch w' := by
  obtain rfl : w = w' := Nibble.ext (funext fun y => funext fun z => funext (e y z))
  exact h

end Etch

lemma stroke_valid (P : Canopy B X) {w : Nibble B P.p A}
    (hw : w.Respects τ) : P.Valid 1 τ w.stroke :=
  ⟨w.deg_stroke, w.cycle_stroke,
    .of_deg 1 w.deg_stroke (fun t v => by
      rw [Nibble.val_stroke,Nibble.val_stroke]
      exact hw t _ _ (v.eq ..))⟩

section
variable (w : Nibble B p A) (hp : p.IsEtCover) (hs : Function.Surjective (B.map p))
  (τ : GalAbs k →* A) (hl : IsLocallyConstant τ) (hw : w.Respects τ)

/-- Class defined by an equivariant nibble. -/
def engrave : Scint B X A :=
  paint (stroke_valid ⟨Y,p,hp,hs⟩ hw) hl

lemma engrave_spec : (engrave w hp hs τ hl hw).Etch w :=
  ⟨rfl,hp,hs,paint_mark ..⟩

@[simp] lemma deg_engrave : (engrave w hp hs τ hl hw).deg = 1 := rfl
@[simp] lemma tw_engrave : (engrave w hp hs τ hl hw).tw = τ := rfl

end

lemma Mark.etch (ha : c.Mark P a) (hd : c.deg = 1) {w : Nibble B P.p A}
    (h : ∀ y z H, Net.val a 1 (.pair y z H) = w.val y z H) :
    c.Etch w := by
  have e : a = w.stroke := by
    apply Net.ext_deg 1 (ha.deg.cast (by rw [hd])) w.deg_stroke
    intro t
    rw [Nibble.val_stroke, Nibble.atTuple, ← h, Tuple.pair_self]
  exact ⟨hd, P.cov, P.surj, e ▸ ha⟩

lemma Mark.etchCycle (ha : c.Mark P a) (hd : c.deg = 1) :
    c.Etch (Nibble.ofCycle a ha.cycle) :=
  ha.etch hd (fun _ _ _ => rfl)

namespace Etch

variable {w : Nibble B p A}

lemma neg (h : c.Etch w) : (-c).Etch (-w) :=
  ⟨h.deg,h.cov,h.surj, by rw [Nibble.neg_stroke]; exact h.mark.neg⟩

lemma smul (h : c.Etch w) (r : A) : (r • c).Etch (r • w) :=
  ⟨h.deg,h.cov,h.surj, by rw [Nibble.smul_stroke]; exact h.mark.smul _⟩

lemma coeff (h : c.Etch w) (φ : A →+* A') : (c.coeff φ).Etch (w.coeff φ) :=
  ⟨h.deg,h.cov,h.surj, by rw [Nibble.coeff_stroke]; exact h.mark.coeff _⟩

lemma bc (s : C.Step k) {w : Nibble s.src p A} {c} (h : Etch c w) :
    (c.bc s).Etch (w.bc s) :=
  ⟨h.deg,h.cov.bc _,h.surj,h.mark.bc s⟩

lemma pull {f : X' ⟶ X} (h : c.Etch w) (u : Q.Lift h.canopy f) :
    (c.pull f).Etch (w.pull (q := Q.p) u.box) :=
  ⟨h.deg,Q.cov,Q.surj,by rw [Nibble.pull_stroke]; exact h.mark.pull u⟩

lemma refine (h : c.Etch w) (u : P.To h.canopy) :
    c.Etch (w.pull (q := P.p) u.box) :=
  ⟨h.deg,P.cov,P.surj,by rw [Nibble.pull_stroke]; exact h.mark.refine u⟩

lemma pull_of_val (h : c.Etch w) (f : X' ⟶ X)
    (hq : q.IsEtCover) (hs : Function.Surjective (B.map q))
    (g : B.pt Y' → B.pt Y) (ew : ∀ y, B.map p (g y) = B.map f (B.map q y))
    (cg : Continuous g) (tg : ∀ (t : B.Turn) y, t.on _ (g y) = g (t.on _ y))
    {w' : Nibble B q A}
    (e : ∀ y z H H', w.val (g y) (g z) H = w'.val y z H') :
    (c.pull f).Etch w' :=
  (pull h (f := f) (Q := ⟨Y',q,hq,hs⟩) ⟨g,ew,cg,tg⟩).congr (fun _ _ _ => e ..)

lemma pull_alg (h : c.Etch w) {f : X' ⟶ X}
    (hq : q.IsEtCover) (hs : Function.Surjective (B.map q))
    (g : Y' ⟶ Y) (ew : g ≫ p = q ≫ f)
    {w' : Nibble B q A}
    (e : ∀ y z H H', w.val (B.map g y) (B.map g z) H = w'.val y z H') :
    (c.pull f).Etch w' :=
  (pull h (f := f) (Q := ⟨Y',q,hq,hs⟩) (.alg g ew)).congr (fun _ _ _ => e ..)

/-- A pair nibble on the base canopy obtained as fiber sums presents the trace. -/
lemma tr (hf : f.IsEtCover)
    {w : Nibble B (Q.base f).p A} (h : c.Etch w) {w' : Nibble B Q.p A}
    (e : ∀ y z (H : Q.map y = Q.map z),
      (∑ᶠ x : B.map f ⁻¹' {Q.map y},
        w.val ⟨(y,x.val),Eq.symm x.prop⟩ ⟨(z,x.val),(Eq.trans x.prop H).symm⟩ rfl) =
      w'.val y z H) :
    (c.tr hf).Etch w' := by
  apply (Mark.tr (Q := Q) h.mark hf).etch h.deg
  intro y z H
  rw [Canopy.trace,Net.val_trace, ← e]
  let t := Tuple.pair y z H
  change (∑ᶠ x : B.map f ⁻¹' {Q.map y},
    Net.val w.stroke 1 ((Q.pb f).sprig t x.val x.prop)) = _
  apply finsum_congr
  intro x
  have eq : (Q.pb f).sprig t x.val x.prop =
      Tuple.pair ⟨(y,x.val),Eq.symm x.prop⟩ ⟨(z,x.val),(Eq.trans x.prop H).symm⟩ rfl :=
    (Q.pb f).sprig_eq _ _ _ rfl (by intro i; fin_cases i <;> rfl)
  rw [eq,Nibble.val_stroke,Nibble.atTuple_pair]

end Etch

end Scint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
