module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Tape

/-!
# Final desk tests in R

Letters have type `Ω`. Signals are maps `Ω → O`. A `Test` models evaluation in a
desk's local spectral algebra, with spotwise tags (ideals) and quietness. Quietness
is defined by vanishing to all levels on all positive spots. At other than the powering
prime we simply allow the level filtration to consist of the whole ring and everything
to be quiet.

One use has `Ω` infinite. A desk interprets these signals via pullback to actual
finite labels. So closure under recoding arbitrary signals still makes sense.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Zoom Kaleid Kaleid.Air Filter
open scoped Topology RealInnerProductSpace
set_option autoImplicit false
variable {D : Tube}

lemma Spot.op_one (d : Spot D) : d.op 1 = 0 :=
  by_contradiction fun h => d.pos.ne' ((d.land 1).same (.cut .one ..) h)

def palm (i : Chart) (r : ℝ) (s : Bool) : Subring (Air D) where
  carrier := {x | Palm D i r s x}
  zero_mem' := .zero
  one_mem' := .one
  add_mem' := Palm.add
  neg_mem' := Palm.neg
  mul_mem' := Palm.mul

abbrev above (i : Chart) (r : ℝ) : Subring (Air D) := palm i r true
abbrev below (i : Chart) (r : ℝ) : Subring (Air D) := palm i r false

def sector : Subring (Air D) := above .ab 1 ⊓ below .ab 2

lemma mem_sector {x : Air D} : x ∈ sector ↔ x ∈ above .ab 1 ∧ x ∈ below .ab 2 := Iff.rfl

variable {O : Type} [CommRing O] {P : Params O} {Ω : Type}

structure Test (P : Params O) (Ω : Type) where
  tube : Tube
  X : Exhibit tube.toPlot P Ω
  quiet_mul {x y} : X.level.Hush (X.ev x) → X.level.Hush (X.ev y) → X.level.Hush (X.ev (x*y))


namespace Test

variable (t : Test P Ω)

abbrev E := Air t.tube
def ev := (const t.tube).comp t.X.ev
def level : Tape t.tube := ⟨t.X.level⟩
def tag : Tape t.tube := ⟨t.X.tag⟩

def Quiet (x) := t.level.Hush (t.ev x)

def Good (x) := t.ev x ∈ sector

def Tagged (a b : ℝ) (n : ℕ) (x) :=
  ∀ d : Spot t.tube, a < d.val → d.val < b → d.op (t.ev x) ∈ t.tag.grade n

lemma rises (x) : Rises t.tube (t.ev x) := Under.const'.mpr (t.X.positive x)

lemma upper (i r x) : t.ev x ∈ above i r ↔ t.tube.Above i r (t.X.ev x) := by
  change Palm _ _ _ _ _ ↔ _
  rw [Palm,and_iff_right (t.rises x)]
  simp_rw [ev,RingHom.comp_apply,Under.const',ray]
  simp [sg, Plot.Above]

lemma lower (i r x) : t.ev x ∈ below i r ↔ t.tube.Below i r (t.X.ev x) := by
  change Palm _ _ _ _ _ ↔ _
  rw [Palm,and_iff_right (t.rises x)]
  simp_rw [ev,RingHom.comp_apply,Under.const',ray]
  simp [sg, Plot.Below]


lemma hush (x) : t.Quiet x ↔ t.X.level.Hush (t.X.ev x) :=
  forall_congr' fun _ => t.level.at_const

lemma tagged (l h n x) : t.Tagged l h n x ↔ t.X.tag.Tag l h n (t.X.ev x) :=
  t.tag.tag_const

lemma op_scalar (d : Spot t.tube) (a : O) (x) :
    d.op (t.ev (fun _ => a) * x) = t.ev (fun _ => a) * d.op x := by
  induction x using hence
  exact same (.of_forall fun _ => t.X.scalar _ a _)

lemma recode_sector {x} (h : t.Good x) (f : O → O) : t.Good (fun w => f (x w)) := by
  rw [Good,mem_sector,t.upper,t.lower] at h ⊢
  exact ⟨t.X.recode h.1 f,t.X.recode h.2 f⟩

lemma recode_quiet {x} (h : t.Quiet x) (f : O → O) : t.Quiet (fun w => f (x w)) :=
  (t.hush _).mpr (t.X.recode_quiet ((t.hush _).mp h) f)

lemma digits (n : ℕ) {x} (h : ∀ w, P.box.InBox (P.p^n) (x w))
    (k : t.level.At (P.e*n) (t.ev x)) : t.Quiet x :=
  (t.hush _).mpr (t.X.digits n h (t.level.at_const.mp k))

lemma uniformizer (x) (n : ℕ) :
    t.ev (fun _ => P.uu) * x ∈ t.level.grade (n+1) ↔ x ∈ t.level.grade n := by
  induction x using hence
  exact (t.level.mem.trans (eventually_congr (.of_forall fun _ => t.X.uniformizer _ n))).trans
    t.level.mem.symm


lemma prime_level : (P.p : t.E) ∈ t.level.grade P.e := by
  rw [← map_natCast (const t.tube)]
  exact t.level.mem.mpr (.of_forall fun _ => t.X.prime_level)

lemma root {x} (n : ℕ) : x ∈ t.level.grade n →
    x^P.p ∈ t.level.grade (P.p*n+1) → x ∈ t.level.grade (n+1) := by
  induction x using hence with | _ a =>
  have eq : feed a ^ P.p = feed (D := t.tube) (fun k => (a k)^P.p) := by
    rw [show (fun k => (a k)^P.p) = a^P.p from rfl]
    exact (Germ.coe_pow ..).symm
  rw [eq,t.level.mem,t.level.mem,t.level.mem]
  exact fun h k => (h.and k).mono fun _ q => t.X.root _ q.1 q.2

end Test

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
