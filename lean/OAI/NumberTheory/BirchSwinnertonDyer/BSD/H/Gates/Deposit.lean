module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Residual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Separate

@[expose] public section
noncomputable section

/-!
# Trilinear deposits: contract

From a family of inputs, produce a deck of deposits, each with nominal
fractions and an output wire for every triple of indices. For any thin
positive band, the law is:

* On each deposit and slot there is a family of pieces, obtained on
  positive bands by a common projection rule from the family of inputs.
* A trilinear form on these pieces gives the output on the band.
  It respects colors (inks).
* The sum of the forms gives the residual, even inserting any common
  linear operators into slots.
* If form value nonzero on pieces, they have modes near the nominal
  fractions of the band frequency; also a restriction rel. selector threshold.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates


open Spectral
variable {R : Type} [CommRing R] [Spectra R]

/-- Allowed to replace y by x. -/
def Trim (x y : R) :=
  ∀ L z, Live L x z → Live L y z

/-- Restrictions the residual imposes on nominal fractions. -/
def Knob.Allowed (k : Knob) (f : Frac) :=
  ∀ i, f i ≤ k.t + 20*k.h ∨ ∃ j, j ≠ i ∧ k.t - 20*k.h ≤ f j

/-- Proximity to nominal. -/
def NearFrac (h : ℝ) (I : Band) (f r : ℝ) :=
  (f - 2*h)*I.a ≤ r ∧ r ≤ (f + 2*h)*I.a

variable {α ι : Type}

structure Law (k : Knob) (I : Band) [Fintype ι] (x : α → R)
    (f : ι → Frac) (out : ι → Triple α → R) where
  cue : Cue
  part : ι → Slot → α → R
  proj (d i) : Fan.Projected x (part d i)
  form : ι → Tri R
  color (d) : Colored (form d)
  pay (d q) : listen I (out d q) = form d (fun i => part d i (q i))
  sum (ops : Triple (R →+ R)) (q : Triple α) :
    ∑ d, form d (fun i => ops i (part d i (q i))) =
      listen I (k.residual I cue (fun i => ops i (x (q i))))
  fires (d) (q : Triple α) (v : Triple R)
      (cut : ∀ i, Trim (v i) (part d i (q i))) (nz : form d v ≠ 0) :
    k.Allowed (f d) ∧
      ∀ i, ∃ z, Live ∅ (v i) z ∧ NearFrac k.h I (f d i) z.r

structure Hoard (α W : Type) where
  deck : Deck
  frac : deck → Frac
  out : deck → Triple α → W

def Hoard.Valid {W : Type} [CommRing W] (H : Hoard α W) (k : Knob)
    (x : α → W) (t : Test W) :=
  ∀ I, Thin k.h I → Nonempty (Law k I (fun a => t (x a))
    H.frac (fun d q => t (H.out d q)))

namespace Trim

variable {x y z : R}

lemma refl (x : R) : Trim x x := fun _ _ => id
lemma trans (h : Trim x y) (g : Trim y z) : Trim x z := fun _ _ v => g _ _ (h _ _ v)

variable [Spectral R]

protected lemma sub (h : Trim x z) (g : Trim y z) : Trim (x-y) z :=
  fun L u v => (live_sub v).elim (h L u) (g L u)

protected lemma lo (x : R) (b) : Trim (lo b x) x :=
  fun _ _ v => (live_lo v).1

protected lemma upper (x : R) (b) : Trim (upper b x) x :=
  fun _ _ v => (live_upper v).1

protected lemma listen (x : R) (I) : Trim (listen I x) x :=
  fun _ _ v => (live_listen v).1

end Trim

namespace Law

variable [Fintype ι]
variable {k : Knob} {I : Band} {x : α → R} {f : ι → Frac} {out}
variable (L : Law k I x f out)

lemma sum_pay (q : Triple α) :
    listen I (∑ d, out d q) =
    listen I (k.residual I L.cue (fun i => x (q i))) := by
  simp only [map_sum,L.pay]
  exact L.sum (fun _ => .id _) q

lemma part_ink {g : Ink R} {a J} (hx : g (listen J (x a))) (d i) :
    g (listen J (L.part d i a)) := by
  obtain ⟨p,s,e⟩ := L.proj d i J
  rw [e]
  exact s.on_ink hx

end Law
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
