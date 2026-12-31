module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Hue

/-!
# Joint spectra interface to record holdings and profile tests

For a sector viewed robustly over all primary samples. Bits determined
by copies; profiles off zero determined by bounded depth tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


open scoped ENNReal

variable {L : Type} [Finite L] {p : Nat.Primes}

/-- Agreement with a sector algebra at prime p; no existential
or uniqueness convention in the specification.
Frame-dependent choices of implementations can result in different
algebras, each subject to this same specification. -/
structure Joint (s : Raster V L) (A : Set (V.B.sample p))
    {holds : Book V.N → Set L → Prop} (S : Spectrum p holds) : Prop where
  copies {X : Type} (x : L → X) (v : Book V.N) :
    Bits holds v x ↔ Buys s A (record v (info x) p)
  accepts {X : Type} [Finite X] {x : L → X} (hx : Bits holds (0,0) x)
      (a : Apt V.N) {r : Reading p X} (hr : r.Valid)
      {c : Cell Plane} (hc : ¬c.IsCentral) (d : ℝ) :
    S.Accepts a 0 x r (ink c d) ↔ Buys s A (swatch a x r c d)

namespace Joint

variable {s : Raster V L} {A : Set (V.B.sample p)}
variable {holds : Book V.N → Set L → Prop} {S : Spectrum p holds} (h : Joint s A S)
include h

variable {X : Type} {x : L → X}

lemma bits_iff (x : L → X) (v) :
    Bits holds v x ↔ ∀ i : Sight V p, i.Through A → i.view.Sees s v (info x) := by
  rw [h.copies, buys_record_iff]


lemma bits (hx : ∀ᶠ σ in through, axis (info x) 0 ≤ s σ) :
    Bits holds (0,0) x :=
  (h.bits_iff ..).mpr fun _ _ => View.free_of_eventually _ hx

variable [Finite X] {a : Apt V.N} {r : Reading p X}

lemma saturated (hx : Bits holds (0,0) x) (hr : r.Valid)
    {c : Cell Plane} (hc : ¬c.IsCentral) :
    Saturated s A a x r c ↔ ∀ q ∈ c, S.profile a 0 x r q = ∞ :=
  (forall_congr' (fun d => (h.accepts hx _ hr hc d).symm)).trans (accepts_ink_iff _ hx hc)

lemma bright (hx : Bits holds (0,0) x) (hr : r.Valid)
    {W : Set Plane} (op : IsOpen W) (off : 0 ∉ W) :
    Bright s A a x r W ↔ ∀ q ∈ W, S.profile a 0 x r q = ∞ :=
  bright_iff (fun _ hc => h.saturated hx hr hc) op off

lemma wall [ProfileAPI] (hx : Bits holds (0,0) x) (d) :
    Wall s A a x d ↔ ∀ r : ℝ, 0 ≤ r → Bits holds (a.atTime 0 (r • d)) x := by
  refine Iff.trans ?_ (wall_copies S hx a d)
  exact forall_congr' fun _ =>
    h.bright hx (Reading.valid_digit ..) (wall_open d) (wall_off d)

end Joint

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
