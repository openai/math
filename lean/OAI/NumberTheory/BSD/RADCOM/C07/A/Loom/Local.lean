module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Local cylinders

On the local net the packets specialize as cylinders.
Both reduced- and unreduced-spectator formulas.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Loom

variable {W : Coh} [W.Here] {Λ : Type*} {l : Loom W Λ} {B : Box} {w : ℝ}
  (p : Nat.Primes) {d : ℝ}

theorem locNet_box {A : Box} (hd : 0 ≤ d)
    (vb : W.Host (l.R.S B w) (W.η.arr (l.R.res B A w)).ker) (zb : W.Bundle l.Z) :
    (l.locNet B w p d).box A =
      (W.place p).spec d (l.R.S B w) (W.η.arr (l.R.res B A w)).ker *
      ((W.place p).red d l.Z).full :=
  ((W.extended p).dom vb).spec_mul_red_full hd zb

theorem locNet_box' {A : Box} (hd : 0 ≤ d)
    (vb : W.Host (l.R.S B w) (W.η.arr (l.R.res B A w)).ker) (zb : W.Bundle l.Z) :
    (l.locNet B w p d).box A =
      (W.place p).spec d (l.R.S B w) (W.η.arr (l.R.res B A w)).ker * l.Z.full :=
  ((W.extended p).dom vb).spec_mul_full hd zb

variable {i : ℕ} {g : Λ} {x : ℝ}

theorem locNet_y (hd : 0 ≤ d)
    (vb : W.Host (l.R.S B w) (l.packY i B w g x)) (zb : W.Bundle l.Z) :
    (l.locNet B w p d).y i g x =
      (W.place p).spec d (l.R.S B w) (l.packY i B w g x) *
      ((W.place p).red d l.Z).full :=
  ((W.extended p).dom vb).spec_mul_red_full hd zb

theorem locNet_y' (hd : 0 ≤ d)
    (vb : W.Host (l.R.S B w) (l.packY i B w g x)) (zb : W.Bundle l.Z) :
    (l.locNet B w p d).y i g x =
      (W.place p).spec d (l.R.S B w) (l.packY i B w g x) * l.Z.full :=
  ((W.extended p).dom vb).spec_mul_full hd zb

theorem locNet_z (hd : 0 ≤ d)
    (vb : W.Bundle (l.R.S B w)) (zb : W.Host l.Z (l.packZ i g x)) :
    (l.locNet B w p d).z i g x =
      ((W.place p).red d (l.R.S B w)).full *
      (W.place p).spec d l.Z (l.packZ i g x) :=
  ((W.extended p).dom zb).spec_red_full_mul hd vb

theorem locNet_z' (hd : 0 ≤ d)
    (vb : W.Bundle (l.R.S B w)) (zb : W.Host l.Z (l.packZ i g x)) :
    (l.locNet B w p d).z i g x =
      (l.R.S B w).full * (W.place p).spec d l.Z (l.packZ i g x) :=
  ((W.extended p).dom zb).spec_full_mul hd vb

end OAI.NumberTheory.BSD.RADCOM.Cones.Loom
