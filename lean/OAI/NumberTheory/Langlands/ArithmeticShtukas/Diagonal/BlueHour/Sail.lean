module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Band
public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Isomorphisms through windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

open scoped Ac

variable {A : Cloud} {X X' Y Y' : A.N} {t : ℝ}

abbrev Sail (A : Cloud) (X Y : A.N) := IsoA (A.W.wire X) (A.W.wire Y)

def blown (i : Sail A X X') {t : ℝ} (x : Sb (A.W.eval t X)) :=
  (A.W.coeff i.hom t).push x

variable (i : Sail A X X')

theorem blown_bot : blown i (t := t) ⊥ = ⊥ := Mor.push_bot _

theorem blown_top : blown i (t := t) ⊤ = ⊤ :=
  (Mor.push_top _).trans ((A.W.win t).iso i).hom_epic.range

theorem blown_sup (x y : Sb (A.W.eval t X)) : blown i (x ⊔ y) = blown i x ⊔ blown i y :=
  Mor.push_sup _ _ _

theorem blown_inf (x y : Sb (A.W.eval t X)) : blown i (x ⊓ y) = blown i x ⊓ blown i y :=
  ((A.W.win t).iso i).hom_monic.push_inf _ _

theorem blown_le {x y : Sb (A.W.eval t X)} (le : blown i x ≤ blown i y) : x ≤ y :=
  ((A.W.win t).iso i).hom_monic.push_le_push.mp le

theorem blown_len (x : Sb (A.W.eval t X)) :
    (len A.C).sb (blown i x) = (len A.C).sb x :=
  (len A.C).sb_push_monic ((A.W.win t).iso i).hom_monic _

variable {i} {j : Sail A Y Y'} {f : A.W.Mat X Y} {g : A.W.Mat X' Y'} (b : Band i j f g)
include b

theorem Band.push_coeff (x : Sb (A.W.eval t X)) :
    blown j ((A.W.coeff f t).push x) = (A.W.coeff g t).push (blown i x) :=
  (b.map (A.W.win t)).push _

theorem Band.pull_coeff (y : Sb (A.W.eval t Y)) :
    blown i ((A.W.coeff f t).pull y) = (A.W.coeff g t).pull (blown j y) :=
  (b.map (A.W.win t)).pull _

theorem Band.ker_coeff (t : ℝ) :
    blown i (A.W.coeff f t).ker = (A.W.coeff g t).ker :=
  (b.map (A.W.win t)).ker

theorem Band.range_coeff (t : ℝ) :
    blown j (A.W.coeff f t).range = (A.W.coeff g t).range :=
  (b.map (A.W.win t)).range

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
