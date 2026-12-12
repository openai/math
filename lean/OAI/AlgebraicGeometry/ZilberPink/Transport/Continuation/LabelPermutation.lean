module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.Markings
public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.ColumnOperations
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
Color axis (Betti and level label permutations on frames).
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {k : ℝ} {a : ThermalData k} {t : Therm} {W : GridW a t} {C D e : ℝ} {c N : ℕ}

abbrev Key (L : TensorBand) := GL L.n ℤ

abbrev imprint (L : TensorBand) : Key L →* High L := (spool L).comp (VariationTuple.integer _)

abbrev paint (L : TensorBand) : High L →* Equiv.Perm L.X :=
  (DigitWindows.ccontra _).comp (GeneralLinearGroup.map (DigitRing.low (Nat.le_succ _)))

abbrev stripe (L : TensorBand) := (left L).comp (paint L)

lemma paint_add (g : High L) (x y) : paint L g (x+y) = paint L g x + paint L g y :=
  map_add (DigitWindows.ccontraAdd _ (GeneralLinearGroup.map (DigitRing.low (Nat.le_succ _)) g)) x y

lemma paint_spool (g : GL L.n ℤ_[2]) : paint L (spool L g) = dyadic L g :=
  congrArg (DigitWindows.ccontra (Word L.R)) (ArithmeticSystem.toSpool_low (Nat.le_succ L.R.len) g)

lemma paint_imprint (g : Key L) : paint L (imprint L g) = labels L g :=
  (paint_spool _).trans (dyadic_cast ..)

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
def color (g : High L) (x : a.c.fuel.A L.X) : a.c.fuel.A L.X := run (paint L g) x
lemma color_one (x : a.c.fuel.A L.X) : color 1 x = x := by
  unfold color
  rw [map_one]
  exact run_id _

lemma color_mul (g h : High L) (x : a.c.fuel.A L.X) : color (g*h) x = color g (color h x) := by
  unfold color; rw [map_mul]
  exact run_seq (paint L h) (paint L g) x

lemma caps_color (g : High L) {x : a.c.fuel.A L.X} {b f} (h : Caps b f x) : Caps b f (color g x) :=
  h.run ⟨_,paint_add g⟩

lemma color_iso (g : High L) : Isometry (color (a:=a) g) := isometry_run _

def neon (V : TensorPresentation O L.n) (W : GridW a t) (x : O.Mark) := lamp L V.B W (V.F x)

lemma caps_neon {x : O.Mark} : Caps t.l t.u (neon V W x) := caps_lamp

structure GridTimeBounds (V : TensorPresentation O L.n) (W : GridW a t) (c : ℕ) (C D e : ℝ) (N : ℕ) : Prop where
  light : PairingBounds L V.B W C e N
  cost : c ≤ D
  deep : C ≤ D
  radius : PeriodCalibration.radius L.I t.width 1 ≤ D

lemma GridTimeBounds.nonneg (g : GridTimeBounds V W c C D e N) : 0 ≤ D :=
  (Nat.cast_nonneg _).trans g.cost

lemma GridTimeBounds.neon (g : GridTimeBounds V W c C D e N) {x y} (v : O.Same x y) :
    neon V W y = color (imprint L (V.shift v)) (neon V W x) := by
  rw [color, paint_imprint]
  exact g.light.swing (V.positive _) (V.positive _) _ (V.isom v) (V.flag v)

namespace Kit

variable {y z : m.P.A →+* ℂ} {x x' : O.Mark}

def frame (K : Kit m V) (i : Match m y x) := (K.β i).toRingHom

lemma via (K : Kit m V) (i : Match m y x) (j : Match m z x')
    (v : φ.comp y = z) (r : O.Along φ x x') :
    K.frame j = K.F.push (spool L (V.tr r.route)) (φ.comp (K.frame i)) := by
  have d := K.rides i j (Tangent.via φ v)
  rw [show i.route j (Tangent.via φ v) = r.route from funext fun _ => send_via ..] at d
  unfold frame
  rw [← d,Torsor.pushSol_toRingHom]
  exact congrArg _ (EtalePathAction.sol_field _ _)

lemma flip (K : Kit m V) (i : Match m y x) (j : Match m z x')
    (v : y = z) (r : O.Same x x') :
    K.frame j = K.F.push (imprint L (V.shift r)) (K.frame i) := by
  rw [K.via i j (φ:=.id _) v r, V.tr_shift]; rfl

end Kit
end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
