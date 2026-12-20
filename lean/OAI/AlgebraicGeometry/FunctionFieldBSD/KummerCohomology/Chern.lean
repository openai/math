module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Adic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Etale

/-!
# Kummer first Chern class, a.k.a. divisor cycle class

For the Pic → H¹(G_m) map, recall the sign convention in the seed.
With local frames u_i, the Godement cocycle `frameEtCo` is locally
δ_Godement(u_i). We take Pic → H¹ to send L to *minus* that cocycle's
class. Thus it corresponds to u_j/u_i on the Čech side (in the
Čech-first bicomplex, the total differential of (u_i) is the sum of
that Čech cocycle and the Godement cocycle). First Chern composes
this Pic → H¹ with the positive Kummer connecting map, so is
`KummerRoot.c1` in the presence of coordinates (see comparison file);
in particular matches the usual positive orientation.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations.Picard

variable {X Y : Scheme.{0}} {n m : ℕ}

/-- The units class of a line bundle. -/
def lineClass (X : Scheme.{0}) : X.Pic →+ HU X 1 :=
  Scheme.Pic.lift (fun L => -frameEt L)
    (fun L M => by rw [frameEt_mul, neg_add]) (fun _ _ h => congrArg Neg.neg (frameEt_eq h))

lemma lineClass_pic (L : X.Line) : lineClass X (X.pic L) = -frameEt L :=
  Scheme.Pic.lift_pic ..

lemma pullU_lineClass (f : X ⟶ Y) (c : Y.Pic) :
    pullU 1 f (lineClass Y c) = lineClass X (f.picMap c) := by
  obtain ⟨L,rfl⟩ := Y.pic_surjective c
  rw [f.picMap_pic, lineClass_pic, lineClass_pic, map_neg]
  exact congrArg Neg.neg (pull_frameEt f L)

/-- Finite-level first Chern. -/
def c1 (h : Good n X) : X.Pic →+ H n X 2 :=
  (conn h (show 1+1 = (2:ℤ) from rfl)).comp (lineClass X)

lemma pull_c1 (h : Good n Y) (f : X ⟶ Y) (c : Y.Pic) :
    pull n 2 f (c1 h c) = c1 (h.pull f) (f.picMap c) := by
  rw [c1, c1, AddMonoidHom.comp_apply, pull_conn, pullU_lineClass]
  rfl

lemma lower_c1 (d : m ∣ n) (h : Good n X) (c : X.Pic) :
    lower d X 2 (c1 h c) = c1 (h.of_dvd d) c :=
  lower_conn d h rfl (lineClass X c)

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Integral first Chern. -/
def c1Z (h : Good ℓ X) : X.Pic →+ HZ ℓ X 2 :=
  Deep.ATower.liftAdd (fun a => c1 (h.pow a)) (fun _ c => lower_c1 _ _ c)

lemma c1Z_val (h : Good ℓ X) (c : X.Pic) (a : ℕ) :
    c1Z h c a = c1 (h.pow a) c := rfl

lemma pullZ_c1Z (h : Good ℓ Y) (f : X ⟶ Y) (c : Y.Pic) :
    pullZ ℓ 2 f (c1Z h c) = c1Z (h.pull f) (f.picMap c) :=
  Deep.ATower.Lim.ext fun a => pull_c1 (h.pow a) f c

/-- Rational first Chern. -/
def c1Q (h : Good ℓ X) : X.Pic →+ HQ ℓ X 2 :=
  (toQ ℓ X 2).toAddMonoidHom.comp (c1Z h)

lemma toQ_c1Z (h : Good ℓ X) (c : X.Pic) : toQ ℓ X 2 (c1Z h c) = c1Q h c := rfl

lemma pullQ_c1Q (h : Good ℓ Y) (f : X ⟶ Y) (c : Y.Pic) :
    pullQ ℓ 2 f (c1Q h c) = c1Q (h.pull f) (f.picMap c) := by
  rw [← toQ_c1Z, pullQ_toQ, pullZ_c1Z, toQ_c1Z]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
