module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.PulseSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NoteV
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NoteF
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.FixedLocal

/-!
# Biextension scalar via an infinitesimal move on frames
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {X Y X' Y' : AGp (Sp k)}
  {s t : k →+* R} {s' t' : k →+* S}

open OAI.AlgebraicGeometry.FunctionFieldBSD (ADer)

variable {D : ADer R} {D' : ADer S}
  (ds : D.Fixed (Sp.pt s)) (ds' : D'.Fixed (Sp.pt s'))

private lemma constant_local : IsLocalHom (algebraMap R R[ε]) :=
  Derivation.isLocalHom_edge (0 : ADer R)

attribute [local instance] constant_local

namespace PulseAux

open Ink

lemma dlog_eq (a : Ink R) : dlog D a = tick (map D.edge a) := rfl

lemma dlog_add (a b : Ink R) : dlog D (a+b) = dlog D a + dlog D b := by simp [dlog_eq]

lemma dlog_sub (a b : Ink R) : dlog D (a-b) = dlog D a - dlog D b := by simp [dlog_eq]

lemma dlog_zero : dlog D 0 = 0 := by simp [dlog_eq]

lemma dlog_map (φ : R →+* S) (eqn : ∀ x, D' (φ x) = φ (D x)) (a : Ink R) :
    dlog D' (map φ a) = φ (dlog D a) := by
  simp [Ink.dlog, ← map_neg, eqn]

lemma dlogD_move (φ : R →+* S) (eqn : ∀ x, D' (φ x) = φ (D x))
    (hs : φ.comp s = s') (x : X.atPt s) :
    X.dlogD _ D' ds' (X.mapPt φ hs x) = X.tanMapPt φ hs (X.dlogD _ D ds x) :=
  dlogD_map φ (spu hs) ds ds' eqn x

private lemma motion (x : X.atPt s) :
    X.map _ ds x = X.liftDual _ x + (X.dlogD _ D ds x).pt := by
  rw [pt_dlogD]; abel

private lemma still {x : X.atPt s} (dx : D.Fixed x.val) :
    X.map _ ds x = X.liftDual _ x := pt.ext dx

variable [IsLocalRing R] [IsLocalRing S]

private lemma gap_square_aux (L : Paper X Y)
    (φ : R →+* S) (q : R →+* R[ε]) (q' : S →+* S[ε]) [IsLocalHom q] [IsLocalHom q']
    (e : q'.comp φ = (mapCoeff φ).comp q)
    (h : (Sp.pt s).map q = thick (Sp.pt s)) (x : X.atPt s) (y : Y.atPt s) :
    gap L (mapCoeff φ) (X.map q h x) (Y.map q h y) = Ink.map q' (gap L φ x y) := by
  have a := congrArg (fun f => tr L f (pairPt x y).val) e
  rw [tr_comp, tr_local, zero_add, tr_comp, tr_local _ q, map_zero, add_zero,
      ← val_map _ h, map_pairPt] at a
  exact a.symm

private lemma tick_gap (L : Paper X Y)
    (φ : R →+* S) (x : X.atPt s) (y : Y.atPt s) :
    tick (gap L (mapCoeff φ) (X.liftDual _ x) (Y.liftDual _ y)) = 0 := by
  rw [liftDual, liftDual,
      gap_square_aux _ _ _ _ (mapCoeff_comp_algebraMap φ).symm, tick_constant]

private lemma quad_r (B : Biext X Y) {z : (Sp k).pt R}
    (x : X.pt z) (a b c d : Y.pt z) :
    B.r x (a+b) (c+d) + B.r x a b + B.r x c d =
      B.r x (a+c) (b+d) + B.r x a c + B.r x b d := by
  rw [B.assoc_r, B.assoc_r x a c, add_assoc, ← B.assoc_r,
      add_assoc (B.r x a (c+(b+d))), ← B.assoc_r x c,
      B.comm_r x c b, add_left_comm c b d, add_comm c b]

end PulseAux

namespace LieNote

open PulseAux

variable {B : Biext X Y} {U : X.UVE} (n : LieNote B U)
variable [IsLocalRing R] [IsLocalRing S]

/-- Log infinitesimal change in the frame, after accounting for
the point motion in Y and for the note at e. -/
def tau (e : U.E.atPt s) (y : Y.atPt s) (a : Ink R) : R :=
  Ink.dlog D a -
    Ink.tick (B.r (X.liftDual _ (U.p.pt _ e)) (Y.liftDual _ y) (Y.dlogD _ D ds y).pt) -
    n.val e (Y.dlogD _ D ds y)

lemma tau_ink (e : U.E.atPt s) (y : Y.atPt s) (a b : Ink R) :
    n.tau ds e y (a+b) = n.tau ds e y a + Ink.dlog D b := by
  rw [tau, tau, dlog_add]; abel

lemma tau_vec (w : Fin U.n → R) (y : Y.atPt s) (a : Ink R) :
    n.tau ds (U.i _ w) y a = Ink.dlog D a - n.pair w (Y.dlogD _ D ds y) := by
  simp [tau, n.vec, pair]

lemma tau_fixed (e : U.E.atPt s) (y : Y.atPt s) (dy : D.Fixed y.val) (a : Ink R) :
    n.tau ds e y a = Ink.dlog D a := by
  simp [tau, (dlogD_eq_zero_iff ds y).mpr dy]

lemma tau_move (φ : R →+* S) (hs : φ.comp s = s')
    (eqn : ∀ x, D' (φ x) = φ (D x))
    (e : U.E.atPt s) (dx : D.Fixed (U.p.pt _ e).val)
    (y : Y.atPt s) (a : Ink R) :
    n.tau ds' (U.E.mapPt φ hs e) (Y.mapPt φ hs y)
      (gap B.L φ (U.p.pt _ e) y + Ink.map φ a) = φ (n.tau ds e y a) := by
  have g := gap_square_aux B.L φ _ _ (Derivation.edge_map φ eqn) ds (U.p.pt _ e) y
  rw [still ds dx, motion ds] at g
  rw [tau, tau, dlog_add, dlog_map φ eqn,
      dlogD_move ds ds' φ eqn hs, n.move, Hom.pt_mapPt,
      ← move_lift, ← move_lift, ← move_tan, B.move_r, g]
  simp only [map_add, map_sub, tick_gap, Ink.tick_map, dlog_eq]
  abel

lemma tau_left (e e' : U.E.atPt s)
    (dx : D.Fixed (U.p.pt _ e).val) (dx' : D.Fixed (U.p.pt _ e').val)
    (y : Y.atPt s) (a a' : Ink R) :
    n.tau ds (e+e') y (B.l (U.p.pt _ e) (U.p.pt _ e') y + a + a') =
      n.tau ds e y a + n.tau ds e' y a' := by
  rw [tau, tau, tau, dlog_add, dlog_add, map_add, map_add, n.add, dlog_eq,
      ← B.local_l _ ds, still ds dx, still ds dx', motion ds]
  have L : B.l (X.liftDual _ (U.p.pt _ e)) (X.liftDual _ (U.p.pt _ e')) (Y.liftDual _ y) =
      Ink.map (algebraMap R R[ε]) (B.l (U.p.pt _ e) (U.p.pt _ e') y) := B.local_l ..
  rw [← sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mpr (B.quad _ _ _ _)), L]
  simp only [map_sub, map_add, Ink.tick_constant]
  abel

lemma tau_right (e : U.E.atPt s) (dx : D.Fixed (U.p.pt _ e).val)
    (y y' : Y.atPt s) (a a' : Ink R) :
    n.tau ds e (y+y') (B.r (U.p.pt _ e) y y' + a + a') =
      n.tau ds e y a + n.tau ds e y' a' := by
  rw [tau, tau, tau, dlog_add, dlog_add, map_add, map_add, Tan.pt_add, map_add, dlog_eq,
      ← B.local_r _ ds, still ds dx, motion ds, motion ds]
  have L : B.r (X.liftDual _ (U.p.pt _ e)) (Y.liftDual _ y) (Y.liftDual _ y') =
      Ink.map (algebraMap R R[ε]) (B.r (U.p.pt _ e) y y') := B.local_r ..
  rw [← sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mpr (quad_r B _ _ _ _ _)), L]
  simp only [map_sub, map_add, Ink.tick_constant, TickForm.tick_r]
  abel

lemma tau_add_vec (e : U.E.atPt s) (w : Fin U.n → R)
    (y : Y.atPt s) (a : Ink R) :
    n.tau ds (e + U.i _ w) y a = n.tau ds e y a - n.pair w (Y.dlogD _ D ds y) := by
  simp [tau, n.add_vec, n.vec, pair, sub_add_eq_sub_sub]

variable {p : ℕ} [Fact p.Prime] {q : (p : Γ(Sp k, ⊤)) = 0}
  {h : (p : R) = 0} (f : (fro p h).comp s = t)
  {h' : (p : S) = 0} (f' : (fro p h').comp s' = t')
  (c : Cart ((Sp k).iterateFrobenius p q 1) X' X)
  (d : Cart ((Sp k).iterateFrobenius p q 1) Y' Y)

lemma tau_vc [IsLocallyNoetherian (Sp k)] [RigidTheory]
    (σ : SBend (B.base c d) B c.versch d.fr) (x : X'.atPt s) (dx : D.Fixed x.val)
    (y : Y.atPt s) (a : Ink R) :
    n.tau ds (vc c U x) y a = Ink.dlog D (a - σ.val x y) := by
  rw [tau, p_vc, n.note_vc c d σ, SBend.tick_apply,
      dlog_sub, dlog_eq (σ.val x y), ← σ.at_local _ ds, still ds dx, motion ds, σ.right,
      pt_liftDual, ← Hom.pt_tan, cart_fr_tan, Tan.pt_zero, Biext.r_three, sub_zero]
  have L : σ.val (X'.liftDual _ x) (Y.liftDual _ y) =
      Ink.map (algebraMap R R[ε]) (σ.val x y) := σ.at_local ..
  rw [L, map_add, map_add, Ink.tick_constant]
  abel

end LieNote

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
