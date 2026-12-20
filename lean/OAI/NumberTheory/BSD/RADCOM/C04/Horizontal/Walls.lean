module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Standard
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Wall
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge

/-!
# Horizontal wall systems

Walls need not be primitive. Works at the generic point and at good reductions.
If only using the action on positive definite widths, no need for the
extension by zero; one can just write `W.act` applied to `LitMult.wall`.

The monomorphism results follow from wall theory.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet LitMult

structure QMat.HorizontalRay (v : QRow ℕ) (a : Color) (s : Finset ℕ) : Prop where
  integral : v.Integral True (fun _ => a) color
  cols : v.Cols s
  ne : v ≠ 0

def WallDom.horizontal (a : Color) (s : Finset ℕ) : WallDom where
  Valid A := A.Width s
  Ray v := v.HorizontalRay a s
  Scalar := RatReal

def Wall.multiplier (E : Curve) (a : Color) (p : Wall (a.curve E).dyadic) : LitMult E :=
  wall E a p.v p.j (Classical.epsilon fun t : ℚ => (t : ℝ) = p.t)

lemma Wall.multiplier_mk (E : Curve) (a : Color) (v : QRow ℕ)
    (j : (a.curve E).dyadic) (r : ℚ) :
    Wall.multiplier E a ⟨v, j, r⟩ = wall E a v j r := by
  suffices Classical.epsilon (fun t : ℚ => (t : ℝ) = (r : ℝ)) = r from
    congrArg (wall E a v j) this
  exact Rat.cast_injective (Classical.epsilon_spec
    (show ∃ t : ℚ, (t : ℝ) = (r : ℝ) from ⟨r, rfl⟩))

namespace WallRep

variable {C : Sheet} {J : Type} (s : Finset ℕ) (X : HMat ℕ → C.Ob)
    (d : Wall J → HMat ℕ → C.Arr)

open Classical in
/-- Use on PD widths, zero otherwise. -/
def fromPD : WallRep C J :=
  let Y := fun A : HMat ℕ => if A.PD s then X A else 0
  { X := Y
    d := fun p A => if A.PD s then d p A else (Y A).zero (Y (A+p.wt)) }

lemma fromPD_X {A} (h : HMat.PD A s) : (fromPD s X d).X A = X A := by
  simp [fromPD, h]

lemma fromPD_d (p) {A} (h : HMat.PD A s) : (fromPD s X d).d p A = d p A := by
  simp [fromPD, h]

end WallRep

namespace Coh

section

variable (W : Coh) [W.Coords] (E : Curve) (a : Color) (s : Finset ℕ)

def hwalls : WallRep W.G (a.curve E).dyadic :=
  .fromPD s (fun A => W.η.ob (W.horiz E A))
    (fun p A => W.act E A (A+p.wt) (p.multiplier E a))

lemma hwalls_X {A} (h : HMat.PD A s) :
    (W.hwalls E a s).X A = W.η.ob (W.horiz E A) :=
  WallRep.fromPD_X _ _ _ h

lemma hwalls_d (p) {A} (h : HMat.PD A s) :
    (W.hwalls E a s).d p A = W.act E A (A+p.wt) (p.multiplier E a) :=
  WallRep.fromPD_d _ _ _ _ h

variable (q : Nat.Primes) (b : ℝ)

def hwallsAt : WallRep W.C (a.curve E).dyadic :=
  .fromPD s (fun A => (W.place q).red b (W.horiz E A))
    (fun p A => W.actAt E q b A (A+p.wt) (p.multiplier E a))

lemma hwallsAt_X {A} (h : HMat.PD A s) :
    (W.hwallsAt E a s q b).X A = (W.place q).red b (W.horiz E A) :=
  WallRep.fromPD_X _ _ _ h

lemma hwallsAt_d (p) {A} (h : HMat.PD A s) :
    (W.hwallsAt E a s q b).d p A = W.actAt E q b A (A+p.wt) (p.multiplier E a) :=
  WallRep.fromPD_d _ _ _ _ h

end

class HWallsAPI : Prop where
  hwalls_det (W : Coh) [W.Coords] (E : Curve) (a s) :
    (W.hwalls E a s).IsDet (.horizontal a s) (Length.loc W.G) s 1
  hwallsAt_det (W : Coh) [W.Coords] (E : Curve) (a s) {q b} :
    E.Good q → 0 ≤ b →
    (W.hwallsAt E a s q b).IsDet (.horizontal a s) W.charge.loc s b
  act_wall_mono (W : Coh) [W.Coords] (E : Curve) {a : Color} {s A}
      {v : QRow ℕ} {j} {r : ℚ} :
    HMat.PD A s → v.HorizontalRay a s → j ∈ (a.curve E).dyadic → 0 ≤ r →
    (W.act E A (A + r • v.sq) (wall E a v j r)).Mono
  actAt_wall_mono (W : Coh) [W.Coords] (E : Curve) {a : Color} {s A}
      {v : QRow ℕ} {j} {r : ℚ} {q b} :
    E.Good q → 0 ≤ b →
    HMat.PD A s → v.HorizontalRay a s → j ∈ (a.curve E).dyadic → 0 ≤ r →
    (W.actAt E q b A (A + r • v.sq) (wall E a v j r)).Mono
  spec_act_wall_im (W : Coh) [W.Coords] (E : Curve) {a : Color} {s A}
      {v : QRow ℕ} {j} {r : ℚ} {q b} :
    E.Good q → 0 ≤ b →
    HMat.PD A s → v.HorizontalRay a s → j ∈ (a.curve E).dyadic → 0 ≤ r →
    (W.place q).spec b (W.horiz E (A + r • v.sq)) (W.act E A (A + r • v.sq) (wall E a v j r)).im =
      (W.actAt E q b A (A + r • v.sq) (wall E a v j r)).im

export HWallsAPI (hwalls_det hwallsAt_det act_wall_mono actAt_wall_mono spec_act_wall_im)

end Coh
end OAI.NumberTheory.BSD.RADCOM
