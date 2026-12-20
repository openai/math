module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Studio
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MoviePlay
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.ActionLength

/-!
# Movie studio gives the PP grid condition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

variable {M : Meter W} [Monoid M.S.Lane]

omit [W.Coords] in
abbrev Meter.braid (M : Meter W) [Monoid M.S.Lane] (b : Braid M.S) : Braid M.Q :=
  prodBraid (wallBraid M.g) b

variable {b : Braid M.S} {d : State W P E}

local notation "a₀" => W.ract P

theorem play_mul (str : b.Strict M.coeff) (l y : M.Q.Lane) :
    (d.play M).ob (l*y) =
      (d.atWidth M (Lane.dev y.1)).ob l ⋆[a₀] M.coeff.ob y.2 := by
  change d.ob (Lane.stack l.1 (Lane.dev y.1)) ⋆[a₀] M.coeff.ob (l.2 * y.2) = _
  rw [str.mul, ← (a₀).assoc_ob]
  rfl

theorem play_right (str : b.Strict M.coeff) {l l'} (e : M.Q.Edge l l') (y : M.Q.Lane) :
    (d.play M).arr ((M.braid b).right e y) =
      (d.atWidth M (Lane.dev y.1)).arr e ⋆[a₀] (M.coeff.ob y.2).id := by
  change d.arrow (Lane.Edge.atom e.1) (Lane.stack l.1 (Lane.dev y.1)) ⋆[a₀]
    M.coeff.arr (b.right e.2 y.2) = _
  rw [str.right, ← (a₀).assoc_arr]
  rfl

theorem play_left (str : b.Strict M.coeff) (l) {y y'} (g : M.Q.Edge y y') :
    (d.play M).arr ((M.braid b).left l g) =
      d.atStep M (Lane.Edge.atom g.1) (Lane.dev y.1) l ⋆[a₀] M.coeff.arr g.2 := by
  change d.arrow ((Lane.Edge.atom g.1).push (Lane.arity l.1).up)
    (Lane.stack l.1 (Lane.dev y.1)) ⋆[a₀] M.coeff.arr (b.left l.2 g.2) = _
  rw [str.left, ← (a₀).assoc_arr]
  rfl

theorem HasStudio.grid {C : Sheet} [C.Length] {r : Rep M.Q C}
    (hs : HasStudio d r) (str : b.Strict M.coeff) :
    (M.braid b).Grid (d.play M) r := by
  obtain ⟨k,hk⟩ := hs.1
  obtain ⟨_,x,hx,cost⟩ := hs.2 k hk
  refine ⟨k.output M, inferInstance, inferInstance,
    (fun g => (x.play_nat M g).trans), ?_, ?_, ?_, ?_⟩
  · intro l y
    rw [play_mul str, ← (hk (Lane.valid y.1)).rep]
    rfl
  · intro l l' e y
    rw [play_right str, ← (hk (Lane.valid y.1)).rep]
    rfl
  · intro l y y' g
    rw [play_left str, ← hx.step (Lane.Edge.valid g.1) (Lane.valid y.1)]
    rfl
  · intro S t
    exact congrFun (cost S).cost (CashIdx.pp t)

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
