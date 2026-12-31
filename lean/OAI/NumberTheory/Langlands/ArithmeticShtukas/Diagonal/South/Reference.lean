module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Plate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Reeds
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Match
public import OAI.NumberTheory.Langlands.FundamentalCurve.BandContact

/-! # Calibration at the reference -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
open ArithmeticIntersections FundamentalCurve Weather

variable [Wires.ExtensionKit.{0,0}]
variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]
variable {κ : Type} {M : PackOn (Slots.book κ) B.R.N} {L : T.Lock}
    {J : Type} [Finite J] {x y : J}
    (A : T.Atlas) [A.Valid] [A.Unit]
    {G H : Stock B.R.N.op (Slots.store κ)} [G.Sound]
    (g : Console M.op (L.prod J).op G)

abbrev chord {w : ℝ} (hw : 0 ≤ w) (x : J) (i : Box (1/50)) :=
  bare g (L.axis x (plate L A hw i))

omit [Wires.ExtensionKit] in
theorem gauge {w : ℝ} (hw : 0 ≤ w) (x : J) (i : Box (1/50)) (hi : i.mass ≤ w) :
    (len G.C).sb (chord A g hw x i) = i.mass :=
  (charge g _).trans (size L A hw x i hi)

variable [BandContactAPI] [HaveDiagLength]
    {g} {E : Cloud} {F : TFun B.R.N.op E.N} {W : Weather G H E F}
    (hr : TrueNorth x y g W) (ne : x ≠ y)
    {w : ℝ} (hw : 0 ≤ w)

include hr ne

omit [A.Unit] [G.Sound] [BandContactAPI] in
theorem band {d} (hd : 0 < d) (i j : Box (1/50)) :
    overlap g W d (L.axis x (plate L A hw i)) (L.axis y (plate L A hw j)) =
      A.bandLength y x hw i j d := by
  let R := T.diagRead y x 1 d
  have good : R.Good d := ((HaveDiagLength.diagLaws T ne).lines 1).good d
  rw [← trace_overlap, hr hd, hr hd]
  change rk (⊤ : R.pred _) - rk (
    R.sp ((L.prodSub J).incl (L.axis x (plate L A hw i))) ⊔
    R.sp ((L.prodSub J).incl (L.axis y (plate L A hw j)))) = _
  rw [← good.sp_top, good.rk_sp, unlock, unlock]
  rfl

theorem reference {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    {i j : Box (1/50)} (t : Pitch i j a ε) (fit : i.mass+j.mass < w) :
    W.Caliber (chord A g hw x i) (chord A g hw y j) a b ε := by
  have size' := gauge A g hw x i (by linarith [j.mass_pos])
  have contact := BandContactAPI.bandContact A ne hw t.band fit
  apply caliber _ _ _ _ hb
  · apply cross
    rw [band A hr ne hw ha, contact.short ha.le t.short.le, A.mult, one_mul]
    unfold overlap
    rw [inf_idem, W.size, Stock.Sound.unit, div_one, max_eq_left ha.le]
    exact (congrArg (· * a) size').trans (mul_comm ..) |>.symm
  · rw [band A hr ne hw hb]
    have u := contact.upper b
    rw [A.mult, one_mul] at u
    change _ ≤ (a+ε) * (len G.C).sb (chord A g hw x i)
    rw [size']
    exact u.trans t.moment

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
