module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Spot.Spotlight

/-!
# Shortcut expressions for the slot dictionary
at the actual knob of any issuer.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Spot

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications

open ArithmeticIntersections Arith Low Couture Place WireSys
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {W : Palace S} {p : Nat.Primes} {e : (W.B.prime p).Eval}
    (r : W.origin p e)

attribute [local instance] Podium.minusQ Vestibule.center
open scoped WindowOp

variable (b : (W.venue p e).R.Back) (V : r.D.Burst) (j : LampHouse.Route V r.l)
  (t : Issuer (W.venue p e)) (d : Width)
variable {X : W.bg.N}

/-- The whole shine slot action (in positive coordinates).
Here `u` runs over *all* inputs since negative intermediate predicates
are opposite positive (width-door) predicates by definition. -/
theorem gateway (i)
    (u : ((W.venue p e).R.door.sub d.property).sys.pred ((W.venue p e).emb (W.M0.bat i ⊗ₒ X))) :
    (t.shine (W.knobAll p e) d).amp.close i (X := X.op) u =
      let q := (Low.port (W.venue p e).R.F d.property).sys.map
        (Amplifier.adapter j.move i X).inv u.val
      ((film r b V).amp d).close (X := (W.venue p e).wire X.op) (j.slot i) q.op := by
  let L := house r.D r.fit (W.brightAll p e).full b
  refine (congrArg (fun k => (t.shine k d).amp.close i (X := X.op) u) r.knob.symm).trans ?_
  refine ((entrance r b V j t d).closes i (X := X.op) u).trans ?_
  refine congrArg (((film r b V).amp d).close (j.slot i)) ?_
  exact (congrArg _ (L.plate_open d u)).trans (L.plate_adapt V j d i u.val)

/-- Thus on every positive entering slot cut: reduce and display. -/
theorem gateway_read (i) (x : t.sys.pred (W.M0.bat i ⊗ₒ X)) :
    let z := t.shine (W.knobAll p e) d
    let a := genRed d (t.bullet.onto _ x)
    let q := (Low.port (W.venue p e).R.F d.property).sys.map (Amplifier.adapter j.move i X).inv a
    z.amp.close i (X := X.op) (z.step.sp (t.sys.toOp _ x)) =
      ((film r b V).amp d).close (X := (W.venue p e).wire X.op) (j.slot i) q.op :=
  gateway r b V j t d i ((t.pass d.property).sp x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Spot
