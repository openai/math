module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.House
public import OAI.NumberTheory.Langlands.Enclosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent

/-!
# The actual Arena credential

On any Palace, given an origin at a venue and a back there
(spelled hypotheses; both available under Excellent):

* `route` from the origin's held label.
* On **any** such exhibition (burst+route) and silently
  for every issuer including on the Poster: `entry`.
  Physical slot entry on precisely that exhibition;
  width and generic frame.
* `full`, `poster`: at the actual horizontal poster,
  **all** FG cuts go to physical slot readings.

See `LampHouse.inlet` and `Inlet.leg`: asserts entering
global Year amplifier compatibility (lower-level frames theorem).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Spot

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications

open ArithmeticIntersections Arith Low Couture Place
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {W : Palace S} {p : Nat.Primes} {e : (W.B.prime p).Eval}
    (r : W.origin p e)

attribute [local instance] Podium.minusQ Vestibule.center
open scoped WindowOp

theorem route : ∃ V, Nonempty (LampHouse.Route V r.l) := by
  obtain ⟨V, π, t, pull⟩ := r.relabel (fun _ x => x.Exhibits) r.landed.exhibits
  exact ⟨V, ⟨π,t,pull _⟩⟩

variable (b : (W.venue p e).R.Back) (V : r.D.Burst)

abbrev film :=
  House.showFilm r.D r.fit (W.brightAll p e).full b V

include r in
theorem viewer_complete (d : Width) :
    LengthComplete ((W.venue p e).armor.socket d).H.C := by
  have : LengthComplete (W.venue p e).A.op.C := ⟨r.landed.complete.complete.op⟩
  exact (W.venue p e).A.op.viewerComplete d

variable (j : LampHouse.Route V r.l)

abbrev entrance (t : Issuer (W.venue p e)) (d : Width) :
    Inlet ((film r b V).glass d) (t.shine (r.l.knob r.fit) d) :=
  let f : (W.venue p e).R.Full := (W.brightAll p e).full
  (house r.D r.fit f b).inlet V j r.fit f t d

theorem entry (t : Issuer (W.venue p e)) (d : Width) :
    ∃ i : Inlet ((film r b V).glass d) (t.shine (W.knobAll p e) d),
      HEq i (entrance r b V j t d) ∧
      ∀ {X} (q : t.sys.pred X),
      i.reads.sp (t.sys.toOp X q) = (genRed d (t.bullet.onto X q)).op := by
  rw [← congrArg (fun k => t.shine k d) r.knob]
  let L := house r.D r.fit (W.brightAll p e).full b
  exact ⟨L.inlet V j r.fit (W.brightAll p e).full t d, HEq.rfl, fun _ => L.reads_toOp ..⟩

theorem full (d : Width) :
    ∃ i : Inlet ((film r b V).glass d) ((W.windowIssuer p e).shine (W.knobAll p e) d),
      HEq i (entrance r b V j (W.windowIssuer p e) d) ∧
      ∀ {X} (q : (W.windowIssuer p e).sys.pred X),
      i.reads.sp ((W.windowIssuer p e).sys.toOp X q) = (genRed d q).op :=
  entry r b V j _ d

theorem poster (w : ℝ) :
    ∃ i : Inlet ((film r b V).glass (Cloud.normalize w)) (W.poster p e w).shine,
      HEq i (entrance r b V j (W.windowIssuer p e) (Cloud.normalize w)) ∧
      ∀ {X} (q : (W.act p e).outpost.sys.pred X),
      i.reads.sp ((W.act p e).outpost.sys.toOp X q) =
        (genRed (Cloud.normalize w) q).op :=
  full r b V j _

/-- Explicit availability at excellent stations. -/
theorem venue [VelocityKit.{0}] (W : Palace S) [W.Excellent] (p e) :
    Nonempty (W.origin p e) ∧ (W.venue p e).R.Back :=
  ⟨⟨W.root p e⟩, (W.fit p e).back⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Spot
