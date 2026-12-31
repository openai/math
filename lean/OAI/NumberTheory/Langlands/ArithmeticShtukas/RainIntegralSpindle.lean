module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.RainIntegralTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mean
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.RainIntegralCore
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ArcCenter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shuttles

/-!
# Reading after a tear

Applies the cyclic matrix-coefficient calculation to the measurement
of Y on an observation coin.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
namespace ArithmeticShtukas

open LatticeModifications MarkCH Cyclic
open scoped Flume Shuttles

/-- Inputs: unit dye is neutral; marked vacuum reads unramified weights. -/
class Rain.CRC [Flume] [Shuttles] : Prop where
  imprint_one {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {S : FieldSetup F}
    (l : S.Scope p) {w : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step S.n S.Emb)} (a : Mosaic w) :
    a.imprint p.val l.ground.k 1 = a.create p.val l.ground.k
  echo_std {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {S : FieldSetup F}
    (l : S.Scope p) :
    let ρ := (l.setting Unit).wtRep
    ∀ w ∈ ear ρ, echo ρ (std ρ w) = w

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
    (g : Config F) (l : g.setup.Scope p)
    [Flume] [Shuttles]

private lemma tear_shift
    {u v : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step g.n g.setup.Emb)}
    {a : Mosaic u} {b : Mosaic v} (e : u = v) (h : HEq b a)
    (x : MarkCH (l.setting Unit).wtRep u) :
    act _ (Corr.transpose (b.create p.val l.ground.k)) (transfer _ e x) =
      act _ (Corr.transpose (a.create p.val l.ground.k)) x := by
  subst e
  rw [eq_of_heq h]
  rfl

variable [Rain.CRC] [HaveLocale]

theorem Config.spindle
    {B : Basic F g.n g.b} {roots : g.setup.Emb → Fin g.n → ℂˣ}
    (t : TurnStates g.d roots (markedTurns (l.setting Unit).wtRep))
    (win : Successful g.setup.hn _ (l.weightsUnit (B.weight l)) t)
    (z : t.orbit.V)
    (hb : (l.setting Unit).Balanced (l.trace Unit))
    (s : g.setup.FanMap) :
    (l.trace Unit).mean hb (s.coin l)
      (echo (l.setting Unit).wtRep
        (act _ (Corr.transpose ((g.arcCenter l).a.imprint p.val l.ground.k 1))
          (g.turnClass l t z))) =
    (g.rainFactor * t.orbit.row z) * s.sample B.Φ := by
  let := (l.setting Unit).action
  have mem : l.weightsUnit (B.weight l) ∈ ear (l.setting Unit).wtRep := by
    intro j hj
    exact (l.weightsUnit_rep (fun _ => j) _).symm.trans
      (congrArg _ (B.fixed_weight l j hj))
  rw [Rain.CRC.imprint_one l, turnClass,
    tear_shift g l (g.sash_word l) (b := (g.arcCenter l).a) (g.sashMosaic_eq l),
    win.tear, map_smul, Rain.CRC.echo_std l _ mem, map_smul, l.mean_weightsUnit]
  rfl

end ArithmeticShtukas

end OAI.NumberTheory.Langlands
