module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.JointAPI.Joint
public import OAI.NumberTheory.Langlands.Keep
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Issuance

/-!
# Sharing the solution with a second arena

Overlay on the first arena a paid one up at G. Use the same issuance
request at G for both. Thanks to the second loss test (`Issuance`),
we can trigger in both arenas, and thus issue simultaneously using the
common supplier (`JointAPI/Joint`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT

set_option autoImplicit false

private theorem demand_more
    {I D ι : Type} [Zero D] {M : Machine I} {e : Edict M D ι}
    {P Q : Dew M} (poll : Pollinates e P) (sub : ∀ m Y v, Q m Y v → P m Y v) :
    Pollinates e Q :=
  fun x Y m g tends h =>
    poll x Y m g tends (h.mono fun _ h => ⟨h.1, sub _ _ _ h.2⟩)

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend] [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι D' ι' : Type} {G : I → ℝ}

/-- Fields to change when overlaying a paid arena at G. -/
public structure Overlay (a : Arena x t s U f D ι) (G : I → ℝ) (D' ι' : Type) where
  vase : (Rise.Season.paid G : x.Season).Vase s a.r U f D' ι'
  seen : Bool → x.Pages m → Prop
  raw {e n} : seen e n → x.RawEp s a.hp a.r n
  glass {e n} : seen e n → (Rise.Season.paid G : x.Season).Glass s a.hp n U f D' ι'

namespace Overlay

variable {a : Arena x t s U f D ι}
variable (b : a.Overlay G D' ι')

/-- Second arena. -/
@[expose] public def paid : Arena x t s U f D' ι' :=
  { a with
    j := .paid G
    H := G
    vase := b.vase
    seen := b.seen
    raw := b.raw
    glass := b.glass }

private theorem wide : b.paid.Wider G := fun _ => le_rfl

-- Send query to second arena unchanged, even the head map (coat common).
private def resend (q : a.Trigger G) : b.paid.Trigger G :=
  ⟨q.Y, q.m, q.z, q.r, q.E, q.h, q.cut⟩

private theorem lit (w : a.Wider G) (q : a.Trigger G) (h : q.Lit w)
    (second : q.WideSpec) : (b.resend q).Lit b.wide :=
  -- Fits looks at glove ink (width G), not sleeve ink.
  ⟨h.bank, h.dyed, h.fits, second⟩

private abbrev both : a.Blossom :=
  fun marker Y v => a.pollen marker Y v ∧ b.paid.pollen marker Y v

-- Request both arenas' pollen on a single pulse, using identical
-- issuance inputs (annual desk, width, target cut and support region).
private theorem booster {supply : CommonIssuer m}
    (first : supply.Works a G) (second : supply.Works b.paid G) :
    Booster a.old.st (a.rd.guard a.v G) b.both := by
  intro r bank
  refine ⟨supply.boost a G r, ?_⟩
  intro z Y marker bud
  obtain ⟨p, ok⟩ := first.booster r bank z Y marker bud
  exact ⟨⟨p, (second.booster r bank z Y marker bud).1⟩, ok⟩

variable [VelocityKit.{0}] [OpenWater] [HarborCore] [AddCommGroup D]

private theorem sprinkles
    (w : a.Wider G) (ma : a.Manor) (pass : a.Passes G)
    {supply : CommonIssuer m} (first : supply.Works a G) (second : supply.Works b.paid G) :
    a.Sprinkles G b.both := by
  apply ma.promises_two_levels w pass
  intro q low high
  obtain ⟨clear, p⟩ := first.solenoid w q low
  exact ⟨supply.column q, clear, p, (second.solenoid b.wide _ (b.lit w q low high)).2⟩

/-- Solve in the bare arena at guard upgrade G. Using a joint pollen,
earn an additional melon credential in the overlaid paid arena. -/
public theorem share [AddCommGroup D'] (api : JointAPI x t s U)
    (mat : Gyro.Material t) {β : a.Ballot} {β' : b.paid.Ballot}
    (pale : a.Pale) (le : ∀ i, Cloud.normalize (a.H i) ≤ Cloud.normalize (G i))
    (ma : a.Manor) (pass : a.Passes G) (tent : a.vase.Tent a.rd a.v a.H β)
    (poll : Pollinates (a.edict β) a.pollen)
    (mb : b.paid.Manor) (pass' : b.paid.Passes G)
    (poll' : Pollinates (b.paid.edict β') b.paid.pollen) :
    ∃ T : Turnip a.engine,
      (∀ peel, T.Strong a.hedge (a.rd.guard a.v G) peel) ∧
      T.Juicy (b.paid.edict β') ∧
      ∀ {z z'} (h k : Shoot a.engine z z'), T.agrees h k →
        ∀ᶠ i in U.f, (a.office.lamp i).eye.map (h.val i).arr =
          (a.office.lamp i).eye.map (k.val i).arr := by
  have w : a.Wider G := fun i => le_trans (ma.paper i) (le i)
  obtain ⟨supply, works⟩ := api.common
  have first := works a mat ma.key.aboard ma.key.floor w pass
  have second := works b.paid mat mb.key.aboard mb.key.floor b.wide pass'

  exact api.joint a pale ma.key.aboard (ma.basic β)
    ma.year.scenery.regionSeed tent.verifies (tent.validates _).toAdmits le
    (b.sprinkles w ma pass first second) (b.booster first second)
    (demand_more poll (fun _ _ _ => And.left))
    (b.paid.edict β') rfl ⟨.of_forall fun _ _ _ _ _ => id⟩
    (demand_more poll' (fun _ _ _ => And.right))

end Overlay

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
