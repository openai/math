module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Test
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Division
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.JointAPI.Joint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenSummons.Agen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.SponsorSummons.Sponsor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hilt
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.JointIssuance

/-!
# Activate the horizontal solver across two towers

Two credentials for one strategy for clearing horizontal arrows. Clear on
a bare companion; use resulting equations in low paid tests. But also earn
unit readings of denominators (from this same strategy) even in high paid
tests.

Compare activation for one arena in `RadishClose`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT

set_option autoImplicit false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
variable [AgenSummons] [SponsorSummons] [Hilt] [OpenWater] [HarborCore] [DivisionKit] [Dendrite]

/-- Core solver with pollination as external input for arena stories. -/
public theorem twinSolverCore
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes} {ℓ : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {m : Actual B p} {t : Timbral m}
    [QLinear B.N] {g : Foundry B S} {s : g.Shop} {f : Face}
    {Flt : Fleet B.rates p} {c : t.DayRights s ℓ y Flt} {μ : Mist ℓ y t}
    {z : Island ℓ y} {R : Wall.Roster} {shape : Wall.Shape R} {Q : Wall.Counter shape f}
    {Z : Finset ℕ} {τ : Type} {L : Legend ℓ y Z τ}
    {M : Maze t c.mood z L Q}
    (sep : ∀ z, Display.Separable z t.pod)
    (σ : Snowman c μ)
    (pay : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r : k.x.Forms t} {K : I → ℝ}
    (hi : k.Tower μ f r)
    (lo : Maze.Floor.Tower {k with H := K} μ f r)
    (n : Drains k.H K) (u : k.x.Reads)
    (api : Arena.JointAPI k.x t s U)
    (poll : ∀ {D ι} [AddCommGroup D] [Module ℚ D] {a : Arena k.x t s U f D ι},
      Story μ c a → Pollinates (a.edict a.beta) a.pollen) :
    let h := pay.paid k hi
    let l := pay.paid _ lo
    let high := h.bill h.beta u
    let low := l.bill l.beta u
    high.Setup → low.Setup → ∃ T, TwinTest high low T := by
  intro h l high low up dn
  -- Main solving arena: bare companion of the low tower.
  let a := lo.stay.bare c K
  have ra : Story μ c a := (Tale.wide M pay _ lo).story
  have pale : a.Pale := ⟨rfl, rfl, rfl, fun _ => id⟩
  have ma := AgenSummons.manor ra
  have ta := (SponsorSummons.sponsor sep σ ra).tent
  -- Pass to high width while in that bare arena, via the other bare
  -- companion (at high guard width; guard not used in Passes).
  have pass' := Hilt.passes σ (Tale.wide M pay k hi)
  have pass : a.Passes k.H := pass'
  -- Share solution with high paid arena via overlay.
  have rh : Tale μ c h := .paid M pay k hi
  have mh := AgenSummons.manor rh.story
  have passh := Hilt.passes σ rh
  let overlay : a.Overlay k.H Q.Yaw Q.ι := ⟨h.vase, h.seen, h.raw, h.glass⟩
  have material : Gyro.Material t := ⟨sep, c.mood.rent.supply⟩
  obtain ⟨T, strong, juicy, bare_res⟩ :=
    overlay.share api material (β := a.beta) (β' := h.beta)
      pale n ma pass ta (poll ra) mh passh (poll rh.story)

  -- Bare equations work on low; unit qualifications already on high.
  have rl : Story μ c l := .paid M pay _ lo
  have ml := AgenSummons.manor rl
  have th := (SponsorSummons.sponsor sep σ rh.story).tent
  have verified := th.verifies _ (h.vase.crew_watch h.rd h.v u)
  exact ⟨T, {
    strong := strong
    permits g := api.permits (e := high.edict) juicy h.office.mask (h.rd.good h.v h.H U) g
    unit f := Dendrite.horizontal (B := high) f up (mh.basic _) verified juicy
    agrees f g eq := DivisionKit.blur ml l.beta u dn f g (bare_res _ _ eq)
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
