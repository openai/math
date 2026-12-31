module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Fire
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Thyme
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.ClosingSummons.Closing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.NickelSummons.Nickel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PrizeSummons.Prize
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.RadishSummons.Radish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hilt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.DrydockKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-!
# Wiring Hutch via agency
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Place Supply PIT Teller Wall
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t}
variable {Flt : Fleet B.rates p} {d : Deck U}
variable {z : Island l y} {Z : Finset ℕ} {α : Type}
variable {L : Legend l y Z α}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {μ : Mist l y t}

-- Platform bill defeq
set_option backward.isDefEq.lazyProjDelta false

variable [JacketKit] {c : t.DayRights s l y Flt}

omit [QLinear B.N] [JacketKit] in
private lemma tall {H} (h : x.Tall μ f d r H) (i) :
    x.W i ≤ (Cloud.normalize (H i)).val := by
  rw [Cloud.normalize_pos ((x.base.window i).property.trans_le (h.high.tall i))]
  exact h.high.tall i

private lemma width {D ι : Type} [AddCommGroup D] [Module ℚ D]
    {a : Arena x t s U f D ι} (run : Tale μ c a) (i) :
    x.W i ≤ (Cloud.normalize (a.H i)).val := by
  cases run with
  | thin => exact le_rfl
  | wide M pay k h => exact tall h.toTall i
  | paid M pay k h => exact tall h.toTall i

private lemma pale (h : x.Stay t f d r) (H : I → ℝ) :
    (h.bare c H).Pale :=
  ⟨rfl, rfl, rfl, fun _ hw => hw⟩

variable [ClosingSummons]

variable (sep : ∀ a, Display.Separable a t.pod) (σ : Snowman c μ)
include sep σ

private lemma bare (h : x.Stay t f d r) {H} (run : Tale μ c (h.bare c H)) :
    (h.bare c H).Closing (h.bare c H).beta f.cone :=
  ClosingSummons.bare sep σ h (width run) run

variable [Forge.DialLaw] [LatchKit] [DrydockKit] [NickelSummons] [PrizeSummons]

private lemma booth
    {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r} (h : k.Tower μ f r) (ρ : k.x.Reads) :
    (M.hutch k r (h.rawD s c.mood.charter) c.amber.valid ρ).Valid (f.light (dims S)) := by
  let a := h.stay.bare c k.H
  let e := pay.paid k h
  have x : Tale μ c a := .wide M pay k h
  have y : Tale μ c e := .paid M pay k h
  have n : a.Nickel a.beta := NickelSummons.nickel sep σ x.story
  have u : e.Nickel e.beta := NickelSummons.nickel sep σ y.story
  have paid := ClosingSummons.paid sep σ pay k h
  have bond : Q.FullBond (e.edict e.beta) Q.bill :=
    (PrizeSummons.powered sep σ pay k h).full paid.sound
  obtain ⟨w⟩ := ((DrydockKit.dock σ).paid pay).canopy k h ρ
  refine pay.fire k h (bare sep σ h.stay x) paid bond (LatchKit.latch sep σ)
    (fun i => a.harp (f.rays i)) ?_ (fun i => u.bright (f.sun_rays i)) ρ w
  have slow := tendsto_nat_floor_atTop.comp h.high.deep
  exact ⟨fun _ E _ => ⟨_, slow, fun _ _ _ => n.stock _ E _⟩,
    fun i => (n.bright (f.sun_rays i)).backs slow⟩

public theorem kiln [Hilt] [RadishSummons] [SealLaw] [CanvasLaw] [CastLaw] : Hearth c μ where
  bench h _ run ρ := ((bare sep σ h run).polished ρ).toProduction.valid.bench .direct
  strip h H G near far le peel _ := by
    apply scent h (bare sep σ h near) _ peel
    exact RadishSummons.radish sep σ near (pale h H) le (Hilt.passes σ far)
  booth := booth sep σ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
