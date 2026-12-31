module

public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Crimson
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MittenRibbon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Cast

/-!
# Price agreement by matching offers in paid years
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac
open Wall Custodian Teller Mitten

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I}
    {x : Rise l y I} {m : Actual B p} {t : Timbral m}
    [QLinear B.N] {g : Foundry B S} {s : g.Shop}
    {f : Face} {D ι : Type}
    {Flt : Fleet B.rates p}
    {μ : Mist l y t}
    {c : t.DayRights s l y Flt} {a : Arena x t s U f D ι}
    [AddCommGroup D] [Module ℚ D]
variable [JacketKit]


open scoped _root_.Topology

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend]
  [GenericKit] [VelocityKit] [JacketKit] in
private theorem melts {s : Station I} {factor : I → ℝ} {m : I → Marker}
    {L : I → Type} [∀ i, Lattice (L i)] [∀ i, Ranked (L i)]
    (A B : ∀ i, L i)
    (pos : ∀ i, 0 < factor i)
    (h : Tendsto (fun i => factor i * rdist (A i) (B i) / s.unit m i) s.U.f (𝓝 0)) :
    s.Melts factor m A B := by
  have le (X Y : ∀ i, L i) (i : I) := gap_le_rdist (X i) (Y i)
  constructor
  · refine squeeze_zero (fun i => div_nonneg (mul_nonneg (pos i).le (gap_nonneg ..))
      (Scale.unit_pos ..).le) ?_ h
    exact fun i => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le _ _ _) (pos i).le)
      (Scale.unit_pos ..).le
  · refine squeeze_zero (fun i => div_nonneg (mul_nonneg (pos i).le (gap_nonneg ..))
      (Scale.unit_pos ..).le) ?_ h
    exact fun i => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le B A i).trans_eq (rdist_comm ..)) (pos i).le) (Scale.unit_pos ..).le


theorem Story.prices [Dust.ChartKit] [Period.TillKit] [PrintingKit]
    (h : Story μ c a) (frost : a.Permafrost) (k : a.Trail) : k.Colors := by
  have g := h.ground
  cases h with
  | bare w H le =>
    intro A m z d h _ _ b
    cases b
    · exact (frost.frost k).hi h.subzero
    have o : (w.bare c H).office.duo.cut d true = ⊥ := by
      funext i x
      exact Mor.zero_push _ _
    have p : k.office.duo.cut d true = ⊥ := by
      funext i x
      exact Mor.zero_push _ _
    rw [o, p]
    exact (frost.frost k).lo h.subzero
  | paid M pays k₀ w =>
    intro A m z d h _ live b
    apply melts _ _ k₀.paid.pos
    exact Maze.Ribbon.fades k b live h (g.ordinary k h) (g.unit_mark k h.toMark)


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
