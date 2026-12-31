module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twilight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Recast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Amber.Repaid
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Measure
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# ReHousing dues
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)

open Supply
variable [VelocityKit.{0}]
variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)

variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
  (A : Badges) (z : I → Badge → ℕ)
variable (e : I → ℝ) (pos : ∀ i, 0 < e i)

/-- D wages. -/
abbrev change (g : Foundry B S) (p : t.Pot x A z) :=
  t.coins x g z A e pos (t.submit x A z p)

namespace Amber

open CategoryTheory.Langlands

variable {t U f x A z e}
variable (h : t.Amber l y) (mood : m.toPodium.Charter s)
    (fair : FairDays U f x) (r : Tender.Rate U f A z)


include h mood fair r

theorem unique_change {p q : t.Pot x A z} (hp : t.Passes U x A z p) (hq : t.Passes U x A z q) :
    Tendsto (fun i =>
      dist (t.change x A z e pos g p i) (t.change x A z e pos g q i) /
      (e i * dues x z A B i)) U.f (𝓝 0) := by
  have a := (h.passes fair r _).mp hp
  have b := (h.passes fair r _).mp hq
  have earn := Ordinary.Valid.tendsto_rdist a b (h.calendar fair r).sky.paid.lower
    (.of_forall (t.cap x z A).unit_pos)
  refine squeeze_zero (fun i => div_nonneg dist_nonneg
    (mul_nonneg (pos i).le (Terrain.bounty_pos ..).le)) (fun i => ?_) earn
  let d := t.here (x i)
  let T := (x i).1.base

  have di := d.dist_coin_div (t.hereBack _) (t.charter _ mood).tuned T (z i) A
    ((p i).property _ (pos i)) ((q i).property _ (pos i))
  refine le_trans di.le ?_
  rw [← div_div, Shed.cap_unit]
  exact div_le_div_of_nonneg_right
    (le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_rdist_genRed (p i).val (q i).val)
      ((eventually_ge_atTop (e i)).mono fun _ le => mono_rdist_genRed _ _ le))
    (Terrain.unit_pos ..).le


theorem recast_change {b : I → Cabin} (j : ∀ i, (b i).Reindex (x i).2)
    {p : t.Pot x A z} {q : t.Pot (rehouseAll x b) A z}
    (hp : t.Passes U x A z p) (hq : t.Passes U (rehouseAll x b) A z q) :
    Tendsto (fun i =>
      dist ((t.recast (x i) (j i)).sub (t.change x A z e pos g p i))
        (t.change (rehouseAll x b) A z e pos g q i) /
      (e i * dues x z A B i)) U.f (𝓝 0) :=
  (unique_change pos h mood (x := rehouseAll x b) fair r (replays j h fair r p hp) hq).congr
    (fun i => congrArg (· / (e i * dues x z A B i)) (congrArg (dist · _)
      (t.rehouse_coin h.valid (x i) (j i) (pos i) g _ (p i)).symm))

end Amber
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

