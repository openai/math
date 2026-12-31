module

public import OAI.NumberTheory.Langlands.Dome
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard

/-!
# Stillness at the root
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

open scoped _root_.Topology
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Vista

namespace Arena.Trail

variable {a : Arena x t s U f D ι}
variable (c : a.Trail) (Y : I → PIT.Grade)
variable (u : I → {x : ℝ // 0 < x})

abbrev iris := x.pose a.v c.policy
abbrev bandD (i) := (c.twins i).fleet.rootHiD (a.j.level i) (Y i)
abbrev bandA (i) := (c.twins i).fleet.rootHiA (a.j.level i) (Y i)

lemma bandD_rime (i) :
    c.bandD Y i = a.rd.rime Y c.iris i (a.j.level i) :=
  let q := (c.twins i).fleet
  congrArg (q.markD (a.j.level i) (Y i))
    (q.CD.cameo_pull (q.D.eye _).eval _ _)

theorem still
    (l : Tendsto (fun i => a.j.factor i * gap (c.bandD Y i) (c.bandA Y i) / (u i))
      U.f (𝓝 0))
    (r : Tendsto (fun i => a.j.factor i * gap (c.bandA Y i) (c.bandD Y i) / (u i))
      U.f (𝓝 0)) :
    a.rd.Still Y c.iris a.j U u := by
  apply a.rd.still
  rw [Depot.ceiling_eq]
  let n := (c.iris.dome a.j U).den u
  let X := High.air (forward c.iris.rawF (a.rd.watchtower Y).wall) n
  have e : n.plan.sub X ((a.rd.watchtower Y).wetTop c.iris.ray a.j.level) =
      n.plan.sub X (c.bandA Y) := by
    refine (n.plan.sub_congr X (t := c.bandD Y) ?_).trans (le_antisymm ?_ ?_)
    · intro i
      exact (a.rd.wetTop_eq Y c.iris _ i).trans (c.bandD_rime Y i).symm
    · apply (n.sub_le_iff ..).mpr
      exact l.congr fun i =>
        (div_mul_eq_mul_div (a.j.factor i) _ (gap (c.bandD Y i) (c.bandA Y i))).symm
    · apply (n.sub_le_iff ..).mpr
      exact r.congr fun i =>
        (div_mul_eq_mul_div (a.j.factor i) _ (gap (c.bandA Y i) (c.bandD Y i))).symm
  change Shelter (n.plan.sub X _)
  rw [e]
  exact shelter_era n.plan X (c.bandA Y) fun i =>
    (c.twins i).fleet.shelter_rootHiA (a.j.level i) (Y i)

end Arena.Trail

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
