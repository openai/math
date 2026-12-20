module

public import OAI.NumberTheory.EllipticRank.ScaleEj
public import OAI.NumberTheory.EllipticRank.Scale
public import OAI.NumberTheory.RankCircuits.Square.Station

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq

/-- Raw views. -/
inductive View
| mid
| high
deriving DecidableEq

@[trop_unfold] abbrev View.level : View → Scale
  | .mid => EjS 17
  | .high => EjS 50

theorem View.range (v) : EjS 17 ≤ View.level v ∧ View.level v ≤ EjS 50 := by
  cases v <;> trop

namespace StageSize

@[trop_unfold] abbrev U := QS 200000000
@[trop_unfold] abbrev R := QS 300000000
@[trop_unfold] abbrev H := QS 400000000
@[trop_unfold] abbrev floorG := SlackS 600000000
@[trop_unfold] abbrev ceilG := EjS 54

/-- Number of nominal unit-width rolls of tape (see `Pitch.offset` for actual width). -/
@[trop_unfold] abbrev rolls := QN 500000000

end StageSize

open StageSize

/-- Underlying arithmetic data (also extractable from a hyper-Scenery). -/
structure StageData where
  k : NF
  kit : k.kits
  K0 : ℝˢ
  n : ℕˢ
  bar : ℝˢ
  L : Obj.{0}
  primes : HFinset hPrimes
  q : HPrime
  [fin : HFinite L]
  [nonempty : Nonempty L]

attribute [instance] StageData.fin StageData.nonempty

structure StageLimits (z : StageData) : Prop where
  complex : ★[k := z.k](NumberField.IsTotallyComplex k.K)
  bound_K0 : 10^12 ≤ z.K0 ∧ z.K0 ≼ 1
  bar : z.bar = R.v
  n : z.n = QN 1000000000
  lanes : (hcard z.L : ℝˢ) ≤ Cloud 640000000
  q_mem : z.q ∈ z.primes
  small : U.Light z.primes
  num (p : HPrime) : p ∈ z.primes → p.num ≤ Q 100000000
  log_dg : U.Mod (hlog z.k.dg)
  rd : U.Mod z.k.rd
  kit : U.Mod (z.k.kitCost z.kit)
  ram (p : HPrime) : z.k.Ram p → p ∈ z.primes

/-- Shared arithmetic parameters. -/
structure Soundstage extends StageData where
  size : StageLimits toStageData

namespace Soundstage
variable (z : Soundstage)

abbrev ambient : Ambient where
  k := z.k
  kit := z.kit
  complex := z.size.complex
  K0 := z.K0
  bound_K0 := ⟨le_trans (by norm_num) z.size.bound_K0.1, z.size.bound_K0.2⟩

/-- Precision range. -/
abbrev params (G sharp : Scale) (roomy : Bool)
    (hG : floorG ≤ G) (h : G ≤ sharp) (h' : sharp ≤ ceilG) : Params where
  toAmbient := z.ambient
  G := G
  sharp := sharp
  sharp_ge := h
  h := H
  r := R
  bar := z.bar
  u := U
  gaps := by trop [z.size.bar]
  n := z.n
  T := QN 700000000
  bounds := by rw [z.size.n]; trop
  L := z.L
  primes := z.primes
  small := z.size.small
  q := z.q
  q_mem := z.size.q_mem
  log_mod p hp := by trop [z.size.num p hp]
  roomy := roomy
  fits := ⟨z.size.log_dg, z.size.rd, z.size.kit, z.size.ram⟩

/-- For a raw station. -/
abbrev raw (v : View) : Params :=
  z.params v.level v.level true (by trop [v.range]) le_rfl (by trop [v.range])

/-- For a final station. -/
abbrev finish : Params :=
  z.params floorG ceilG false le_rfl (by trop) le_rfl

theorem facts :
    (z.bar = R.v) ∧ ((z.n : ℝˢ) = Q 1000000000) ∧
    (hcard z.L : ℝˢ) ≤ Cloud 640000000 ∧ 10^12 ≤ z.K0 :=
  ⟨z.size.bar, by rw [z.size.n]; rfl, z.size.lanes, z.size.bound_K0.1⟩

instance test_L : Testable z.L := by
  rw [testable_iff_card]; trop [z.facts]

example (v : View) : ((z.raw v).n : ℝˢ) ≥ Q 900000000 ∧
    (z.raw v).bar ≤ Q 350000000 ∧ EjS 15 < (z.raw v).G := by
  trop [z.facts,v.range]

example : Testable z.finish.L := inferInstance

-- Aid TC when reducing settings projections.
instance light_u : U.Light z.primes := z.size.small
instance light_r : R.Light z.primes := z.finish.r_small
instance light_finish : floorG.Light z.primes := z.finish.g_small
instance light_raw (v : View) : v.level.Light z.primes := (z.raw v).g_small
instance light_high : (EjS 50).Light z.primes := z.light_raw .high
instance light_mid : (EjS 17).Light z.primes := z.light_raw .mid

end Soundstage
end OAI.NumberTheory.EllipticRank.Casting
