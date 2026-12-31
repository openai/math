module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Songbook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Glint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Veil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Retag
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

open CategoryTheory.Langlands
open Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)

variable [T.D.sub.sys.Complete] [EvalRank] [BT.AptAPI.{0}] [ShellAPI] [Compression.SpliceAPI]

variable {d : Donor T.K} [(B.prime d.p).Central]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
variable {s : SkySample (B.prime d.p) C}
    {r : Recording (T.levelLock S) (s.projection.seq (genT C)).wireSys d.p}
    {t : Still T.D.sub.sys s.projection} {a : Cantata d s.projection}
open EN Pulse FieldSetup Audition Compression

variable {T g} {J κ : Type} [Fintype J] [Fintype κ]
variable {M : Lab finiteKit}
variable {D : BandData g.setup.Main κ J g.split}
variable {z : Msg g.setup.Main Unit M} {w : PosReal}
variable (u : Daybook T f g S D z w)
variable {m : Micro} {k : ℝ} {h : d.p ∉ g.S₀}
variable [ScalarAPI g.E] [PlaceTower.LensAPI]

include hf

/- Like Bandstand LateShow, with `glint` + twins replacing `flash`. -/

lemma Alias.late
    (hu : Shiftable u)
    (hc : Alias T f g d h s t a) (hr : r.Plays t a) (hd : d.p ∉ S)
    (hv : (g.scope P d h).v.val.ramIdx ℚ = 1)
    (hf₀ : Striking g.setup.Main m) (hz : RipeAt m k z)
    (α : J → Dancer T g) (hα : 0 ≤ ct ∘ step T g ∘ α)
    {x : J → Idele g.E} (e : ∀ j, IdeleClass.mk g.E (x j) /
      step T g (α j) ∈ veil g.E S)
    {y} (ey : (D.shot P (g.scope P d h).v x).Fully y 1)
    (hy : y.Sane) (hb : y.Bounded k) :
    dist (r.still.flag (u.still 1 α)) ((Bandstand.mic T f g S d h s r).ear.signal m w z y)
      ≤ tolerance m / 8 * √w := by
  let v := (g.scope P d h).v
  let β := step T g ∘ α
  let x' := u.season.ticket β
  have e' : classes x' = β := u.season.ticket_class hα
  have et : clocks x' = clocks x := by
    rw [clocks_eq, clocks_eq, e']
    funext j
    have et := time_veil (e j)
    rw [map_div, div_eq_one] at et
    exact congrArg (fun t => -Multiplicative.toAdd t) et.symm
  choose y' hy' ey' using fun j => mem_veil.mp (e j)
  have e'' : classes (x / x') = classes y' := by
    rw [map_div, e']
    exact funext fun j => (ey' j).symm
  have ee := u.season.suited.fully_of_quiet et hy' e'' (P.lens _ v hv)
  have ef := ee.trans ey
  rw [one_mul] at ef
  refine glint hf g hc hr hf₀ hz (u.stored 1 α)
    ((D.scene x').step P v) ?_ ef hy hb
  intro σ v' q hv'
  obtain ⟨y₀,r₀,b₀⟩ := hu β σ
  refine ⟨y₀,r₀,?_⟩
  intro net τ hτ o ho he he'
  exact b₀ hv' (u.season.suited.good_scene hd v x')
    net hz.peels m.smoke_pos.le q hτ m.soot_pos.le o ho he he'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
