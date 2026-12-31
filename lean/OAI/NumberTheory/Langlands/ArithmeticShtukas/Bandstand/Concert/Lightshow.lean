module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.EncoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Plays.Haze
public import OAI.NumberTheory.Langlands.LatticeModifications.Kindle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Ignite

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup EN Compression Audition

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)

variable [T.D.sub.sys.Complete] [EvalRank] [BT.AptAPI.{0}] [ShellAPI] [SpliceAPI]

variable {d : Donor T.K} [(B.prime d.p).Central]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
variable {s : SkySample (B.prime d.p) C}
    {r : Recording (T.levelLock S) (s.projection.seq (genT C)).wireSys d.p}
    {t : Still T.D.sub.sys s.projection} {a : Cantata d s.projection}

variable {T} {M : Lab finiteKit} {m : Micro} {k : ℝ} {w : PosReal}
variable {z : Msg g.setup.Main Unit M} {h : d.p ∉ g.S₀}

include hf

lemma Concert.flash
    (hc : Concert T f d s t a) (hr : r.Plays t a)
    (hf₀ : Striking g.setup.Main m) (hz : RipeAt m k z)
    {x : State (f.sky.pull (R w)).gen M} {b}
    (hb : f.lift.Archive (T.levelLock S) (repeated x) 1 b)
    {u y : Traj d.p g.setup.Main}
    (hu : StepOn u.M (Digit.slit d.p))
    (hx : Kindles (f.choir s.e) w m k z u (fun t => (f.sky.pull (R w)).fiberSun s.e (dilate t x)))
    (e : u.Fully y 1) (hy : y.Sane) (hb' : y.Bounded k) :
    dist (r.still.flag b) ((mic T f g S d h s r).ear.signal m w z y)
      ≤ tolerance m / 8 * √w := by
  have := hf.lift
  have hq := (hf.ready _).calibrated.choir s.e
  exact hr.bound hc.portrait _ hb (((f.choir s.e).sing m z y).take w)
    (fun _ ht => hx.glow hq hf₀.1 hz hu e hy hb' (hf₀.2 hz) ht)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
