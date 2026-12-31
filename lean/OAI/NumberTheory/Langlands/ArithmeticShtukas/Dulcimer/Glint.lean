module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Parallax
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Plays.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Kindle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Ignite

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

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
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {z : Msg ι Unit M} {h : d.p ∉ g.S₀}

include hf

lemma glint
    (hc : Alias T f g d h s t a) (hr : r.Plays t a)
    (hf₀ : Striking ι m) (hz : RipeAt m k z)
    {x : State (f.sky.pull (R w)).gen M} {b}
    (hb : f.lift.Archive (T.levelLock S) (repeated x) 1 b)
    {u y : Traj d.p ι}
    (hu : StepOn u.M (Digit.slit d.p))
    (hx : ∀ σ (v : AbovePrime g.split d.p), B.sector d.p s.e g.split = v.val →
      Pulse.Compatible P σ v (g.scope P d h).v →
      ∃ x' : State (f.sky.pull (R w)).gen M,
        swivel f.lift (T.levelLock S) σ _ (repeated x) (repeated x') ∧
        Kindles (f.choir s.e) w m k z u
          (fun t => (f.sky.pull (R w)).fiberSun s.e (dilate t x')))
    (e : u.Fully y 1) (hy : y.Sane) (hb' : y.Bounded k) :
    dist (r.still.flag b) ((Bandstand.mic T f g S d h s r).signal m w z y)
      ≤ tolerance m / 8 * √w := by
  have := hf.lift
  have hq := (hf.ready _).calibrated.choir s.e
  obtain ⟨k,v,_,site,comp,port,eq⟩ := hc.twirl
  obtain ⟨x',tw,hx⟩ := hx _ v site comp
  exact hr.twist_bound port eq _ (swivel.archive tw hb) (((f.choir s.e).sing m z y).take w)
    (fun _ ht => hx.glow hq hf₀.1 hz hu e hy hb' (hf₀.2 hz) ht)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
