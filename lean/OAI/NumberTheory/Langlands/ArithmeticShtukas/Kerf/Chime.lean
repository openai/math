module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.BrakeHigh
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Press.Hammer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.DrumLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.VLatch

/-!
Setting the bell at an Era station.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS
open Filter
open Jewel _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs} (d : Drum c)
    {I : Type} {U : UFrame I} (i : Node (W.G S (h.next hs)) U)

open scoped Ac

abbrev bell : Press.Bell c.d.s I where
  g := d.G.script
  V := c.d.vessel (B := W.bg) W.shop W₁
  seed := c.d.seed
  U := U
  m := i.data
  t := d.t
  z := d.z
  zone := d.zone
  schedule := sequence g
  ζ := d.ζ

lemma payer (r : ℝ) (o : d.Offer) :
    ∃ P : W.bg.N.op, r ≤ (bell d i).cup.W.rank ((bell d i).q.purse P) := by
  refine ⟨W.foundry.aux (max r 0), ?_⟩
  rw [(bell d i).rank_purse, o.capsule.mass]
  have eq := o.capsule.register.on.aux (le_max_right r 0)
  exact (le_max_left ..).trans_eq eq.symm

variable (f : ℂ →L[ℝ] ℝ) (P : Pact W S (h.next hs)) (a : ℚ) (Ω : Worth.Mask g.setup)

local notation "J" => highJaw d i f P a Ω

abbrev hammer : Press.Hammer (bell d i) (Worth.Mask g.setup) where
  σ := (J).σ
  layout := (J).cfg
  recipe := (J).recipe
  Ω := Ω
  yy := d.income f i

lemma vanishing [DrumLaw] (o : d.Offer) (stem : Stem d.b d.G i)
    (v : ((c.diary I).noon.noonSeeds i.data U d.t.fy).Obj)
    (width : v.1.val.width = d.ζ) :
    Tendsto (fun w => d.income f i w
      ((Cache.Stand.gen ((c.diary I).years w) U d.t.fy i.data).obj v))
      (comap Subtype.val (𝓝 0)) (𝓝 0) := by
  exact (bell d i).fleeting (d.income f i) ((DrumLaw.gala o).quiet stem f) v width

local notation "H" => hammer d i f P a Ω

lemma readyLatch (look : LookLaw)
    (o : d.Offer) (stem : Stem d.b d.G i)
    (fl : P.Floats d.b c.d) (ri : P.Rings d.b c.d) (pos : 0 < a) (cash : (J).Cash) :
    (H).jaw.Latch := by
  change (J).Latch
  refine vjaw_latch _ _ _ _ _ _ _ _ _ _ _ look o.capsule.register.ready fl ri stem ?_ d.zone pos cash
  intro w
  exact plan_sound.toFits.cfg (c := vc (W := W) c.d (fun _ : I => w)) (U := U)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
