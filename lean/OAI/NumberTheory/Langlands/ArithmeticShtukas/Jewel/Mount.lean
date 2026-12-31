module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Jubilee
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Pin.Glint

/-! # Mounting a diadem: wax pledge and award -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac
open LatticeModifications Supply Emission PIT
open _root_.CategoryTheory ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes}
  {h : Stage g.d.N} {hs : h.size < g.d.N}
  {c : Cumulus W S h hs}
  {I : Type} {U : UFrame I} {d : Drum c}

namespace Regalia

variable {r : Regalia d} (gala : d.Pulse) (law : d.depot.BasicLaw)
  {i : Node d.G U} (hi : Stem d.b d.G i)
  (f : d.Cone)

variable [TowLaw] [RosetteLaw] [BreezeLaw] [RhythmLaw] [MarinerLaw]
include gala hi law

private theorem echo (s : r.pin.Right) {q : Sirocco} {P : d.K}
    (t : Typhoon (d.quay i))
    (ht : t.Adverse (d.income f i) (r.test i) q P) :
    r.pin.Wick t.outer t.old (d.fee f t.outer.w (d.old i)) q P := by
  let flame := fun (_ : Deck t.outer.U) m u => r.pin.Wick t.outer m u q P
  have keeps : d.Keeps t.outer flame :=
    fun _ _ _ _ rise _ _ hu hv eq => s.keeps law rise hu hv eq q P
  have swift := d.swift_stem hi
  apply (gala.mirror f keeps (d.old_stem hi) swift (d.old_le_swift hi)).mpr
  -- CI rows: use station years.
  have ci := Here.ci hi
  refine s.sparks t ht hi swift (d.swift_deck_sync hi) inferInstance ?_
  exact ⟨fun b => gala.valid (L := t.row b) f hi, gala.scan f hi t⟩

variable [TicketKit] [RankQuotients.{0}]

theorem pledge (offer : d.Offer) (crown : r.Crown) : d.Pledge i (r.test i) := by
  -- Carry a wick back, match a blank pair, then cross the thin gate.
  intro f _ q v P t ht N n
  have cut : r.pin.stone.Cut :=
    ⟨zero_lt_one.trans crown.floats.ordered.g_large, crown.pos, crown.sound, crown.wide⟩
  have s : r.pin.Right :=
    ⟨offer.capsule, offer.moorage, crown.floats, cut, offer.supported, crown.small,
      Pin.Right.mass_nonneg (p := r.pin) ht⟩
  have wick := echo gala law hi f s t ht

  let e := d.regatta i t n
  have brisk : e.Brisk := d.brisk i t n
  let z := d.chart e i
  obtain ⟨a, b, vow⟩ := RhythmLaw.exists_here (s.atNorth U) s.y hi
  have fly : d.Flies e i (Rod.mastFlag b) := ⟨vow.y, vow.yUsage, vow.yWidth⟩
  refine ⟨_, fly, gala.live e fly, ?_⟩
  have gets : Receives (d.plan e) := fun X hx =>
    let y := offer.capsule.cargo e X hx
    ⟨y.vertical, y.eastBound⟩
  exact s.singe (u := d.fee f t.outer.w (d.old i)) e brisk z gets
    (Pin.thin_detects law r.pin z (d.helm e) (gala.cohort e brisk hi)) hi vow
    (gala.valid (L := t.outer) f (d.old_stem hi)) wick (gala.live e fly)

end Regalia

theorem award [DrumLaw] [TowLaw] [RosetteLaw] [BreezeLaw] [RhythmLaw] [MarinerLaw]
    [TicketKit] [RankQuotients.{0}]
    (law : d.depot.BasicLaw) (offer : d.Offer)
    {i : Node d.G U} (hi : Stem d.b d.G i) (cab : d.Cabinet i)
    {r : Regalia d} (crown : r.Crown) (f : d.Cone) :
    (d.quay i).Award (d.income f i) (r.test i) := by
  have gala := DrumLaw.gala offer
  have pledge := Regalia.pledge gala.toPulse law hi offer crown
  refine ⟨fun w => gala.valid (L := (d.quay i).lock w) f hi,
    fun w => ?_, gala.badge hi cab _ pledge f⟩
  exact (BreezeLaw.weather (Stem.grown
    (offer.moorage.lit U .vert (fun _ => w)) hi r.pin.stone.fy)).1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
