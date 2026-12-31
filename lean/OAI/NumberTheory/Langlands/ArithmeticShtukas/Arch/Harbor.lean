module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Key
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Knob
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

/-! Era stocking attached to any static dress. Use with AGE chambers.
The expansion spine sends the unit to the unit literally; consequently
K-unit warm speech is already on the spun strand (no conjugation of
W-vertices along a nontrivial spine iso).

All data below depend only on the dress, port and pack, not on laws
certifying licensure. In year-by-year statements the chamber only
sees the selected dress, not its storage frame.
-/
open LatticeModifications Emission Couture Galley SSP

@[expose] section

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D K}
  {S : WireSys K} (d : RankDress S k)
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]


@[instance_reducible] def salt : Salt K Ω where
  H := d.m.cat
  W := d.console.w
  scales := d.console.scales
  N := d.m.wire.Expansion
  qlin := d.linear
  t := d.m.wire.contract
  wire := d.expand
  surj := d.expand_bijective.surjective
  snd := d.sound
  pre := d.prepared

abbrev Trip (U : UFrame I) :=
  Stock.Step U (fun _ => d.console.w) (fun _ => d.console.scales)

@[instance_reducible] def harbor (t : Trip d U) : Brine K Ω U where
  salt _ := salt d
  step := t

variable {T : Theme I} {t : Trip d U} (p : Port (harbor d t) T)
  {L : Layout Ω} {m : Ω.Move}


/-- The warm knob attached to a static port, packing from
all storage into the seed bank. -/
@[instance_reducible] def knob (hm : Snug L m) :
    Knob (p.years L) (Shelf d.console.w) where
  play _ := press (salt d) m
  close _ a := (press_support (salt d) m a).mono hm.symm.le

theorem knob_full [Ω.Pulls] (hm : Snug L m) : (knob d p hm).Full where
  unit _ := press_id (salt d) _
  seq _ := press_seq (salt d) _
  add _ := press_add (salt d) _
  onto _ a h := press_onto (salt d) _ a (h.mono hm.le)

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
