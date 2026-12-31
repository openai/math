module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.Legs
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.ScorePair

/-!
# Rack at two benches

For a suitable route and common depth choices, the two benches
have paired Frames (lifting their Racks); hence if their rate
tests apply, vanishing of one rate implies vanishing of the other.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo

open Studio CMP FIN ENV Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

open scoped NNReal

variable {A : Stage K} {S : Finset VPlace} {y p p' : ℕ}
  [Fact p.Prime] [Fact p'.Prime] {T : Tier A p} {T' : Tier A p'}
  {Z : Zoom A.E} {R : Rungs K y}

@[instance_reducible]
def pattern (Q : Bench A p Unit) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') :
    Frame A.E (fun e : Edge Q.J => e.x) (fun e => e.y) where
  v i := (Q.vm i).slot (Q.wide w t)
  h i := (Q.vm i).slot (Q.hot t)
  s i := (Q.vm i).slot (Q.stake w t)
  e e := (Q.y e).slot (Q.wide w t')
  l e := (Q.mx e).slot (Q.hot t')
  r e := (Q.my e).slot (Q.hot t)
  k e := (Q.y e).slot (Q.stake w t')
  vh i := ((Q.vm i).up Q.wide_le_hot).slot
  vs i := ((Q.vm i).up Q.wide_le_stake).slot
  el e := ((Q.y e).up Q.wide_le_hot).slot.comp (Q.east e (Q.hot t')).slot
  er e := ((Q.y e).up Q.wide_le_hot).slot.comp (Q.west e (Q.hot t) (Q.hot t')).slot
  ek e := ((Q.y e).up Q.wide_le_stake).slot
  evx e := (Q.east e (Q.wide w t')).slot.comp
    (((Q.mx e).up (Q.wide_anti le)).slot.comp (Q.left e (Q.wide w t)).slot)
  evy e := (Q.west e (Q.wide w t) (Q.wide w t')).slot.comp (Q.right e (Q.wide w t)).slot

lemma pattern_rack (Q : Bench A p Unit) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') :
    (pattern Q w t t' le).rack = Q.rack w t t' le := rfl

structure Buffered (R : Rungs K y) (u : Route) (w : VPlace) (t : ℝ≥0) : Prop where
  wide : Covered R u.J (u.wide w t)
  hot : Covered R u.J (u.hot t)
  stake : Covered R u.J (u.stake w t)

variable {u : Route} {g : Duet Z u.S R T T'} {w : VPlace} {t t' : ℝ≥0}
  (f : Passage u g) (h : Buffered R u w t) (h' : Buffered R u w t')
  (pay : LongTrip u (Paid u g) w t t') (le : t ≤ t')

def Passage.weave :
    Pairing Z p p' (pattern (seat u T) w t t' le) (pattern (seat u T') w t t' le) where
  v i := (f.vm i).peer h.wide
  h i := (f.vm i).peer h.hot
  s i := (f.vm i).peer h.stake
  e e := (f.goal e).peer h'.wide
  l e := (f.mx e).peer h'.hot
  r e := (f.my e).peer h.hot
  k e := (f.goal e).peer h'.stake
  vh i := (f.vm i).up h.hot h.wide u.wide_le_hot
  vs i := (f.vm i).up h.stake h.wide u.wide_le_stake
  el e := ((f.goal e).up h'.hot h'.wide u.wide_le_hot).comp (f.east e h'.hot)
  er e := ((f.goal e).up h'.hot h'.wide u.wide_le_hot).comp (f.west e h.hot h'.hot pay.hot)
  ek e := (f.goal e).up h'.stake h'.wide u.wide_le_stake
  evx e := (f.east e h'.wide).comp
    (((f.mx e).up h.wide h'.wide (u.wide_anti le)).comp (f.left e h.wide))
  evy e := (f.west e h.wide h'.wide pay.wide).comp (f.right e h.wide)

include f h h' pay

lemma Passage.test {r r' : ℝ}
    (a : Rack.Detect ((seat u T).rack w t t' le) p r)
    (a' : Rack.Detect ((seat u T').rack w t t' le) p' r') :
    r = 0 ↔ r' = 0 := by
  rw [← pattern_rack] at a a'
  exact (f.weave h h' pay le).rate_iff a a'

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo
