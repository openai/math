module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Radiance
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Circus
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Garnish
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Daylight
import OAI.NumberTheory.Langlands.GlowAccount
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest.Earn
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

/-!
# Paying accounts on all open brackets

Use radiance to open an account. The base rates respect all
earning composites: through the high/low cutoff and cash flash,
earned maps are determined by their action on a subquotient
of a fog wire.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications PIT Supply LongBridge
open scoped Ac

section wire

variable [Serre.Available.{0}] {I : Type} {M : Machine I} {p : Lamps M} {U : UFrame I}
    {a b c : Batch M.N}

private lemma widen : wireMap U p (Tape.id M a) = aid _ := by
  unfold wireMap
  rw [← Fuse.map_aid]
  congr 1
  funext i
  change (p i).eye.map ((Tape.id M a).fire i) = _
  rw [Tape.fire_id, Bench.Eye.map_aid]

private lemma wind (f : Tape M a b) (g : Tape M b c) :
    wireMap U p (f.seq g) = wireMap U p f ≫ₐ wireMap U p g := by
  unfold wireMap
  rw [← Fuse.map_seq]
  congr 1
  funext i
  change (p i).eye.map ((f.seq g).fire i) = _
  rw [Tape.fire_seq, Bench.Eye.map_seq]
  rfl

variable {A : Type} {d : WheelDial U p}
    {x : Chest A d a} {y : Chest A d b} {z : Chest A d c}

private lemma base_id (h : x.Live) :
    x.map x (Tape.id M a) = aid _ := by
  have hsq := Chest.earned_square h h (f := Tape.id M a) (fun k => by rw [widen, Mor.aid_push])

  apply (light_sat U (bulbs p)).faithful
  rw [AF.map_aid]
  rw [widen] at hsq
  exact hsq.unique (Sq.square_aid _)

private lemma base_seq (hx : x.Live) (hy : y.Live) (hz : z.Live)
    (f : Tape M a b) (g : Tape M b c)
    (ef : x.Earns y f) (eg : y.Earns z g) :
    x.map z (f.seq g) = x.map y f ≫ₐ y.map z g := by
  have efg : x.Earns z (f.seq g) := by
    intro k
    rw [wind, Mor.seq_push]
    exact ((wireMap U p g).push_mono (ef k)).trans (eg k)
  apply (light_sat U (bulbs p)).faithful
  rw [AF.map_seq]
  refine (Chest.earned_square hx hz efg).unique ?_
  rw [wind]
  exact (Chest.earned_square hx hy ef).seq (Chest.earned_square hy hz eg)

end wire

open Lighthouse Peak Rees Wall Lab Ministry Clerk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}

variable [Serre.Available.{0}]
  {R : Roster} {B : Wall.Shape R} {x y : Pod B M}
  {v : Arena B M} {Q : Ministry.Floor v.wheel h e}
  {paint : Worth.Paint S v.wheel} {i : Sail e x} {k : Sail e y}
  {q : Duo x y v} {P : v.Envelope L}

/-- The account books we need for Liberty can be opened at
a radiant peak appointment. -/
public theorem bookOpen (r : Radiance Q paint i k q P)
    {b : ℚ} (j : Window b) :
    Account (bourse Q i k) j (Bracket.Open q b) := by
  have live {a} (ha : Bracket.Open q b a) := (r.ready ha j j.2).toLive
  refine {
    perm := ?_
    joint := fun op => r.valid.joint j ⟨_,op⟩
    pays := fun f oa od l t =>
      r.pays (j.2.1.trans_le j.2.2) (j.2.1.trans_le j.2.2) oa od
        (congrArg _ l) (congrArg _ t) f
    natural := fun f u oa od l t =>
      r.natural oa od (congrArg _ l) (congrArg _ t) j j.2 j.2 f u
    id := fun oa => base_id (live oa)
    seq := fun f g oa od oc => base_seq (live oa) (live od) (live oc) f g
  }
  intro a d ha l t rib
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← l, ← t]
    exact rib.swarm ha.swarm
  · obtain ⟨m,hm⟩ := ha.badge
    exact ⟨m,rib.badge hm⟩
  · rw [← l, ← t]; exact rib.swarm ha.closed
  · rw [← l, ← t]; exact ha.single
  · rw [← l]; exact ha.left
  · rw [← t]; exact ha.right


open Emission

variable {A : Ac.{0}} [Tensor A] {T : Theme I} {z : Years A T}
    {d : Day B z} {a : Pass z} {v : Arena B d.M}
    {t : Duo (d.active a) d.y v}
    {H : Heart} {K : Type} {b : Bourse (d.active a) d.y H K}

public theorem earnedLots {h : ℚ} (j : Window h) {n : High v} {m : Crown v}
    (book : Account b j (Bracket.Open t h))
    (enrolled : (d.kiosk a).Enrolled t n m b)
    (wide : Margin d.y ((t.C+1)*h) d.satellite)
    (yaw : d.satellite.yaw = 0) :
    d.Banked a t b h j ((t.C+1)*h) := by
  obtain ⟨_,sib⟩ := enrolled.sibling
  obtain ⟨_,links,credit⟩ := enrolled.credit
  refine ⟨_, book, fun s X cx => (and_self _).mpr ?_⟩
  exact Kiosk.Facade.eligible ⟨enrolled.ready,sib,credit,links⟩
    (j.2.1.trans_le j.2.2) ⟨s,X,d.static⟩ cx wide
    (.inr (((d.kiosk a).wy_yaw d.static).symm.trans yaw))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
