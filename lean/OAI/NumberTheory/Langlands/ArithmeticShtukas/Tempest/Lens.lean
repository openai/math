module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Record
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Clip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Arrival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pact.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AirTail

/-!
# Lens steps: Era and Escrow

Step through an Earth lift with its passive tracks. Escrow on
the repeated terrain: mapping each staged year to the projected
appointment respects crossing for *every* shadow. If split, the
row tracks ricochet with the parent tracks. Within Era, ferry step
uses the cruise's tracks; gives a repeat pact through any fixed mission.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections
open LatticeModifications Supply Costume Filter
open scoped Ac

section
open FundamentalCurve WireSys

private lemma trackRel {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
    {L : T.Lock} [L.CanFold] {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
    {I J H : Type} [Finite H] (r : Recording L D p)
    {U : UFrame I} {V : UFrame J} (y : H) (k : I → H → ℤ) (z : I → Cyc.Pt p)
    {f : J → I} (hf : Tendsto f V.f U.f)
    {X a w} (h : (r.tide U y k z).rel (X := X) a w) :
    (r.tide V y (k ∘ f) (z ∘ f)).rel a (fun j => w (f j)) :=
  Tendsto.comp h hf
end

open VHS Rush Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes} {s : Stage g.d.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {b : Spark g}

open Stereo

namespace Lift

variable {y : s.Packet} {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {off : d.p ∉ S}
  {x : Ship W.store (W.gsys S s).op} {u : I → x.View} {r : U.Branch V}
  {L : Lift y hd x u r}

abbrev target (L : Lift y hd x u r) (b : Spark g) (ι : Bool)
    (n : ((W.Q d hd).script.theme (StageIdx J)).Records) :
    Career W.shop (stage V) (fun _ => (W.o d hd).sys) where
  studio j := ⟨(L.look j).y, (L.look j).v⟩
  m := n
  f := (xy b ι).face

abbrev lens (L : Lift y hd x u r) (b : Spark g) (ι : Bool) (m n) :=
  L.jump.calendar.harbor (xy b ι).face m n

variable [(W.T.levelLock S).CanFold]

lemma Landed.step [TicketKit] (l : L.Landed off)
    {ι m n} (w : L.Wind (xy b ι).face m n) :
    Stereo.Step (VHS.Pact.career b ι U x u m) (L.target b ι n)
      (L.lens b ι m n) (L.crossing off) where
  plugged := ⟨w.plugged.whole, w.plugged.one⟩
  valid := l.aligns.mono fun _ t => t.1
  via := by
    filter_upwards [l.aligns] with i t
    obtain ⟨_, t, cursor, ht, _, eq⟩ := t
    have p := ht.printed
    intro hi
    refine ⟨t, cursor, ?_⟩
    revert hi
    change ∀ hi, t.Ticket ((L.jump.coil i).day.foot (m i) n hi)
    rw [eq]
    exact p.ticket (m i) n

omit [Reamp] in
lemma escrow (L : Lift y hd x u r) (off : d.p ∉ S) (b : Spark g)
    {w} (h : Recorded r L.k L.z w) (f : Face) :
    Escrow f (staged r) (L.crossing off) (clip W.toPallas b hd off y w)
      (L.terrain b ∘ Sigma.fst) := by
  obtain ⟨π, ht, hk, hz⟩ := h
  apply Eventually.of_forall
  intro i
  refine ⟨⟨π ∘ Sigma.fst, (ht i).comp ((stageStep V).tendsto_after _)⟩, ?_, ?_⟩
  · unfold terrain
    rw [hk, hz]
    exact .of_forall fun _ => .refl ..
  · intro X a z h
    apply L.rel (q := z ∘ π)
    rw [hk, hz]
    exact trackRel (W.mic d hd S off).r y w.lag w.spot (ht i) h

variable {A : Type} {Z : UFrame A} {I' : A → Type} {U' : ∀ i, UFrame (I' i)}
  {π : (Z.bind U').Reindex U}

lemma Split.Fits.ricochet {D : L.Split π} (e : D.Fits off) (i : A) :
    Ricochet (B := W.bg) (W := fun _ => W.gsys S s) (Y := fun _ => (W.o d hd).sys)
      (staged r) (L.crossing off) (π.piece i) (D.stageρ.piece i)
      (staged (D.path i)) ((D.row i).crossing off) where
  bridges := (e.feed i).bridges
  rel := by
    apply Eventually.of_forall
    intro j X a z h
    exact trackRel (W.mic d hd S off).r y (L.k ∘ Sigma.fst) (L.z ∘ Sigma.fst)
      ((e.feed i).bridges.traces j) (X := X) (a := a) (w := z) h

end Lift

namespace Cumulus
variable {h : Stage g.d.N} {hs : h.size < g.d.N} {c : Cumulus W S h hs}

variable {x y : Craft W S (h.next hs)} {u : I → x.View} {v : J → y.View}
  {r : U.Branch V} {f : Ferry x u y v r}
  (t : c.FerryFare f)
include t

lemma FerryFare.step [TicketKit] {ι m n}
    (w : (f.shift W.shop).Air (x.buttons W.shop u) (y.buttons W.shop v)
      (sequence g) (xy b ι).face m n 1) :
    Stereo.Step (VHS.Pact.career b ι U x u m) (VHS.Pact.career b ι V y v n)
      ((f.shift W.shop).calendar.harbor (xy b ι).face m n) f.cruise.cross where
  plugged := ⟨w.plugged.whole, w.plugged.one⟩
  valid := t.sound.mono fun _ h => h.valid
  via := by
    filter_upwards [t.sound, t.fair] with i hi gt a
    exact ⟨_, hi.cursor W.shop, gt.printed.ticket _ _ a⟩

lemma FerryFare.pact {o : Outpost W.bg} {l : g.setup.Scope o.p} {a : ℕ → g.setup.QuakeShape}
    (M : Mission (W.gsys S (h.next hs)) o l a) (z : Face) :
    Stereo.Pact z r f.cruise.cross (fun _ => M) (fun _ => M) := by
  filter_upwards [t.sound] with i hi
  refine ⟨((r.over i).rightPlayback M.U).r, .of_forall fun _ => .refl .., ?_⟩
  intro _ x y e
  refine ⟨fun _ => x, fun h => y h.2, hi.calls x, .of_forall fun _ => e, ?_⟩
  exact tendsto_const_nhds.congr' (.of_forall fun _ => (dist_self _).symm)

end Cumulus
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
