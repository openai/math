module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.RelayCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.Like
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.SectorRelay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ZoomTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-!
# Synchronizing literal blocks through a relay

We send the global block identifications themselves through the relay,
using the bridges from archive persistence (`Archive.Roll`) on the one hand
and from ordinary-coordinate persistence (`Relayed`) on the other.
The passive factors pass since they are neutral and have bounded rank.
To verify agreement, we compare the local squares along any given sector:
by tower compatibility we eventually have that square at source; since
restriction to that sector commutes with passage, this suffices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith OC Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base} {r : Base.Relay U A B}
  {s : I → OC.Scale} {l : ∀ i, Lens (s i)}
  {d : ∀ i, Realization (s i) (A i)} {d' : Realization (OC.Scale.sigma U s) B}
  {b : ∀ i, Archive (A i)} {b' : Archive B}
  {C : ∀ i, Centers (A i)} {C' : Centers B}
  {T : I → PlaceTower} {T' : PlaceTower}

variable (e : ∀ i, Seating (l i) (d i) (b i))

theorem pad_ui (a : PosReal) : UI U (fun i => (e i).pad a) :=
  UI.of_neutral ⟨_, .of_forall fun i => ((e i).rank a).le⟩
    (.of_forall fun i => (e i).neutral a)

variable
  (q : ∀ (p : Nat.Primes) a X,
    Bridge r.p (fun i => (b i p).bundle a X) ((b' p).bundle a X))
  (g : ∀ a X,
    Bridge r.p (fun i => active (l i) (d i) a X) (active (Lens.sigma U l) d' a X))

/-- Through the relay we can use these very bundle identifications. -/
def relaySeating : Seating (Lens.sigma U l) d' b' where
  pad a := r.p.lim (pad_ui e a)
  neutral a := (r.p.bridge _).neutral (.of_forall fun i => (e i).neutral a)
  rank a := tendsto_nhds_unique (r.p.bridge _).tendsto_rank
    (tendsto_const_nhds.congr fun i => ((e i).rank a).symm)
  iso a p X := (q p a X).morIso ((g a X).tensor (r.p.bridge _)) (fun i => (e i).iso a p X)

variable [GoodModelAPI] [∀ i, (A i).Regular] [B.Regular]
  [∀ i, (A i).R.Grouping] [B.R.Grouping]

private theorem archive_resL
    (hb : ∀ i, (b i).Valid) (p : Nat.Primes)
    (hq : ReelCase.Tack (r.prime p) (fun i => b i p) (b' p) (q p))
    (a : PosReal) {n : ℕ} (v : AbovePrime (T'.K n) p)
    [∀ i, ((A i).place _ (Place.finite v.1)).Central]
    [(B.place _ (Place.finite v.1)).Central] {X Y : Block}
    {M : Ink X Y (Place.finite v.1).Comp} (hm : M.Bound 0) :
    (r.place _ (Place.finite v.1)).LMaps (q p a X) (q p a Y)
      (fun i => restriction (b i) a _ (embed (T'.castComp _ v) M))
      (restriction b' a _ (embed (T'.castComp _ v) M)) := by
  let : ∀ i, ((A i).prime p).Central := fun i => (b i p).central
  let := (b' p).central
  exact resL_relay (r.prime p) _
    (fun i => (A i).subsector_prime v.2) (B.subsector_prime v.2) _ _
    (hq a (cast_small T' v hm))
    (fun i => cast_integral T' v (hb i) a hm)

variable [∀ i, (A i).R.SlopeTensor] [B.R.SlopeTensor]
  [PathAPI] [AdeleBoxBound]

/-- Preserve agreement using specified bridges for the archive and for active blocks. -/
theorem relaySeating_agrees (hb : ∀ i, (b i).Valid)
    (hq : ∀ p, ReelCase.Tack (r.prime p) (fun i => b i p) (b' p) (q p))
    (ht : PlaceTower.Agree U T T')
    (he : ∀ i, Agrees (C i) (T i) (e i))
    (hg : ∀ (a : PosReal) (F : LField) (v : Place F)
      [∀ i, ((A i).place F v).Central] [(B.place F v).Central]
      (X Y : Block) (M : Ink X Y v.Comp), M.Bound 0 →
        (r.place F v).LMaps (g a X) (g a Y)
          (fun i => act (l i) (d i) a v M) (act (Lens.sigma U l) d' a v M)) :
    Agrees C' T' (relaySeating e q g) := by
  intro a p n v X Y M hm
  let w := Place.finite v.1
  let : ∀ i, ((A i).place _ w).Central := fun i => C i _ w
  let := C' _ w
  let br := r.place _ w
  let D := r.p.bridge (pad_ui e a)
  have ha := archive_resL q hb p (hq p) a v hm
  have hact := (hg a _ w X Y M hm).tensor (br.LMaps_aid D)
  have hi (Z) :=
    br.LMaps_mor (q p a Z) ((g a Z).tensor D) (fun i => ((e i).iso a p Z).hom)
  exact ((ha.seq (hi Y)).congr ((ht n p).mono fun i h => (he i).like h v hm)).unique
    ((hi X).seq hact)

/-- Synchronization persists through a relay (including varying towers with
the fixed-level compatibility convention). -/
theorem synced_relay (hb : ∀ i, (b i).Valid) (h : Archive.Roll r b b')
    (hr : Relayed r l d d') (ht : PlaceTower.Agree U T T')
    (hs : ∀ i, Synced (C i) (l i) (d i) (T i) (b i)) :
    Synced C' (Lens.sigma U l) d' T' b' := by
  choose g' hg using hr
  choose q' hq _ using h
  choose e' he using hs
  exact ⟨_, relaySeating_agrees e' q' g' hb hq ht he hg⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
