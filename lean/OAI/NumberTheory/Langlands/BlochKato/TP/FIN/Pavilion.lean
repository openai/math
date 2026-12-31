module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Grounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Asphalt
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Slip
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Deckhouse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed.Brewery
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Braid

/-!
# The pavilion

Bench geometry from seated kit data, board+nimbles. Here all
scalar/frame eligibility is discharged, for the Rig.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal
namespace Beam
variable {R : Type} [Ring R] {U V : Warp R (Paint K)}
  {T : Set (Paint K)} {r s : Paint K} {x y : ℕ} {d e f g : Holes}

lemma of_matches {a : U.CoOp V T r} {b : U.CoOp V T s}
    {h : -drip K x d + r ≤ -drip K y e}
    {k : -drip K x f + s ≤ -drip K y g}
    (m : ∀ n, (a.op n).Matches (b.op n)) :
    (op a h).Fits (op b k) := by
  intro i j
  refine ext ((a.post h (neg_le_neg (drip_mono K y j))).trans
    (Eq.trans ?_ (b.pre (neg_le_neg (drip_mono K x i)) k).symm))
  refine LiftChain.Hom.ext ?_
  exact funext fun n => (m n).map ..

end Beam

namespace Festival

variable (F) in
abbrev bench (b : Board) (D : ℝ≥0) : Bench A p I :=
  ⟨⟨F.J,F.S,b,D⟩,F.tier⟩

variable (F) in
abbrev pass (b : Board) :=
  b.Pass K F.J F.S F.coat.c

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]

namespace Hyp
variable (h : F.Hyp)

lemma grounds (h : F.Hyp) : Grounds A :=
  FIN.grounds h.ready.toPrimed h.chord h.illustrated.toCredible

include h

lemma house : House (A.spools.warp p) p A.bed :=
  h.ready.toPrimed.house p h.chord

lemma orchestra : Orchestra (A.spools.warp p) F.ρ F.S :=
  h.ready.toPrimed.orchestra h.strong h.safe h.sound

lemma patched (x a c) : House (F.tier.patch x a c) p
    (A.bed.bump x (F.coat.rug A.bed x a c)) :=
  h.seated.toCrew.house h.house x a c

lemma sturdy : Sturdy F.tier := fun x a c m =>
  ⟨(h.patched x a c).chord m,_, (h.patched x a c).loom m⟩


lemma vital (x a c) : Vital (F.tier.patch x a c) p F.J {x} where
  flat := (h.patched x a c).flat
  at_m m := by
    let t := A.bed.bump x (F.coat.rug A.bed x a c)
    have r i (hi : i ∉ ({x} : Finset ℕ)) : t.rug i = 0 := by
      have ne : i ≠ x := by simpa using hi
      exact (congrArg (fun s => (0:ℝ)+s) (ite_eq_right ne)).trans (zero_add _)
    exact ⟨t,
      ⟨(h.patched x a c).loom m, (h.patched x a c).boost m,
        fun i hi => le_trans (r i hi).le (h.ready.pos i).le, fun _ => rfl, fun _ => rfl⟩,
      fun y hy ne => ⟨h.width y hy, r y ne⟩⟩

lemma soil_vital (x) : Vital (A.spools.warp p) p F.J {x} where
  flat := h.house.flat
  at_m _ := ⟨A.bed,h.grounds.canopy _ _,fun y hy _ => ⟨h.width y hy,rfl⟩⟩

lemma traces (x a c) :
    (A.spools.warp p).Traces (F.tier.patch x a c) :=
  h.seated.toCrew.traces h.house _ _ _

lemma infinity : arch ∈ F.S :=
  h.scene.arch _
lemma prime : (tuner p).v ∈ F.S :=
  show (rat p).toPlace ∈ F.S from h.v_p ▸ F.v.prop

lemma cardS : 1 < F.S.card :=
  Finset.one_lt_card.mpr ⟨_,h.infinity,_,h.prime,fun e => by
    change arch = (rat p).toPlace at e
    cases e⟩



open Board

variable {b : Board} {d d' : Holes}

lemma priced (n : b.Fine) (a : F.pass b d d') :
    b.Priced F.coat F.J F.S d d' :=
  Board.Pass.priced _ a n h.card h.sturdy

lemma pane_price (n : b.Fine) (a : F.pass b d d') (e : Edge F.J) (q : Board.Pane) :
    F.coat.Price F.S e.x e.y (side K (b.pane e q)) b.B b.C b.C b.C
      (b.start e) (b.stop e) b.maxRoot (fare K e.x e.y d d') :=
  Board.Pass.price _ a n h.card h.sturdy e
    (n.side_sash h.card e K (n.pane_le h.card e q))

lemma rig (n : b.Nimble p)
    (rc : Pixel.ReceiptAPI K) (fr : Fabric.FrostTheorem) (D) :
    (F.bench b D).Rig (F.pass b) where
  infinity := h.infinity
  hp := h.prime
  cardS := h.cardS
  card := h.card
  ready := n.toReady
  vital _ _ := h.vital ..
  shiny _ _ m := h.seated.toCrew.polished h.house fr
    (h.ready.polished (digit p m)) ..
  chord _ _ m := (h.patched ..).chord m
  converts := by
    intro _ _ _ _ i x r _ _ m
    exact crop_per_layer (h.traces x r b.C m) (h.grounds.converts (digit p m) i)

  slip := (F.bench b D).slip rc (fun x B C m =>
    ⟨A.F (digit p m), (h.ready.weft _).toBasicWeft, h.ready.elite _, h.traces x B C m⟩)
  fits e _ _ _ _ a a' := Beam.of_matches
    (h.seated.toCrew.move_matches h.orchestra
      (h.priced n.toFine a e) (h.priced n.toFine a' e))
  fits_tri t _ _ _ _ a a' := Beam.of_matches fun m =>
    (h.seated.toCrew.move_matches h.orchestra
      (h.pane_price n.toFine a t.i t.p)
      (h.pane_price n.toFine a' t.i t.p) m).cut
        (Set.singleton_subset_iff.mpr ((F.bench b D).near_member t))
  tickets := n.passes K h.card _ _

theorem cool [Fabric.ForestTheorem] (n : b.Nimble p)
    (rc : Pixel.ReceiptAPI K) (fr : Fabric.FrostTheorem) :
    ∀ᶠ D in Filter.atTop, (F.bench b D).Cool (F.pass b) :=
  (h.rig n rc fr 0).cool


end Hyp
end Festival

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
