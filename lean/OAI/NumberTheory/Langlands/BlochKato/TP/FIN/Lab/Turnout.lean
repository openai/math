module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Cast
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Broadcast

/-!
# Supplying station formulas to the receiver

At each full edge we want simultaneous spot formulas for a kit transfer
(which agrees with the trio's deep movement) and the wing flap, with
values in the paid channel. By the broadcast lemma and atlas construction,
it suffices to give the test equations (`Tests`) at chain level for any
good clip, i.e., any aligned and suitably subdivided gap pair.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

open Studio CMP Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Channel

section

variable {S V : LiftChain R} (P : Panel p)

/-- Raw spot law per entry. -/
def Tap (s : Spot p (node p V)) (I : Kit p ι)
    (u : S ⟶l V) (M : Matrix ι ι (S ⟶l V)) : Prop :=
  ∀ N F, (s.tile P).Marked I N F → ∀ i j x,
    s.act (s.T.Z ^ N) (port p (M i j) x) =
      s.act ((s.tile P).cInt I F i j) (port p u x)

lemma Tap.shows {s : Spot p (node p V)} {I : Kit p ι}
    {u : S ⟶l V} {M : Matrix ι ι (S ⟶l V)} (h : Tap P s I u M) :
    s.Shows P I (fun v w => ∃ t, (∀ i, port p u (t i) = v i) ∧ duct p M t = w) :=
  Filter.Eventually.of_forall fun N F hf v w ⟨t, hv, hw⟩ i => by
    rw [← hw, duct_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => (h N F hf i j (t j)).trans
      (congrArg _ (hv j))

namespace Trio
variable {B : BandSet U p ι} {b : Board} {d : Holes} (T : Trio B b d)

lemma receives (sound : B.wing.Sound.{0}) (e : Edge B.J) (A : Atlas (T.mix.paid e))
    (M) (ag : T.Agrees e M)
    (lit : ∀ i, (A.atSpot i).Lit P)
    (kit : ∀ i, Tap P (A.atSpot i) B.kit (chain (T.coin e)) M)
    (wing : ∀ i, Tap P (A.atSpot i) B.wing.over (chain (T.coin e)) (T.flap e)) :
    T.mix.Receives P B.wing e := by
  obtain ⟨r, k, w⟩ := broadcast sound A lit
    (fun i => (kit i).shows P) (fun i => (wing i).shows P)
  refine ⟨r, fun v => k _ _ ?_, fun v => w _ _ ?_⟩
  · exact ⟨_, fun j => route (T.pass e) (T.coin e) (v j), ag v⟩
  · exact ⟨fun j => wire (T.lanes e 0).2 (v j),
      fun j => route (T.lanes e 0).2 (T.coin e) (v j), rfl⟩

end Trio

end

namespace Cast

variable {B : BandSet U p ι} {b : Board} {e : Edge B.J}

abbrev Full (B : BandSet U p ι) (b : Board) (e) :=
  Cast B b e (b.win e) b.maxRoot

variable (k : Full B b e) {d : Paint K}

section
variable {ι' : Type} [Fintype ι'] [DecidableEq ι']
variable (I : Kit p ι') (u : (B.edge b e 0).line ⟶l (B.edge b e d).line)
    (M : Matrix ι' ι' ((B.edge b e 0).line ⟶l (B.edge b e d).line))

def Tests : Prop :=
  ∀ c, Good (Mic.fullCuts b) b e c →
   ∀ t N F, let tile := (k.pick d c t).spot.tile (panel p b)
            tile.Marked I N F → ∀ i j,
              (k.playTest d c t (t.T.Z ^ N)).comp (M i j) =
                (k.playTest d c t (tile.cInt I F i j)).comp u

variable {I u M}
lemma taps (h : k.Tests I u M) {c} (g : Good (Mic.fullCuts b) b e c) (t) :
    Tap (panel p b) (k.pick d c t).spot I u M :=
  fun _ _ m _ _ => port_square p (h c g t _ _ m _ _)

end

variable {D : Holes} (T : Trio B b D)

def Hooks : Prop :=
  k.Tests B.wing.over (chain (T.coin e)) (T.flap e) ∧
    ∃ M, k.Tests B.kit (chain (T.coin e)) M ∧ T.Agrees e M

lemma receives (sound : B.wing.Sound.{0}) (hj : B.J.card = 4)
    (hook : k.Hooks T) :
    T.mix.Receives (panel p b) B.wing e := by
  obtain ⟨W, M, H, agree⟩ := hook
  obtain ⟨A, shows⟩ := k.assemble (T.price e) (Mic.fullCuts b) (fun s =>
      s.Lit (panel p b) ∧
      Tap (panel p b) s B.kit (chain (T.coin e)) M ∧
      Tap (panel p b) s B.wing.over (chain (T.coin e)) (T.flap e))
    (fun c g t => ⟨k.lit _ _ _ g hj k.rider.coversFull, k.taps H g t, k.taps W g t⟩)
  exact T.receives _ sound _ A M agree (fun i => (shows i).1)
    (fun i => (shows i).2.1) (fun i => (shows i).2.2)

end Cast

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
