module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Wall
public import OAI.NumberTheory.Langlands.StorageCountable
import OAI.NumberTheory.Langlands.Stored.MatchMove
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Local implementation

Pairing with the unit is just a move on strokes. Moreover a move is
naturally isomorphic to the identity on any fixed countable collection
of edges. We show the latter by implementing the move at each tiny
region.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {W : Stock K S} {Y : Type}
  {P : Plate K Y}

open Stock

variable {L : Type} [Preorder L] {p : Print W P L} {s : Staff W P}

/-- Dropping the unit spectator. -/
def Staff.drop (s : Staff W P) (u : Cell K Y) : P.edge (u.lay (tUnit K)) u :=
  s.emit u.y (W.F.map (tLUnit u.X).hom)

namespace Staff.Clear

open CategoryTheory.Langlands

theorem drop (h : s.Clear p) (u) :
    ∀ᶠ i in atTop,
      p.stroke (s.drop u) i =
      W.F.map (p.flat _ u i).hom ≫ₐ W.F.map (tLUnit (p.row u i)).hom := by
  filter_upwards [h.emit u.y (W.F.map (tLUnit u.X).hom)] with i hi
  rw [Staff.drop, hi, Active.wr_passive, ← W.F.map_seq]
  exact congrArg W.F.map (tAssoc_tLUnit u.X (p.page u.y i)).symm

theorem drop_isIso (h : s.Clear p) (u) :
    ∀ᶠ i in atTop, (p.stroke (s.drop u) i).IsIso := by
  filter_upwards [h.drop u] with i hi
  rw [hi]
  exact (W.F.map_isIso (p.flat _ u i).hom_isIso).seq (W.F.map_isIso (tLUnit _).hom_isIso)

theorem drop_send (h : s.Clear p) {c : P.Chain} (hc : c.Clear p)
    (q : Tandem S) {u v} (e : P.edge u v) :
    ∀ᶠ i in atTop,
      p.stroke (s.send c q (aid (W.F (tUnit K))) e) i ≫ₐ p.stroke (s.drop v) i =
        p.stroke (s.drop u) i ≫ₐ p.stroke (s.move q.r e) i := by
  filter_upwards [h.send hc q (aid (W.F (tUnit K))) e, h.move q.r e, h.drop u, h.drop v]
    with i hi hm hu hv
  rw [hu, hv, hm, Mor.seq_assoc, raₐ% hi, W.aid_join, Active.wl_unit]

private theorem match_wr {r : S.Region} {m : S.Move}
    (k : W.stored.MatchMove m r) (X Y : K) :
    W.A.wr (k.iso X).hom Y = (k.iso (X ⊗ₒ Y)).hom := by
  have t := k.square _ (W.stored.supports_passive r (tBraid X Y).hom)
  rw [Stored.move_passive] at t
  apply (W.F.map_isIso (tBraid X Y).hom_isIso).cancel_right.mp
  rw [W.A.wr_braid, k.wl, t]

/-- Implement a move using a family of isomorphisms, indexed by regions.
For any edge the square commutes for all large enough tiny regions. -/
theorem implementation [DirectedStore S] [Countable L]
    (h : s.Clear p) (m : S.Move) :
    ∃ k : S.Region → ∀ u, P.edge u u,
      (∀ r u, ∀ᶠ i in atTop, (p.stroke (k r u) i).IsIso) ∧
      (∀ ⦃u v⦄ (e : P.edge u v), ∀ᶠ r in S.tails, ∀ᶠ i in atTop,
        p.stroke e i ≫ₐ p.stroke (k r v) i =
          p.stroke (k r u) i ≫ₐ p.stroke (s.move m e) i) := by
  classical
  let t : S.Region → S.Region := fun r => if S.Tiny r then r else ⊥
  have ht (r) : S.Tiny (t r) := by dsimp only [t]; split; assumption; exact S.tiny_bot
  let f (r) := (W.stored.exists_matchMove m (ht r)).some
  let k (r) (u : Cell K Y) := s.emit u.y ((f r).iso u.X).hom
  have hk (r u) : ∀ᶠ i in atTop, p.stroke (k r u) i = ((f r).iso (p.row u i)).hom := by
    filter_upwards [h.emit u.y ((f r).iso u.X).hom] with i hi
    exact hi.trans (match_wr ..)
  refine ⟨k, ?_, ?_⟩
  · intro r u
    filter_upwards [hk r u] with i hi
    rw [hi]
    exact IsoA.hom_isIso _
  · intro u v e
    have he : ∀ᶠ r in S.tails, ∀ i, W.stored.Supports r (p.stroke e i) :=
      eventually_countable_forall.mpr fun i => W.stored.eventually_supports _
    filter_upwards [S.eventually_tiny, he] with r hr he
    filter_upwards [hk r u, hk r v, h.move m e] with i hu hv hi
    rw [hu, hv, hi]
    exact (f r).square _ (by simpa only [t, ite_eq_left hr] using he i)

end Staff.Clear

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
