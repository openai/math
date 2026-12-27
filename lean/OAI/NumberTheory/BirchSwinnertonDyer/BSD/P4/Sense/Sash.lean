module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.DisplayEta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtLemmas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.SpliceZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Common interface for the external operations

A sash is a point comparison chart, shared by exponent change,
extension along axes, and stacking on either side (with a spectator
point).

Its ambient comparison `X` and `Y` on two words has a descent to
some final slots of interest. To compare on these final slots, we
probe the ambient points via all auxiliary pairs of regular slots
with matching cuts across the two sensors. On such pairs we have
a scalar comparison (`tap`), which

* is monotone and additive;
* respects the pin action on pinned slots;
* takes étale coordinates across to étale coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open scoped Kronecker
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {S : Sense R p I} {T : Sense R p J}
variable {x y : Wrd I} {x' y' : Wrd J}
variable {ps rs : List (Cut (STw p I))} {qs us : List (Cut (STw p J))}
variable {e : I ↪ J} {D : Type}
variable {a : x'.ι ≃ x.ι × D} {b : y'.ι ≃ y.ι × D}
variable {l : Pt (S.slot x ps) → Pt (T.slot x' qs)}
variable {m : Pt (S.slot y ps) → Pt (T.slot y' qs)}

/-- Projection of ambient points. -/
abbrev projPt (ps : List (Cut (STw p I))) : Pt (S.X x) → Pt (S.slot x ps) :=
  Pt.ap (S.π x ps)

/-- Pin action. -/
abbrev lampAct {i : I} (hg : S.Moored rs i) (x : Wrd I) :
    S.per.A →+* End (S.slot x rs) :=
  (S.sky x).act i (hg.live x)

/-- A scalar comparison. -/
structure Tap (h : T.n ≤ S.n) (e : I ↪ J)
    (H : Pt (S.slot 1 rs) → Pt (T.slot 1 us)) : Prop where
  mono : Monotone H
  add : Pt.Additive H
  act (i c) (hs : S.Moored rs i) (ht : T.Moored us (e i)) (v) :
    H (v.ap (lampAct hs 1 c)) = (H v).ap (lampAct ht 1 (S.reduceA h c))

def Tapped (a : x'.ι ≃ x.ι × D) (c : D)
    (X : Pt (S.X x) → Pt (T.X x'))
    {k k'} (hx : (S.basis x).Clears k) (hx' : (T.basis x').Clears k')
    (H : Pt (S.slot 1 rs) → Pt (T.slot 1 us)) : Prop :=
  ∀ v i, H ((S.η x rs k hx i).pt (projPt rs v)) =
    (T.η x' us k' hx' (a.symm (i,c))).pt (projPt us (X v))

variable (e a b l m) in
structure Sash where
  low : T.n ≤ S.n
  deg : STw p I → STw p J
  add (d d') : deg (d+d') = deg d + LegTwist.extendHom e d'
  fl : Pt.Flow S.rays T.rays l
  fm : Pt.Flow S.rays T.rays m
  dl (v) : (l v).deg = deg v.deg
  dm (v) : (m v).deg = deg v.deg
  X : Pt (S.X x) → Pt (T.X x')
  Y : Pt (S.X y) → Pt (T.X y')
  mono : Monotone Y
  lx (v) : l (projPt ps v) = projPt qs (X v)
  my (v) : m (projPt ps v) = projPt qs (Y v)
  k : I → ℕ
  k' : J → ℕ
  hx : (S.basis x).Clears k
  hy : (S.basis y).Clears k
  hx' : (T.basis x').Clears k'
  hy' : (T.basis y').Clears k'
  tap {rs : _} {us : _}
    (rp : QSlot.Regular (S.X 1) rs) (rq : QSlot.Regular (T.X 1) us)
    (cuts : us = rs.map (TMap.ofHom (LegTwist.extendHom e)).cut)
    (c : D) :
    ∃ H : Pt (S.slot 1 rs) → Pt (T.slot 1 us),
      Tap low e H ∧ Tapped a c X hx hx' H ∧ Tapped b c Y hy hy' H

lemma slot_weak (S : Sense R p I) (x : Wrd I) (ps) : S.rays.IsWeak (S.slot x ps) :=
  (S.isPMat x).toIsWeak.qslot ps

lemma projPt_res (h : S.Restr rs ps) (v : Pt (S.X x)) :
    (projPt rs v).ap (S.res x h) = projPt ps v := by
  rw [projPt, ← Pt.ap_comp, π_res]

namespace Sash

variable (r : Sash e a b l m)

lemma dX (v) : (r.X v).deg = r.deg v.deg := by
  have := r.dl (projPt ps v)
  rw [r.lx] at this
  exact this

lemma dY (v) : (r.Y v).deg = r.deg v.deg := by
  have := r.dm (projPt ps v)
  rw [r.my] at this
  exact this

private lemma lift_high (rp : QSlot.Regular (S.X x) ps) :
    ∀ᶠ d in S.rays.high, ∀ v : Pt (S.slot x ps),
      v.deg = d → ∃ z, projPt ps z = v := by
  filter_upwards [(S.isPMat x).pt_slot rp] with d hd
  rintro ⟨_,v⟩ h
  subst d
  exact hd v

variable {d : STw p I} {d' : STw p J}
variable {f : Sat (S.slot x ps) (S.slot y ps) d}
variable {g : Sat (T.slot x' qs) (T.slot y' qs) d'}

/-- To test compatibility, choose a deeper regular slot on the source
side `rs`, and a lift `F` of the operation there. It suffices to test
the graph of F against g on ambient points. -/
lemma compare (fee : LegTwist.extendHom e d ≤ d')
    (rx : QSlot.Regular (S.X x) ps) (ry : QSlot.Regular (S.X y) rs)
    (F : Sat (S.slot x rs) (S.slot y rs) d)
    (test : ∀ v u, F.pt (projPt rs v) = projPt rs u →
      f.pt (projPt ps v) = projPt ps u ∧
      projPt qs (r.Y u) ≤ g.pt (projPt qs (r.X v)))
    (v) :
    m (f.pt v) ≤ g.pt (l v) := by
  refine Pt.le_high (T.slot_weak y' qs) ((f.flow _).trans r.fm)
    (r.fl.trans (g.flow _)) v ?_ ?_
  · rw [r.dm, Sat.deg_pt, Sat.deg_pt, r.dl, r.add]
    gcongr
  filter_upwards [lift_high rx, (S.rays.high_shift d).eventually (lift_high ry)] with t hx hy
  intro w
  obtain ⟨a,ha⟩ := hx ⟨_,w⟩ rfl
  have td : a.deg = t := congrArg Pt.deg ha
  obtain ⟨b,hb⟩ := hy (F.pt (projPt rs a)) (congrArg (· + d) td)
  obtain ⟨hf,hg⟩ := test a b hb.symm
  rw [← ha, hf, r.my, r.lx]
  exact hg

/-- The degree clause for taking sums of coordinate identities.
Calculated from output coordinates; works even if input word is empty. -/
lemma tap_deg {H : Pt (S.slot 1 rs) → Pt (T.slot 1 us)} {c : D}
    (h : Tap r.low e H) (hy : Tapped b c r.Y r.hy r.hy' H)
    (j : y.ι) (v : Pt (S.X x)) (z)
    (hz : z.deg = (projPt rs v).deg + (S.net.cost r.k).val) :
    (H z).deg = (projPt us (r.X v)).deg + (T.net.cost r.k').val := by
  let u : Pt (S.X y) := ⟨v.deg, 0⟩
  let zy := (S.η y rs _ r.hy j).pt (projPt rs u)
  rw [h.add.congr_deg (show z.deg = zy.deg from hz), show H zy = _ from hy u j, Sat.deg_pt]
  change (r.Y u).deg + _ = (r.X v).deg + _
  rw [r.dY, r.dX]

end Sash
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
