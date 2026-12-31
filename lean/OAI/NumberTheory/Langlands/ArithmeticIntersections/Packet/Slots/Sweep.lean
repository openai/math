module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Rise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh

/-!
# Natural amplified horizontal families replay to good arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Pointwise

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable [Zoom]
variable {P Q R T : Chart G ι} {F F' : MP G ι}

/-- A natural family of horizontal epimorphisms from each packet to
its restriction by F, after amplification by a fixed trim foil.
These maps need not be restrictions themselves. Used for synthesis by
an action on seams. -/
structure Sweep (A : Slots G ι S) (R : Chart G ι) (F : MP G ι)
    (u : Chart G ι → Cut (zoom S 1)) : Prop where
  epic {P : Chart G ι} (p : A.Berth P R F) : (u P).Epic p.side.up (p.cut F).side.up
  slot {P : Chart G ι} (p : A.Berth P R F) {X : MP G ι} (h : X.mass < (P.cut F).width) :
    (u P).image (p.upSlot X) ≤ (p.cut F).upSlot X
  natural {P Q : Chart G ι} {a : Cut S} (p : A.Berth P R F) (q : A.Berth Q R F) (ha : A.Horizontal P Q a)
      (d : Apart a R) :
    p.side.carry q.side a ≫ₖ u Q =
      u P ≫ₖ (p.cut F).side.carry (q.cut F).side (A.res Q F a)

namespace Sweep

variable [Replay S 1] {u : Chart G ι → Cut (zoom S 1)}
variable (s : A.Sweep R F u) (l : PlayFilter S)
  (p : A.Berth P R F) (q : A.Berth Q R F)

def Again (_ : A.Sweep R F u) (p : A.Berth P R F) (z : Playback S) (a : Cut S) : Prop :=
  z.ReRel p.side (p.cut F).side (u P) a ∧ A.Horizontal P (P.cut F) a

variable {z : Playback S} {a b c : Cut S}
include s

lemma ev_again [Infinite ι] : ∀ᶠ z in l.f, ∃ a, s.Again p z a :=
  p.ev_horizontal (p.cut F) l (s.epic p).hom p.cut_pos (fun _ h => s.slot p h)

lemma ev_natural (hc : A.Horizontal P Q c) (d : Apart c R) :
    ∀ᶠ z in l.f, ∀ a b, s.Again p z a → s.Again q z b →
      c ≫ₖ b = a ≫ₖ A.res Q F c := by
  filter_upwards [p.ev_rel q.toPort l hc.hom.rel d,
    (p.cut F).ev_rel (q.cut F) l (hc.res p.mds F).hom.rel (q.apart_res d)]
      with z r r' a b ha hb
  exact ((r.seq hb.1).eq_iff (ha.1.seq r')).mp (s.natural p q hc d)

variable [A.DetectionLaws] [Uncountable ι]

lemma ev_large (n : ℕ) :
    ∀ᶠ z in l.f, ∀ a, s.Again p z a →
      ∃ (Q T : Chart G ι) (b : Cut S) (X : MP G ι), (n : ℝ) ≤ X.mass ∧
      Q.width = P.width + X.mass ∧ T.width = (P.cut F).width + X.mass ∧
      A.Horizontal Q T b ∧ b.Epic (A.obj Q) (A.obj T) ∧
      A.ArrowIso P (P.cut F) a (Q.cut X) (T.cut X) (A.res T X b) := by
  obtain ⟨X,hx⟩ := MP.exists_mass G ι (Nat.cast_nonneg (α:=ℝ) n)
  obtain ⟨Q,hq,qd⟩ := R.supported.external G ι (P.width + X.mass)
  have hw : (Q.cut X).width = P.width := by rw [Chart.width_cut,hq,add_sub_cancel_right]
  have ec : (Q.cut X).cut F = (Q.cut F).cut X := by
    rw [Chart.cut_cut,Chart.cut_cut,add_comm]
  have q : A.Berth Q R F :=
    ⟨⟨p.toStations,Chart.apart_iff.mp qd,p.pos,p.eqn⟩,by linarith [p.lt,MP.mass_nonneg X]⟩
  have q' : A.Berth (Q.cut X) R F := ⟨q.cut X,by rw [hw]; exact p.lt⟩
  obtain ⟨c,hc,d⟩ := p.toScene.fresh_iso (Chart.apart_iff.mpr p.ne.symm)
    (Chart.apart_iff.mpr q'.ne.symm) hw.symm
  filter_upwards [
    s.ev_natural l p q' hc.horizontal d.symm,
    s.ev_natural l q q' (q.mds.horizontal_proj ..) (q.mobile.apart_proj qd.symm X).symm,
    s.ev_again l q,
    s.ev_again l q'
    ] with z hz hp hb hb' a ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨b',hb'⟩ := hb'
  refine ⟨Q,Q.cut F,b,X,hx.ge,hq,by rw [Chart.width_cut,Chart.width_cut,hq]; ring,
    hb.2,hb.1.epic (s.epic q),?_⟩
  have eq : A.res (Q.cut F) X b = b' :=
    q.mds.res_of_sq hb.2 (ec ▸ hb'.2) (by rw [hp _ _ hb hb',q.mds.res_proj])
  rw [eq,← ec]
  exact ⟨_,_,hc,hc.res p.mds F,(hz _ _ ha hb').symm⟩

lemma ev_good :
    ∀ᶠ z in l.f, ∃ a, z.ReRel p.side (p.cut F).side (u P) a ∧ A.Good P (P.cut F) a := by
  filter_upwards [s.ev_again l p,eventually_countable_forall.mpr (s.ev_large l p)]
    with z ha hall
  obtain ⟨a,ha⟩ := ha
  refine ⟨_,ha.1,ha.2.good_of_largeEpic p.mds ?_⟩
  intro L
  obtain ⟨n,hn⟩ := exists_nat_gt L
  obtain ⟨_,_,_,_,le,h⟩ := hall n a ha
  exact ⟨_,_,_,_,hn.le.trans le,h⟩

lemma kill {x y} (hx : (A.obj P).Has x) (dx : Apart x R)
    (hy : (A.obj P).Has y) (dy : Apart y R)
    (kx : p.side.payload x ≤ (u P).ker) (ky : p.side.payload y ≤ (u P).ker) :
    ∃ a, A.Good P (P.cut F) a ∧ x ≤ a.ker ∧ y ≤ a.ker := by
  obtain ⟨_,⟨_,ha,hg⟩,rhx,rhy⟩ := ((s.ev_good p.sat.play p).and
    ((p.ev_sub _ hx dx).and (p.ev_sub _ hy dy))).exists
  exact ⟨_,hg,(rhx.le_iff ha.ker).mp kx,(rhy.le_iff ha.ker).mp ky⟩

end Sweep

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
