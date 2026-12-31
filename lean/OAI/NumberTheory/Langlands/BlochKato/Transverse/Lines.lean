module

public import OAI.NumberTheory.Langlands.Framed

/-!
# Synchronized lines

Cones shifted by their footprints: contact, and second coefficient of
their gap on a line. The same coefficient on a cell, multiplied by its
weight. Compute total pull for models sandwiched between panels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M N : F.Model} {x : F.Generic} {d : B.D} {s : ℝ}


variable {u : B.D}

def Clasp (d : B.D) : Prop := (B.age d).Compact

lemma Cap.clasp (hd : Cap d) : Clasp d := hd.compact

namespace Clasp

lemma age (hd : Clasp d) : (B.age d).Compact := hd

lemma zero : Clasp (0 : B.D) := Cap.zero.clasp

lemma add (hd : Clasp d) (hu : Clasp u) : Clasp (d+u) := by
  rw [Clasp,map_add]; exact hd.age.add hu.age

lemma sub (hd : Clasp d) (hu : Clasp u) : Clasp (d-u) := by
  rw [Clasp,map_sub]; exact hd.age.sub hu.age

lemma smul (hd : Clasp d) (r : ℝ) : Clasp (r • d) := by
  rw [Clasp,map_smul]; exact hd.age.smul r

lemma diff (hd : Clasp d) (hu : Clasp u) (h : d ≤ u) : Cap (u-d) :=
  ⟨sub_nonneg.mpr h,hu.sub hd⟩

end Clasp

variable (F) in
def beacon (z : PhasePair G p) (s d t) := cone p s (F.line d) (t + B.foot z s d)

lemma Trail.sum {I : Type*} [Fintype I] {f : I → ℝ → ℝ≥0∞} {r v : I → ℝ}
    (h : ∀ i, Trail s (f i) (r i) (v i)) :
    Trail s (fun t => ∑ i, f i t) (∑ i, r i) (∑ i, v i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using Trail.zero (s := s)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

namespace Current

variable (k : Current R p L)
include k

variable [F.Sound] [BasicAPI]

lemma line (hd : Clasp d) : (F.line d).Tame := by
  simpa only [Fam.free,F.basic.twist_line,add_zero] using k.free.twist k.adm hd

variable [AxisAPI] [RRAPI]

lemma sync (hd : Clasp d) (hu : Clasp u) (h : d ≤ u) :
    ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s → ∀ t,
      R.j p z (beacon F z s d t) (beacon F z s u t) = 0 := by
  filter_upwards [k.jet.contact_all (k.line hu).adm (hd.diff hu h) k.good]
    with z hz s hs t
  specialize hz hs (t + B.foot z s d)
  rw [F.basic.twist_line,show -(u-d)+u = d by abel,
    B.foot_sub z s hu hd,add_assoc,add_sub_cancel] at hz
  exact hz

lemma beacon_self (hs : 0 < s) (hd : Clasp d) (z) :
    Trail s (fun t => R.j p z (F.line d).val (beacon F z s d t)) 1 (B.foot z s d) :=
  (((k.jet.film_model k.good z (k.line hd).adm).intrinsic hs).shift _).cast rfl (by ring)

variable [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI] [SecondCountableTopology G]

lemma beacon_from (hs : 0 < s) (hu : Cap u) (h : Move M (F.line u)) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z M.val (beacon F z s u t)) 1 (R.pull p s z ⊤ M) := by
  filter_upwards [k.pull_scalar (s := s) hu,k.change hs h F.rr.regular_top] with z eq hz
  rw [Fam.free,F.basic.twist_line,add_zero] at eq
  have hin : Inside p s (F.line u) (beacon F z s u) :=
    ⟨_,_,fun _ => ⟨le_rfl,le_rfl⟩⟩
  specialize hz hin (v := 0)
  simp only [Damage,eq,F.basic.rk_top,zero_sub,neg_neg,tip_top] at hz
  exact hz.mpr (k.beacon_self hs hu.clasp z)

lemma haze_beacon (hs : 0 < s) (hd : Clasp d) (hu : Cap u) (h : d ≤ u) :
    ∀ᵐ z ∂legMeasure G p,
      Haze s (R.j p z) (beacon F z s d)
        (fun t => beacon F z s u t ⊓ (F.line d).val) := by
  have move : Move (F.line d) (F.line u) :=
    ⟨k.line hd,k.line hu.clasp,F.line_mono h⟩
  filter_upwards [k.beacon_from hs hu move,k.sync hd hu.clasp h,
    k.cal.incr_twist k.adm k.good move.left (hd.diff hu.clasp h),
    k.pull_scalar (s := s) hu] with z trail sync incr pull
  rw [Fam.free,F.basic.twist_line,add_zero] at pull
  specialize incr s
  rw [F.basic.twist_line,sub_add_cancel,Radar.incr,pull,B.foot_sub z s hu.compact hd] at incr
  rw [sub_right_injective incr] at trail
  refine Haze.of_contact (k.beacon_self hs hd z)
    (trail.transfer (Eventually.of_forall fun _ => (R.j p z).trim_inf le_rfl _))
    (fun _ => inf_le_right) fun t => ?_
  exact (R.j p z).inf_zero.mpr ⟨sync hs t,(R.j p z).zero (F.triangle_le ..)⟩

variable {I : Type} [Fintype I] {A : Framer F I}

lemma beacon_cell (hs : 0 < s) (ha : A.Good) (hd : Clasp d) (hu : Cap u)
    (h : d ≤ u) (i) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z ((F.line d).val ⊓ A.cell i) (beacon F z s u t))
        (A.mass i) (A.mass i * B.foot z s d) := by
  filter_upwards [k.haze_beacon hs hd hu h] with z hz
  have t := (ha.cell_trail k (k.line hd).adm (A.splits_line d) hs z i).shift (B.foot z s d)
  rw [zero_add] at t
  exact (hz.trail hs t).transfer
    (Eventually.of_forall fun _ => ((R.j p z).trim_inf inf_le_left _).symm)

lemma beacon_panel (hs : 0 < s) (ha : A.Good)
    {D : I → B.D} (hd : ∀ i, Clasp (D i)) (hu : Cap u) (h : ∀ i, D i ≤ u) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z (A.panel D).val (beacon F z s u t))
        1 (∑ i, A.mass i * B.foot z s (D i)) := by
  filter_upwards [ae_all_iff.mpr fun i => k.beacon_cell hs ha (hd i) hu (h i) i] with z hz
  refine ((Trail.sum hz).cast A.mass_total rfl).transfer (Eventually.of_forall fun t => ?_)
  have e : A.blend (fun _ => beacon F z s u t) = beacon F z s u t :=
    A.framed_triangle (A.splits_line u) ..
  beta_reduce
  exact (congrArg _ e).symm.trans
    (A.gap_blend (R.j p z) (fun i => (F.line (D i)).val) _)

lemma bracket (hs : 0 < s) (ha : A.Good)
    (hu : Cap u) (hm : Move M (F.line u)) {D D' : I → B.D}
    (hd : ∀ i, Clasp (D i)) (h : ∀ i, D i ≤ u) (lo : A.panel D ≤ M)
    (hd' : ∀ i, Clasp (D' i)) (h' : ∀ i, D' i ≤ u) (hi : M ≤ A.panel D') :
    ∀ᵐ z ∂legMeasure G p, ∀ v : I → ℝ,
      (∀ i, B.foot z s (D i) = v i) → (∀ i, B.foot z s (D' i) = v i) →
      R.pull p s z ⊤ M = ∑ i, A.mass i * v i := by
  filter_upwards [k.beacon_from hs hu hm,k.beacon_panel hs ha hd hu h,
    k.beacon_panel hs ha hd' hu h'] with z tr tl tu v e e'
  simp only [e] at tl
  simp only [e'] at tu
  exact le_antisymm
    (tr.mono hs tu (Eventually.of_forall fun _ => (R.j p z).mono_left hi))
    (tl.mono hs tr (Eventually.of_forall fun _ => (R.j p z).mono_left lo))

end Current
end OAI.NumberTheory.Langlands.BlochKato.Transverse
