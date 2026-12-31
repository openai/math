module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.PolyRoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Spoke
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Half
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Radials
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.StarBed
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.TrayFinite

/-! # Star inertia and thresholds -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {E : Point} {F : Fabric E.R (Paint K)}
    {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}

variable {B : Bunch K}

lemma spoke_leaf (P : Packets K) (t : B.Closed b) (d) {j} (hj : j ∈ B.leaves) :
    (P.bed b).w (B.twist d) j = b j - (B.p j).mass := by
  rw [Bunch.twist, star_other P b t.root _ _ (ne_of_mem_of_not_mem hj t.root).symm, ite_eq_left hj]

lemma spoke (P : Packets K) (t : B.Closed b) (d)
    {l : Route (Pole K) (Seam K)}
    (leg : l.Legal (shortRoad K)) (pay : l.pay = B.paid)
    (used : l.used ⊆ insert B.i B.paid) :
    Spoke P b B.i B.leaves ⟨l, B.twist d⟩ where
  legal := leg
  root := t.root
  pay := pay.trans_subset t.sub
  used := by change l.used ⊆ insert B.i l.pay; rw [pay]; exact used
  axes := twist_axes ..
  free := by
    change (P.bed b).Pays _ (B.twist d).2 _
    rw [twist_snd]
    exact pays_zero_star P b t.root B.p (fun m => (m rfl).elim)
  cold := by
    intro j hj
    have hm : j ∈ B.out := by unfold Bunch.out; rw [← pay]; exact hj
    change (P.bed b).w (B.twist d) j ≤ 0
    rw [spoke_leaf P t d (Finset.mem_sdiff.mp hm).1]
    exact sub_nonpos.mpr (t.walls j hm)

namespace Wheel

variable (g : Wheel F P b ν)

include g

lemma range (t : B.Closed b) (d) :
    (B.sx F d).AtLeast B.out.card ∧ (B.sx F d).AtMost (1+B.out.card) := by
  obtain ⟨l, leg, cut, pay, used⟩ := t.arbor
  have s := spoke P t d leg pay used
  unfold Bunch.sx Bunch.out
  rw [← cut, ← pay]
  exact ⟨s.lo g, s.hi g⟩

lemma poly : PolyRoom F b := by
  intro U L hL
  obtain ⟨k, C, hC, h⟩ := half g U L hL
  refine ⟨k, C, hC, ?_⟩
  intro M hM
  exact {
    hot B t u d e := DC.pure_iff.mpr ⟨(g.range t d).1, (h M hM).hot B t u d e⟩
    cold B t u none d e := DC.pure_iff.mpr
      ⟨(h M hM).cold B t u none d e, by simpa [none] using (g.range t d).2⟩
  }

lemma twins (t : B.Closed b) (many : 2 ≤ B.out.card)
    (zero : ∀ j ∈ B.out, b j = (B.p j).mass)
    (d n) : (B.sx F d).Van n := by
  obtain ⟨l, leg, cut, pay, used⟩ := t.arbor
  have s := spoke P t d leg pay used
  unfold Bunch.sx
  rw [← cut]
  refine s.vanish g ?_ many ?_ n
  · change B.out ⊆ _ \ l.pay
    rw [pay]; exact le_rfl
  intro j hj
  change 0 ≤ (P.bed b).w (B.twist d) j
  rw [spoke_leaf P t d (Finset.mem_sdiff.mp hj).1, zero j hj, sub_self]

theorem power : StarPower F b ν where
  pos := g.pos
  twins _ := g.twins
  fin := g.poly.fin
  frozen B t w := by
    obtain ⟨T, h⟩ := cold_exists g t w
    exact ⟨T, fun d e => DC.pure_iff.mpr ⟨h d e, (g.range t d).2⟩⟩
  tagged B t d p hp := by
    obtain ⟨l, leg, cut, pay, used, fee⟩ :=
      arcs_price P b (fun m => t.root (t.sub m)) t.c
    let x : Axle K := ⟨l, B.twist d⟩
    have s : Spoke P b B.i B.leaves x := spoke P t d leg pay used
    have prod : ∏ j ∈ B.out, (-(P.bed b).w x.d j) =
        ∏ j ∈ B.out, ((B.p j).mass - b j) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      simp [x, spoke_leaf P t d (Finset.mem_sdiff.mp hj).1]
    have slot : ((x.tag B.i p).slot F) = B.tag F d p := by
      rw [Axle.slot_tag, show x.l.cuts = B.cut from cut]
    have leaves : B.leaves \ x.pay = B.out := by rw [show x.pay = _ from pay]; rfl
    have h := s.tag g hp
    rw [slot, leaves, prod, Axle.rate, show x.l = l from rfl, fee] at h
    refine ⟨h.1, h.2.trans (congrArg ENNReal.ofReal ?_)⟩
    rw [Bunch.weight, scale, Bunch.axes]
    ring

end Wheel
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
