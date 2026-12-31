module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Sun
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Draw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Bud
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Orchard
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Sprout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.Profile.Maximal

/-!
# Harvest: budding and slot recovery
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped ENNReal

namespace Slots

open TimeGroup _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {P Q R : Chart G ι} {z : TimeGroup G}
variable {X Y F : Profile G} {x y : Cut S}
variable [LinearOrder ι] {j : ι}

private lemma minimal {w : Profile G → ℝ} (k : Potential w) (X : Profile G) :
    ∃ F ≤ X, w F = w X ∧ ∀ Y : Profile G, Y ≤ F → Y.mass < F.mass → w Y < w F := by
  have t {f : ℕ → Profile G} {x} (e : ∀ n, w (f n) = w X)
      (l : ∀ n, x ≤ f n) (t : Tendsto f atTop (𝓝 x)) : w x = w X := by
    refine le_antisymm ((k.mono (l 0)).trans_eq (e 0)) ?_
    have b n := k.lip (l n)
    simp only [e] at b
    have c := ge_of_tendsto' (((Profile.continuous_mass.tendsto _).comp t).sub_const x.mass) b
    linarith only [c]
  obtain ⟨F,l,e,m⟩ := Profile.mass_minimal (B := X) (P := fun y => w y = w X)
    rfl (fun _ g l _ => t g l)
  exact ⟨F,l,e,fun Y h s => (k.mono h).lt_of_ne
    (fun v => s.not_ge (m Y h (v.trans e)))⟩

omit [LinearOrder ι] in
lemma MDS.growing (m : A.MDS) (hx : (A.obj P).Has x) (j : ι) (X : Profile G) :
    ∃ F ≤ X, A.filled P x (.single j F) = A.filled P x (.single j X) ∧ A.Growing P x j F :=
  minimal (m.filled_potential hx j) X

omit [LinearOrder ι] in
lemma MDS.modest (m : A.MDS) (p : Pack)
    (j : ι) (w : X.mass ≤ p.size) :
    (A.slot p.chart (.single j X)).gap x =
      X.mass - A.filled p.chart x (.single j X) := by
  have e := MDS.split A p.chart x (.single j X)
  simp [m.size_slot,w.trans (le_max_left ..)] at e
  exact eq_sub_of_add_eq e

lemma Summer.bud {h : ι → S.Gauge} (s : ∀ j, A.Summer (h j) j) :
    A.Bud h := by
  intro j p q X Y k r t sep hw hy hk hr ht rx ty
  have m := (s j).mds
  have h2 : k ≤ 2*k := by linarith
  have k2 := hk.le.trans h2
  obtain ⟨x,u,_,_,g⟩ := prize_budget m (s j).mobile k2 hk.le le_rfl h2 hr (by simpa using hw.le) rx
  obtain ⟨y,n,hty,v,_⟩ := prize_budget m (s j).mobile hk.le k2 h2 le_rfl ht (by simpa using hy.le) ty
  obtain ⟨F,f,e,grow⟩ := m.growing u.has j X
  refine ⟨F,y,f,?_,hty,?_,?_⟩
  · rw [m.modest p j hw.le,← e] at g
    have w := Cut.gap_nonneg (A.slot p.chart (.single j F)) (Cut.copies p.keys x)
    rw [m.modest p j ((Profile.mass_le_mass f).trans hw.le)] at w
    exact (mul_le_mul_of_nonneg_left (by linarith only [w]) hk.le).trans g
  · simpa using v
  intro z fit le
  refine copies_cover ((s j).sun (p.fresh_chart _) (q.fresh_chart _) sep u ?_ hk
    (by simpa using fit) (by simpa using hy) le f grow)
  rw [show 2*k-k=k by ring,show k+k=2*k by ring]
  exact n

omit [LinearOrder ι] in
lemma Growing.mono (g : A.Growing P x j F) (m : A.MDS) (le : x ≤ y) :
    A.Growing P y j F := by
  intro Y h s
  have l := (Finsupp.single_le_single (i := j)).mpr h
  by_contra! e
  have k := Ivl.eq_of_le_of_size_ge (inf_le_inf_right y (m.slot_mono P l)) e
  apply (g Y h s).ne
  rw [filled,filled,← inf_of_le_right le,← inf_assoc, k,inf_assoc]

omit [LinearOrder ι] in
private lemma growing_cover (m : A.MDS) {p : Pack}
    (l : x ≤ A.slot p.chart (.single j X)) (pos : 0 < x.rk) (w : X.mass ≤ p.size) :
    ∃ F ≤ X, x ≤ A.slot p.chart (.single j F) ∧ 0 < F.mass ∧
      A.Growing p.chart x j F := by
  have hx : (A.obj p.chart).Has x :=
    ⟨by rw [m.obj_chart]; exact bot_le, l.trans (m.has_slot ..).2⟩
  obtain ⟨F,f,e,g⟩ := m.growing hx j X
  have k := Cut.gap_nonneg (A.slot p.chart (.single j F)) x
  rw [m.modest p j ((Profile.mass_le_mass f).trans w),e] at k
  rw [filled,inf_of_le_right l,m.obj_chart] at k
  rw [filled,filled,inf_of_le_right l] at e
  exact ⟨F,f,(Ivl.eq_of_le_of_size_ge inf_le_right e.ge).symm.trans_le inf_le_left,
    pos.trans_le (by simpa using k), g⟩

/-- `stabilization:recovery` in a summer. -/
lemma Summer.sharp_recover {h : S.Gauge} (s : A.Summer h j)
    {p q : Pack} (sep : p.wire ≠ q.wire)
    (hd : X.mass < q.size) (he : X.mass < p.size - q.size)
    (l : x ≤ A.atPack p (.single j X)) (r : 0 < x.rk)
    {b : ℝ} (hb : 0 ≤ b) (cost : h.cut x ≤ ENNReal.ofReal (b * x.rk)) :
    ∃ F ≤ X, 0 < F.mass ∧
      h.cut (A.atPack q (.single j F)) ≤ ENNReal.ofReal (b * F.mass) := by
  rw [← A.slot_chart] at l
  obtain ⟨W,lw,rw,spr⟩ := Space.Gauge.sprout r hb cost
  obtain ⟨F,f,cover,pos,grow⟩ := growing_cover s.mds (lw.trans l) rw (by linarith [q.size_pos])
  refine ⟨F,f,pos,?_⟩
  have le := Profile.mass_le_mass f
  rw [← show (A.atPack q (.single j F)).rk = F.mass from
    by simp [s.mds.rk_atPack,(le.trans_lt hd).le], ← A.slot_chart]
  refine ge_of_tendsto (ENNReal.tendsto_ofReal
    ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi b))).mul_const _)) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : b < c)
  obtain ⟨d,d₀,d₁⟩ := exists_between hc
  have hδ := sub_pos.mpr d₁
  have k := hb.trans hc.le
  apply Space.Gauge.cheap_of_soft k
  intro a ha
  obtain ⟨u,m⟩ := prize_pack s.mds s.mobile h (add_nonneg ha hδ.le) (hb.trans d₀.le) p (.single j F)
  obtain ⟨v,n⟩ := prize_pack s.mds s.mobile h ha k q (.single j F)
  refine ⟨_,n.opt,?_⟩
  nth_rw 1 [← Profile.zoom_one F]
  refine s.sun (Y := F) (p.fresh_chart _) (q.fresh_chart _) sep m ?_
    hδ ?_ ?_ ?_ le_rfl (grow.mono s.mds (spr.le hb d₀ m.opt cover))
  · simpa [add_comm d] using n
  · simpa using (lt_sub_iff_add_lt.mp (le.trans_lt he))
  · simpa using le.trans_lt hd
  · simp

lemma Summer.recover {h : S.Gauge} (s : A.Summer h j)
    {p q : Pack} (sep : p.wire ≠ q.wire)
    (hd : X.mass < q.size) (he : X.mass < p.size - q.size)
    (l : x ≤ A.atPack p (.single j X)) (r : 0 < x.rk) (cost : h.cut x ≠ ∞) :
    ∃ F ≤ X, 0 < F.mass ∧ h.cut (A.atPack q (.single j F)) ≠ ∞ := by
  let b := (h.cut x).toReal / x.rk
  obtain ⟨F,f,pos,k⟩ := s.sharp_recover sep hd he l r
    (show 0 ≤ b by unfold b; positivity)
    (by unfold b; rw [div_mul_cancel₀ _ r.ne',ENNReal.ofReal_toReal cost])
  exact ⟨F,f,pos,ne_top_of_le_ne_top ENNReal.ofReal_ne_top k⟩

end Slots
open _root_.Filter

lemma Forum.summer [Zoom] [ZoomGeometry] [SurveyTheory] [Visibility]
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Space} [Replay S 1] (T : Forum G ℝ S)
    (h : Sat S) (w : T.Weak) (d : T.Indisc) (j : ℝ) :
    T.slots.Summer (T.gauge j) j := by
  have esc : Tendsto (fun i => -(zCount i : ℝ)) thinU.f atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp tendsto_zCount)
  exact (SurveyTheory.survey T w d).summer h esc (T.period j)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
