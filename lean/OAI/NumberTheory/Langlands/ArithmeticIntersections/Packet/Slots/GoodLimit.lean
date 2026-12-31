module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.ArrowAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PlaybackMore

/-!
# Compactness for good arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Topology

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}

/-- A single clip on infinitely many epochs tests goodness. -/
lemma Horizontal.good_of_clip [Uncountable ι] (h : A.Extensible)
    (ha : A.Horizontal P Q a) (hp : 0 < P.width) {f : Profile G}
    (hf : 0 < f.mass) (hq : f.mass ≤ Q.width)
    {E : Set ι} (he : E.Infinite)
    (hfill : ∀ i ∈ E, a.image (A.slot P (Finsupp.single i f)) =
      A.slot Q (Finsupp.single i f)) : A.Good P Q a := by
  classical
  apply ha.good_of_largeEpic h.mds
  intro L
  obtain ⟨F,hF⟩ := MP.exists_mass G ι (le_max_right L 0)
  obtain ⟨R,hR⟩ := Chart.exists_width G ι (P.width + F.mass)
  obtain ⟨T,hT⟩ := Chart.exists_width G ι (Q.width + F.mass)
  have hr : F.mass < R.width := by linarith
  have ht : F.mass < T.width := by linarith
  obtain ⟨b,hb,e⟩ := h.translate hr ht (by simp [hR]) (by simp [hT]) ha
  refine ⟨R,T,b,F, by rw [hF]; exact le_max_left .., hR,hT,hb,⟨hb.hom,?_⟩,e⟩
  have aux (n : ℕ) : ∃ X : MP G ι, X.mass = n * f.mass ∧ A.slot T X ≤ b.ran := by
    induction n with
    | zero =>
      exact ⟨0,by simp,by rw [A.slot_zero]; exact hb.hom.rel.has_ran.1⟩
    | succ n ih =>
      obtain ⟨X,hx,hrx⟩ := ih
      obtain ⟨i,hi,hi'⟩ := he.exists_notMem_finset (X.support ∪ F.support)
      simp only [Finset.mem_union, not_or] at hi'
      refine ⟨X + Finsupp.single i f, by simp [hx,add_mul],?_⟩
      have hs : A.deficit R T b (Finsupp.single i f) ≤ 0 := by
        rw [← hb.deficit_res h.mds (MP.disjoint_single hi'.2 f)
            (by rw [MP.mass_single]; linarith), ← e.deficit ha, deficit,hfill i hi,h.mds.size_slot,
            MP.mass_single,min_eq_right (hq.trans (le_max_left ..)), sub_self]
      rw [h.mds.slot_add T (MP.disjoint_single hi'.1 f), ← hb.full_of_deficit h.mds hs]
      exact sup_le hrx (Cut.image_le_ran ..)
  obtain ⟨n,hn⟩ := exists_nat_gt (T.width / f.mass)
  obtain ⟨X,hx,hrx⟩ := aux n
  rw [(h.mds.slot_full T).mpr (by rw [hx]; exact ((div_lt_iff₀ hf).mp hn).le)] at hrx
  exact le_antisymm hb.hom.rel.ran_le hrx

lemma MDS.play_slot (h : A.MDS) (pf : PlayFilter S)
    {F : ZIdx → MP G ι} (hl : Tendsto (fun i => (F i).mass) thinU.f (𝓝 0))
    (Q : Chart G ι) (X : MP G ι) :
    ∀ᶠ p in pf.f, p.Plays (fun i => A.slot (Q.cut (F i)) X) (A.slot Q X) := by
  simp only [A.slot_cut]
  have hm : Tendsto (fun i => (F i + X).mass) thinU.f (𝓝 X.mass) := by
    simpa using hl.add_const X.mass
  have hf : Framed (fun i => A.slot Q (F i + X)) :=
    .of_le fun _ => (h.has_slot ..).2
  filter_upwards [pf.ev_exists hf,pf.ev_constI (A.obj Q),pf.ev_const (A.slot Q X)]
    with p hy hp hx
  obtain ⟨y,hy⟩ := hy
  have he : A.slot Q X = y := by
    apply Ivl.eq_of_le_of_size_ge (I := A.obj Q)
    · exact hx.le hy (Eventually.of_forall fun _ => h.slot_mono Q le_add_self)
    · refine (tendsto_nhds_unique (hp.size hy) ?_).le
      simp only [h.size_slot]
      exact tendsto_const_nhds.min hm
  exact he ▸ hy

variable [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h

/-- Play good arrows while targets converge by tiny cuts. -/
lemma Scene.play_good (pf : PlayFilter S) (hp : 0 < P.width) (hq : 0 < Q.width)
    {F : ZIdx → MP G ι} (hl : Tendsto (fun i => (F i).mass) thinU.f (𝓝 0))
    {f : ZIdx → Cut S} (ha : ∀ i, A.Good P (Q.cut (F i)) (f i)) :
    ∀ᶠ p in pf.f, ∃ x, p.Plays f x ∧ A.Good P Q x := by
  obtain ⟨c,hc⟩ := exists_profile_mass G hq.le
  have hn := Set.countable_iUnion (fun i => (ha i).countable h)
  have hi {J : Set ι} (hc : J.Countable) : Jᶜ.Infinite := infinite_of_countable_compl (by simpa)
  obtain ⟨E,hE,hec,hei⟩ := (hi hn).exists_subset_countable_infinite
  obtain ⟨T,ht,htc⟩ := h.toSeams.tests
  have slots (X) := (pf.ev_const (A.slot P X)).and (h.mds.play_slot pf hl Q X)
  have hf : Framed f :=
    .of_le (x := ((A.obj P).prod (A.obj Q)).hi) fun i => (ha i).hom.rel.2
  have hlo := h.mds.play_slot pf hl Q 0
  simp only [slot_zero] at hlo
  filter_upwards [pf.ev_exists hf,pf.ev_constI (A.obj P),pf.ev_const (A.obj Q).hi,hlo,
      ((eventually_countable_ball htc).mpr fun X _ => slots X),
      ((eventually_countable_ball hec).mpr fun i _ => slots (Finsupp.single i c))]
    with p hx hP hhi hlo hslots hclip
  obtain ⟨x,hx⟩ := hx
  have hQ : p.PlaysI (fun i => A.obj (Q.cut (F i))) (A.obj Q) := ⟨hlo,hhi⟩
  have hx' := ht.horizontal (hx.hom hP hQ (Eventually.of_forall fun i => (ha i).hom)) fun X hX =>
    (hx.image (hslots X hX).1).le (hslots X hX).2
      (Eventually.of_forall fun i => (ha i).horizontal.slot_le X)
  refine ⟨x,hx,hx'.good_of_clip h.extensible hp (hq.trans_eq hc.symm) hc.le hei fun j hj =>
    (hx.image (hclip j hj).1).eq (hclip j hj).2 (Eventually.of_forall fun i => ?_)⟩
  have : A.OntoAt P (Q.cut (F i)) (f i) j := by
    by_contra hj'
    exact hE hj (Set.mem_iUnion.mpr ⟨i,hj'⟩)
  exact this c

/-- If a kernel constraint can be met by good arrows into widths
approaching Q from below, then it can be met into Q itself. -/
lemma Scene.good_limit (hp : 0 < P.width) (hq : 0 < Q.width) {X : Cut S}
    (hw : ∀ d < Q.width, ∃ R a, d < R.width ∧ R.width ≤ Q.width ∧
      A.Good P R a ∧ X ≤ a.ker) :
    ∃ a, A.Good P Q a ∧ X ≤ a.ker := by
  have aux i : ∃ (F : MP G ι) (a : Cut S), F.mass ≤ zMass i ∧
      A.Good P (Q.cut F) a ∧ X ≤ a.ker := by
    obtain ⟨R,a,hr,hle,ha,hx⟩ := hw (Q.width - zMass i) (sub_lt_self _ (zMass_pos i))
    obtain ⟨F,hf⟩ := MP.exists_mass G ι (sub_nonneg.mpr hle)
    have e : R.width = (Q.cut F).width := by rw [Chart.width_cut,hf,sub_sub_cancel]
    obtain ⟨u,hu⟩ := h.exists_iso e
    exact ⟨F,_,by linarith,ha.seq_hiso hu,hx.trans (Cut.ker_le_seq ..)⟩
  choose F a hf ha hx using aux
  have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_zMass
    (fun i => MP.mass_nonneg (F i)) hf
  let pf := h.sat.play
  obtain ⟨p,hX,b,hb,bgood⟩ := ((pf.ev_const X).and (h.play_good pf hp hq hl ha)).exists
  exact ⟨_,bgood,hX.le hb.ker (Eventually.of_forall hx)⟩

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
