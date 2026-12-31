module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.PolyRoom

/-!
# Non-uniform size bounds

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-! ## Individual bunch bounds -/

section

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma small_self (B : Bunch K) (b : ℕ → ℝ) :
    ∃ C m, C.Finite ∧ B.Small b C m := by
  let C := B.c '' (B.paid : Set ℕ) ∪ B.p '' (B.leaves : Set ℕ)
  obtain ⟨M,hM⟩ := (B.axes.finite_toSet.image b).bddAbove
  exact ⟨C, max (B.leaves.card : ℝ) M,
    (B.paid.finite_toSet.image _).union (B.leaves.finite_toSet.image _),
    le_max_left ..,
    fun j hj => (hM (Set.mem_image_of_mem _ hj)).trans (le_max_right ..),
    fun j hj => .inl ⟨j,hj,rfl⟩, fun j hj => .inr ⟨j,hj,rfl⟩⟩

lemma charge_deeper (d : Holes) (T : ℝ) (h : charge d ≤ T) :
    ∃ e, d ≤ e ∧ charge e = T := by
  let v : VPlace := Classical.ofNonempty
  exact ⟨d + Finsupp.single v (T - charge d),
    le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (sub_nonneg.mpr h)),
    by rw [map_add, charge_single]; ring⟩

lemma charge_lower (d : Holes) (T : ℝ) (h : T ≤ charge d) :
    ∃ e, e ≤ d ∧ charge e = T := by
  obtain ⟨e, he, eq⟩ := charge_deeper (-d) (-T) (by simpa)
  exact ⟨-e, by simpa using neg_le_neg he, by simp [eq]⟩

lemma star_hot {E : Point} {F : Fabric E.R (Paint K)} {b : ℕ → ℝ} {ν : ℝ}
    (star : StarPower F b ν) {B : Bunch K} (g : B.Closed b) :
    ∃ T, ∀ d, charge d ≤ -T → (B.sx F d).Pure B.out.card := by
  obtain ⟨C,m,h,s⟩ := small_self B b
  obtain ⟨T,r⟩ := star.fin C m h
  exact ⟨T,r.hot _ g s⟩

end

/-! ## Packing finite seam sets -/

section

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma tray_covers {C : Set (Seam K)} (fin : C.Finite) :
    ∃ U : OpenNormalSubgroup K, ∃ L, 1 ≤ L ∧
      ∀ p ∈ C, Bud p → p.InBox L ∧ p.Level U := by
  induction C, fin using Set.Finite.induction_on with
  | empty => exact ⟨coarse K,1,le_rfl,by simp⟩
  | @insert p C _ _ ih =>
    obtain ⟨U,L,hL,H⟩ := ih
    by_cases g : Bud p
    · obtain ⟨L',l⟩ := Seam.exists_box g.2
      obtain ⟨U',u⟩ := p.exists_level
      refine ⟨U ⊓ U', max L L', hL.trans (le_max_left ..), ?_⟩
      rintro q (rfl | h) b
      · exact ⟨l.mono (le_max_right ..),u.mono inf_le_right⟩
      · exact ⟨(H q h b).1.mono (le_max_left ..),(H q h b).2.mono inf_le_left⟩
    exact ⟨U,L,hL,by rintro q (rfl|h); exact fun b => (g b).elim; exact H _ h⟩

lemma tray_finite (b : ℕ → ℝ) {C : Set (Seam K)} (fin : C.Finite) (m : ℝ) :
    ∃ U : OpenNormalSubgroup K, ∃ L, 1 ≤ L ∧
      ∀ k : ℕ, ∃ M, 1 ≤ M ∧
      ∀ B : Bunch K, B.Closed b → B.Small b C m → B.Small b (tray U L k M) M := by
  obtain ⟨U,L,hL,H⟩ := tray_covers fin
  refine ⟨U,L,hL,fun k => ?_⟩
  obtain ⟨w,hw⟩ := (fin.image fun p => p.weight k).bddAbove
  let M := max (max m 1) w
  have hm : m ≤ M := (le_max_left ..).trans (le_max_left ..)
  have cover p (hp : p ∈ C) (g : Bud p) : p ∈ tray U L k M :=
    ⟨(H p hp g).1,(H p hp g).2,
      (hw (Set.mem_image_of_mem _ hp)).trans (le_max_right ..)⟩
  refine ⟨M,(le_max_right ..).trans (le_max_left ..),?_⟩
  rintro B h ⟨a,l,r,s⟩
  exact ⟨a.trans hm, fun j hj => (l _ hj).trans hm,
    fun j hj => cover _ (r _ hj) (h.c _ hj), fun j hj => cover _ (s _ hj) (h.p _ hj)⟩

lemma tray_single {b : ℕ → ℝ} {B : Bunch K} (g : B.Closed b) :
    ∃ U : OpenNormalSubgroup K, ∃ L, 1 ≤ L ∧
      ∀ k, ∃ M, 1 ≤ M ∧ B.Small b (tray U L k M) M := by
  obtain ⟨C,m,hc,s⟩ := small_self B b
  obtain ⟨U,L,hL,H⟩ := tray_finite b hc m
  refine ⟨U,L,hL,fun k => ?_⟩
  obtain ⟨M,h,f⟩ := H k
  exact ⟨M,h,f _ g s⟩

lemma PolyRoom.fin {E : Point} {F : Fabric E.R (Paint K)} {b}
    (r : PolyRoom F b) (C : Set (Seam K)) (m : ℝ) (hc : C.Finite) :
    ∃ T, Room F b C m T := by
  obtain ⟨U,L,hL,H⟩ := tray_finite b hc m
  obtain ⟨k,a,_,p⟩ := r U L hL
  obtain ⟨M,h,f⟩ := H k
  exact ⟨_,room_of_smaller (p M h) le_rfl f⟩

end

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
