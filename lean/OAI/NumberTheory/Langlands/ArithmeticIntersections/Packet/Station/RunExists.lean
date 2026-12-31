module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.WordUL
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.PaysUL
import OAI.NumberTheory.Langlands.HeightULBasic

/-!
# Running a station along any plan
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

variable (A : Station G ℤ K) (P : Plan ι) {L : WordKit} (Q : WordUL P.u K L)

theorem Plan.ne {i j : ι} (h : i ≠ j) :
    ∀ᶠ k in P.u.f, P.pos k i ≠ P.pos k j :=
  h.lt_or_gt.elim (fun t => (P.lt t).mono fun _ => ne_of_lt)
    (fun t => (P.lt t).mono fun _ => ne_of_gt)

private theorem horizon_good {j i : ι} (h : i < j) (c : Cell G) {d : ℝ} (hd : 0 ≤ d) :
    ∃ V : L.Window, V.scale = c.area * d ∧ ∀ X,
      Nonempty ((Q.atWord X).WindowUL
        (fun k => A.horizon (P.pos k j) (P.pos k i) c d X) (V X)) :=
  Q.exists_window _ (tendsto_const_nhds.congr' <|
    (P.lt h).mono fun _ hk => (A.scale hk c hd).symm)

private theorem horizon_any (j i : ι) (c : Cell G) (d : ℝ) :
    ∃ V : L.Window, i < j → 0 ≤ d → V.scale = c.area * d ∧ ∀ X,
      Nonempty ((Q.atWord X).WindowUL
        (fun k => A.horizon (P.pos k j) (P.pos k i) c d X) (V X)) := by
  by_cases h : i < j ∧ 0 ≤ d
  · obtain ⟨V, hv⟩ := horizon_good A P Q h.1 c h.2
    exact ⟨V, fun _ _ => hv⟩
  · obtain ⟨V, _⟩ := Q.exists_window (fun _ => A.horizon 0 0 c d) tendsto_const_nhds
    exact ⟨V, fun x y => (h ⟨x,y⟩).elim⟩

private theorem budget (j : ι) {κ : Type} [Fintype κ]
    (i : κ → ι) (c : κ → Cell G) (d : κ → ℝ)
    (hi : ∀ k, i k < j) (hd : ∀ k, 0 ≤ d k)
    (hc : Pairwise fun k l => i k = i l → Disjoint (c k).set (c l).set) :
    ∀ᶠ k in P.u.f, (A.gauge (P.pos k j)).Pays (fun _ => 1)
      (fun l => A.horizon (P.pos k j) (P.pos k (i l)) (c l) (d l)) := by
  have hn (l m : κ) : ∀ᶠ k in P.u.f,
      P.pos k (i l) = P.pos k (i m) → i l = i m := by
    by_cases h : i l = i m
    · exact .of_forall fun _ _ => h
    · exact (P.ne h).mono fun _ t e => (t e).elim
  filter_upwards [eventually_all.2 (fun l => P.lt (hi l)),
    eventually_all.2 (fun l => eventually_all.2 (hn l))] with k t u
  exact A.pays _ _ c d t hd (fun _ _ h e => hc h (u _ _ e))

include Q in
private theorem exists_here : ∃ B : Station G ι L, Nonempty (A.Run P B) := by
  choose w hw using horizon_any A P Q
  let R {i j} (h : i < j) (c : Cell G) {d : ℝ} (hd : 0 ≤ d) (X : Word) :=
    ((hw j i c d h hd).2 X).some
  choose g hg using fun i => Q.exists_height (fun k => A.gauge (P.pos k i))
  let s (n : ℕ) (f : MP G ι) :=
    (Q.atWord (stationWord n)).cls (fun k => A.slot n (f.mapDomain (P.pos k)))
  have single (n i) (f : Profile G) : s n (.single i f) =
      (Q.atWord (stationWord n)).cls (fun k => A.slot n (.single (P.pos k i) f)) := by
    simp [s, Finsupp.mapDomain_single]
  refine ⟨{ gauge := g
            good := A.good
            fine := A.fine
            horizon := w
            scale := fun h c _ hd => (hw _ _ c _ h hd).1
            rect := ?_
            depth := ?_
            pays := ?_
            slot := s
            fresh := ?_
            early := ?_
            late := ?_
            weak := ?_ }, ⟨⟨Q, hg, @R, rfl, fun _ _ => rfl⟩⟩⟩
  · intro i j h c d hd
    exact Q.rect _ _ (R h c hd) ((P.lt h).mono fun _ hk => A.rect hk c hd)
  · intro i j h c a b ha hb X
    exact RankUL.WindowUL.depth (R h c ha X) (R h c hb X) (R h c (add_nonneg ha hb) X)
      ((P.lt h).mono fun _ hk => A.depth hk c ha hb X)
  · intro j κ _ i c d hi hd hc X
    exact (hg j X).pays (fun l => R (hi l) (c l) (hd l) X) (fun _ => tendsto_const_nhds)
      ((budget A P j i c d hi hd hc).mono fun _ hk => hk X)
  · intro n f i j h
    rw [single]
    exact le_antisymm ((hg j _).le _ (tendsto_const_nhds.congr'
      ((P.lt h).mono fun _ hk => (A.fresh n f hk).symm))) bot_le
  · intro i j h n t u a ht hu gt gu c d hd hm
    let r := R h c hd.le (stationWord n)
    rw [single, single, ← r.cls_sp, ← r.cls_sp]
    exact r.toRankUL.cls_le ((P.lt h).mono fun _ hk => A.early hk n t u ht hu gt gu c hd hm)
  · intro i j h n t u a ht hu gt gu c d hd hm
    let r := R h c hd.le (stationWord n)
    rw [single, single, ← r.cls_sp, ← r.cls_sp]
    exact r.toRankUL.cls_le ((P.lt h).mono fun _ hk => A.late hk n t u ht hu gt gu c hd hm)
  · intro n c hc ε hε
    filter_upwards [A.weak n c hc ε hε] with a t
    intro i
    choose x hx hx' using fun k => t (P.pos k i)
    rw [single]
    refine ⟨(Q.atWord _).cls x, ?_, (hg i _).le_of_le x tendsto_const_nhds (.of_forall hx')⟩
    simp only [RankPP.dist_eq] at hx ⊢
    exact le_of_tendsto' (((Q.atWord (stationWord n)).tendsto_dist
      (fun k => A.slot n (.single (P.pos k i) (c.strip a))) x).const_mul _) hx

theorem exists_run : ∃ (L : WordKit) (B : Station G ι L), Nonempty (A.Run P B) := by
  obtain ⟨L, ⟨Q⟩⟩ := WordUL.exists_kit P.u K
  exact ⟨L, exists_here A P Q⟩

theorem Plan.injOn {s : Set ι} (hs : s.Finite) :
    ∀ᶠ k in P.u.f, s.InjOn (P.pos k) := by
  have := hs.to_subtype
  have h (i j : s) : ∀ᶠ k in P.u.f, P.pos k i = P.pos k j → (i:ι) = j := by
    by_cases h : (i:ι) = j
    · exact .of_forall fun _ _ => h
    · exact (P.ne h).mono fun _ t e => (t e).elim
  exact (eventually_all.2 (fun i => eventually_all.2 (h i))).mono
    fun _ t _ hi _ hj => t ⟨_,hi⟩ ⟨_,hj⟩

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem Plan.mapDomain_sup (f g : MP G ι) :
    ∀ᶠ k in P.u.f, (f ⊔ g).mapDomain (P.pos k) =
      f.mapDomain (P.pos k) ⊔ g.mapDomain (P.pos k) := by
  let s : Set ι := (f ⊔ g).support
  have hf : ↑f.support ⊆ s := Finsupp.support_mono le_sup_left
  have hg : ↑g.support ⊆ s := Finsupp.support_mono le_sup_right
  filter_upwards [P.injOn (Finset.finite_toSet _ : s.Finite)] with k inj
  ext1 j
  rw [Finsupp.sup_apply]
  by_cases h : j ∈ P.pos k '' s
  · obtain ⟨i, hi, rfl⟩ := h
    rw [Finsupp.mapDomain_apply' s _ (Subset.refl _) inj hi,
        Finsupp.mapDomain_apply' s _ hf inj hi, Finsupp.mapDomain_apply' s _ hg inj hi]
    rfl
  · rw [Finsupp.mapDomain_of_not_mem_image_support h,
        Finsupp.mapDomain_of_not_mem_image_support (fun t => h (Set.image_mono hf t)),
        Finsupp.mapDomain_of_not_mem_image_support (fun t => h (Set.image_mono hg t)), sup_idem]

variable {A P}

theorem Run.mds {B : Station G ι L} (R : A.Run P B) (h : A.MDS) : B.MDS := by
  constructor
  · intro n f g
    rw [← R.slot, ← R.slot, ← R.slot, ← (R.atWord _).cls_sup]
    exact (R.atWord _).cls_congr <| (P.mapDomain_sup f g).mono fun k hk => by rw [hk, h.sup]
  · intro n f
    rw [← R.slot]
    refine tendsto_nhds_unique (((R.atWord _).tendsto_len _).const_mul _) ?_
    simp only [h.len, MP.mass_mapDomain]
    exact tendsto_const_nhds

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
