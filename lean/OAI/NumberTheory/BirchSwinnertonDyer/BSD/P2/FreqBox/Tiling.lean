module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Frequency

/-!
# Tiling anchors by boxes with specified refinement or smallness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped Classical

namespace BSD.P2.FreqBox

variable {F : Level} {P : Pole}

private lemma exists_tile (ha : P.IsAnchor) (c : Cell) (hc : c.F = F)
    (hp : 0 < P c.center) (hd : c.dur ≤ 0.54) :
    ∃ i : Tile F, i.cell = c ∧ i.slot.h = P c.center := by
  cases c with
  | place =>
    exact False.elim (hp.ne' (ha _))
  | time t =>
    subst F
    exact ⟨⟨⟨t.a,t.b,_,t.lt,hd,hp⟩,t.g⟩, rfl, rfl⟩

private lemma ofPartition {s : Finset Cell} (hs : Cell.Partition s F)
    (hd : ∀ c ∈ s, c.dur ≤ 0.54) (h0 : 0 ≤ P) (ha : P.IsAnchor) (hp : P.Adapted s) :
    ∃ t : Finset (Tile F), Tiling t P ∧ ∀ i ∈ t, i.cell ∈ s ∧ i.slot.h = P i.cell.center := by
  let s' := s.filter (fun c => 0 < P c.center)
  have ex (c : Cell) (hc : c ∈ s') := exists_tile ha c (hs.level c (Finset.mem_filter.mp hc).1)
    (Finset.mem_filter.mp hc).2 (hd _ (Finset.mem_filter.mp hc).1)
  let : Nonempty (Tile F) := ⟨⟨Classical.ofNonempty, 1⟩⟩
  choose! i hic hih using ex
  refine ⟨s'.image i, ⟨?_,?_⟩, ?_⟩
  · intro a ha b hb hne
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
    rw [Tile.apart_iff, hic c hc, hic d hd]
    exact hs.disjoint (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1
      (fun h => hne (congrArg i h))
  · rw [Finset.sum_image]
    swap
    · intro c hc d hd he
      exact (hic c hc).symm.trans ((congrArg Tile.cell he).trans (hic d hd))
    rw [show ∑ c ∈ s', (i c).pole = ∑ c ∈ s', P c.center • c.pole from
      Finset.sum_congr rfl fun c hc => by rw [Tile.pole_eq, hic c hc, hih c hc]]
    apply (hp.expand hs).trans
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro c hc hc'
    have h : P c.center = 0 :=
      (not_lt.mp (fun h => hc' (Finset.mem_filter.mpr ⟨hc,h⟩))).antisymm (h0 _)
    rw [h, zero_smul]
  · intro a ha
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    rw [hic c hc]
    exact ⟨(Finset.mem_filter.mp hc).1,hih c hc⟩

theorem exists_tiling_small (h0 : 0 ≤ P) (ha : P.IsAnchor) (hp : P.AtLevel F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Tile F), Tiling t P ∧ ∀ i ∈ t, i.slot.μ ≤ δ := by
  obtain ⟨r, hr, hb⟩ := P.exists_bound
  have hr' := add_pos_of_nonneg_of_pos hr zero_lt_one
  obtain ⟨s,hs,hp',hd⟩ := Pole.exists_partition_level {P} F (by simpa)
    (lt_min (show (0:ℝ) < 0.54 by norm_num) (div_pos hδ hr'))
  obtain ⟨t,ht,ht'⟩ := ofPartition hs (fun c hc => (hd c hc).trans (min_le_left ..))
    h0 ha (hp' P (Finset.mem_singleton_self _))
  refine ⟨t,ht,fun i hi => ?_⟩
  have hlen : i.slot.len ≤ δ / (r+1) := (hd _ (ht' i hi).1).trans (min_le_right ..)
  have hh : i.slot.h ≤ r + 1 :=
    (ht' i hi).2.trans_le ((abs_le.mp (hb _)).2.trans (le_add_of_nonneg_right zero_le_one))
  exact (mul_le_mul_of_nonneg_right hh i.slot.len_pos.le).trans ((le_div_iff₀' hr').mp hlen)

theorem exists_tiling (h0 : 0 ≤ P) (ha : P.IsAnchor) (hp : P.AtLevel F) :
    ∃ t : Finset (Tile F), Tiling t P := by
  obtain ⟨t,ht,-⟩ := exists_tiling_small h0 ha hp zero_lt_one
  exact ⟨t,ht⟩

theorem exists_tiling_under (h0 : 0 ≤ P) (ha : P.IsAnchor) (hp : P.AtLevel F)
    (u : Finset Pole) (hu : ∀ Q ∈ u, 0 ≤ Q ∧ Q.AtLevel F)
    (cover : ∀ x, 0 < P x → ∃ Q ∈ u, P x ≤ Q x) :
    ∃ t : Finset (Tile F), Tiling t P ∧ ∀ i ∈ t, ∃ Q ∈ u, i.pole ≤ Q := by
  obtain ⟨s,hs,had,hd⟩ := Pole.exists_partition_level (insert P u) F
    ((Finset.forall_mem_insert _ _ _).mpr ⟨hp, fun Q h => (hu Q h).2⟩)
    (show (0:ℝ) < 0.54 by norm_num)
  obtain ⟨t,ht,ht'⟩ := ofPartition hs hd h0 ha (had _ (Finset.mem_insert_self ..))
  refine ⟨t,ht,fun i hi => ?_⟩
  obtain ⟨hic,he⟩ := ht' i hi
  obtain ⟨Q,hQ,h⟩ := cover i.cell.center (he ▸ i.slot.pos)
  refine ⟨Q,hQ,fun x => ?_⟩
  by_cases hx : x ∈ i.cell.set
  · rw [Tile.pole_eq, Pole.smul_apply, Cell.pole_apply_mem _ hx, mul_one, he,
      (had _ (Finset.mem_insert_of_mem hQ)).constant _ hic _ hx]
    exact h
  · rw [i.pole_zero hx]
    exact (hu Q hQ).1 x

theorem Tile.split_sup (a : Tile F) {P Q : Pole}
    (hP : 0 ≤ P) (hPF : P.AtLevel F) (hQ : 0 ≤ Q) (hQF : Q.AtLevel F)
    (hle : a.pole ≤ P ⊔ Q) :
    ∃ t : Finset (Tile F), Tiling t a.pole ∧ ∀ i ∈ t, i.pole ≤ P ∨ i.pole ≤ Q := by
  simpa using exists_tiling_under a.pole_nonneg a.isAnchor_pole a.atLevel_pole {P,Q}
    (by simp [hP,hPF,hQ,hQF]) (fun x _ => by simpa using hle x)

theorem Tiling.refine {s : Finset (Tile F)} (hs : Tiling s P) (a : Tile F) (hle : a.pole ≤ P) :
    ∃ t : Finset (Tile F), Tiling t a.pole ∧ ∀ i ∈ t, ∃ j ∈ s, i ≤ j := by
  have cover (x) (hx : 0 < a.pole x) : ∃ Q ∈ s.image Tile.pole, a.pole x ≤ Q x := by
    obtain ⟨j,hj,he⟩ := hs.at_point (hx.trans_le (hle x)).ne'
    exact ⟨_, Finset.mem_image_of_mem _ hj, (hle x).trans_eq he⟩
  have hu : ∀ Q ∈ s.image Tile.pole, 0 ≤ Q ∧ Q.AtLevel F := by
    intro Q h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨j.pole_nonneg, j.atLevel_pole⟩
  simpa [Tile.pole_le_iff] using
    exists_tiling_under a.pole_nonneg a.isAnchor_pole a.atLevel_pole _ hu cover

end BSD.P2.FreqBox

end OAI.NumberTheory.BirchSwinnertonDyer
