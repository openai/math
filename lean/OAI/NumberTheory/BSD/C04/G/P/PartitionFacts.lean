module
public import OAI.NumberTheory.BSD.C04.G.P.Grid

/-!
# Interval partitions for the physical grid
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round.Partition

variable (p : Partition)


lemma mark_first : p.mark p.first := ⟨_, rfl⟩

lemma mark_last : p.mark p.last := ⟨_, rfl⟩

lemma mark_lo (i) : p.mark (p.lo i) := ⟨_, rfl⟩

lemma mark_hi (i) : p.mark (p.hi i) := ⟨_, rfl⟩

lemma mark.first_le {p : Partition} {a} (h : p.mark a) : p.first ≤ a := by
  obtain ⟨i, rfl⟩ := h
  exact p.strictMono.monotone (Fin.zero_le i)

lemma mark.le_last {p : Partition} {a} (h : p.mark a) : a ≤ p.last := by
  obtain ⟨i, rfl⟩ := h
  exact p.strictMono.monotone (Fin.le_last i)

lemma first_le_lo (i) : p.first ≤ p.lo i := (p.mark_lo i).first_le

lemma hi_le_last (i) : p.hi i ≤ p.last := (p.mark_hi i).le_last

lemma lo_lt_hi (i) : p.lo i < p.hi i := p.strictMono Fin.castSucc_lt_succ

lemma len_pos (i) : 0 < p.len i := sub_pos.mpr (p.lo_lt_hi i)

lemma lo_strictMono : StrictMono p.lo := fun _ _ h ↦ p.strictMono h

lemma hi_strictMono : StrictMono p.hi := fun _ _ h ↦ p.strictMono (Nat.succ_lt_succ h)

lemma hi_le_lo {i j} : p.hi i ≤ p.lo j ↔ i < j := p.strictMono.le_iff_le

lemma mem_cells {a b i} : i ∈ p.cells a b ↔ a ≤ p.lo i ∧ p.hi i ≤ b := by simp [cells]

lemma cells_all : p.cells p.first p.last = Finset.univ := by
  ext i
  rw [p.mem_cells]
  exact iff_of_true ⟨p.first_le_lo i, p.hi_le_last i⟩ (Finset.mem_univ _)

lemma cells_mono {a b a' b'} (ha : a' ≤ a) (hb : b ≤ b') :
    p.cells a b ⊆ p.cells a' b' := by
  intro i hi
  obtain ⟨x,y⟩ := p.mem_cells.mp hi
  exact p.mem_cells.mpr ⟨ha.trans x, y.trans hb⟩

lemma mark.side {p : Partition} {a} (h : p.mark a) (i) : a ≤ p.lo i ∨ p.hi i ≤ a := by
  obtain ⟨k, rfl⟩ := h
  rcases le_or_gt k i.castSucc with h|h
  · exact .inl (p.strictMono.monotone h)
  · exact .inr (p.strictMono.monotone h)

lemma telescope (f : ℝ → ℝ) :
    ∑ i, (f (p.hi i) - f (p.lo i)) = f p.last - f p.first := by
  simp only [Finset.sum_sub_distrib, hi, lo, last, first, Idx]
  have a := Fin.sum_univ_castSucc (fun j ↦ f (p.x j))
  have b := Fin.sum_univ_succ (fun j ↦ f (p.x j))
  linarith

lemma sum_len : ∑ i, p.len i = p.last - p.first := p.telescope id

lemma telescope_cells (f : ℝ → ℝ) {a b} (ha : p.mark a) (hb : p.mark b) (hab : a ≤ b) :
    ∑ i ∈ p.cells a b, (f (p.hi i) - f (p.lo i)) = f b - f a := by
  let g (x : ℝ) := f (max a (min b x))
  have gl x (h : x ≤ a) : g x = f a :=
    congrArg f (max_eq_left ((min_le_right b x).trans h))
  have gr x (h : b ≤ x) : g x = f b := by simp only [g, min_eq_left h, max_eq_right hab]
  have gm x (l : a ≤ x) (u : x ≤ b) : g x = f x := by
    simp only [g, min_eq_right u, max_eq_right l]
  rw [← gl _ ha.first_le, ← gr _ hb.le_last, ← telescope, cells, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have li := (p.lo_lt_hi i).le
  split
  next h => rw [gm _ (h.1.trans li) h.2, gm _ h.1 (li.trans h.2)]
  next h =>
    rcases ha.side i with la|ua
    · rcases hb.side i with lb|ub
      · rw [gr _ (lb.trans li), gr _ lb, sub_self]
      · exact (h ⟨la,ub⟩).elim
    · rw [gl _ ua, gl _ (li.trans ua), sub_self]

lemma sum_len_cells {a b} (ha : p.mark a) (hb : p.mark b) (hab : a ≤ b) :
    ∑ i ∈ p.cells a b, p.len i = b - a :=
  p.telescope_cells id ha hb hab

lemma cover_cells {a b} (ha : p.mark a) (hb : p.mark b) :
    Set.Ioc a b = ⋃ i ∈ p.cells a b, Set.Ioc (p.lo i) (p.hi i) := by
  ext x
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨l,u⟩
    let f (y : ℝ) := if x ≤ y then (1:ℝ) else 0
    have : ∑ i ∈ p.cells a b, (f (p.hi i) - f (p.lo i)) ≠ 0 := by
      rw [p.telescope_cells f ha hb (l.le.trans u)]
      simp [f, u, not_le.mpr l]
    obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    refine ⟨i, hi, ?_, ?_⟩
    · by_contra! he
      simp [f, he, he.trans (p.lo_lt_hi i).le] at h
    · by_contra! he
      simp [f, not_le.mpr he, not_le.mpr ((p.lo_lt_hi i).trans he)] at h
  · rintro ⟨i, hi, lo, hi'⟩
    obtain ⟨l,u⟩ := p.mem_cells.mp hi
    exact ⟨l.trans_lt lo, hi'.trans u⟩

lemma disjoint : Pairwise (fun i j ↦ Disjoint (Set.Ioc (p.lo i) (p.hi i))
      (Set.Ioc (p.lo j) (p.hi j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨l,u⟩ ⟨l',u'⟩
  rcases lt_or_gt_of_ne hij with h|h
  · exact l'.not_ge (u.trans (p.hi_le_lo.mpr h))
  · exact l.not_ge (u'.trans (p.hi_le_lo.mpr h))

lemma of_finite (s : Set ℝ) (hs : s.Finite) (h : s.Nonempty) :
    ∃ p : Partition, ∀ x, p.mark x ↔ x ∈ s := by
  have hpos : 0 < hs.toFinset.card := by simpa [Finset.card_pos] using h
  let n := hs.toFinset.card - 1
  have e : hs.toFinset.card = n + 1 := by dsimp [n]; omega
  let g := hs.toFinset.orderEmbOfFin e
  refine ⟨⟨n,g,g.strictMono⟩, fun x ↦ ?_⟩
  change x ∈ Set.range (hs.toFinset.orderEmbOfFin e) ↔ _
  rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]

/-- Include desired marks if in the given interval; also control mesh. -/
lemma exists_fine {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (s : Set ℝ) (hs : s.Finite) :
    ∃ p : Partition, p.first = a ∧ p.last = b ∧
      (∀ i, p.len i ≤ δ) ∧ (∀ x ∈ s, a ≤ x → x ≤ b → p.mark x) := by
  obtain ⟨t, sub, ht, ht'⟩ := (isCompact_Icc (a := a) (b := b)).finite_cover_balls
    (half_pos hδ)
  let u := Set.Icc a b ∩ insert a (insert b (s ∪ t))
  have ha : a ∈ u := by simp [u,hab]
  have hb : b ∈ u := by simp [u,hab]
  obtain ⟨p,hp⟩ := of_finite u ((((hs.union ht).insert b).insert a).inter_of_right _) ⟨a,ha⟩
  refine ⟨p, le_antisymm ((hp a).mpr ha).first_le ((hp _).mp p.mark_first).1.1,
    le_antisymm ((hp _).mp p.mark_last).1.2 ((hp b).mpr hb).le_last, ?_, ?_⟩
  · intro i
    have lo := ((hp _).mp (p.mark_lo i)).1.1
    have hi := ((hp _).mp (p.mark_hi i)).1.2
    have hmid : (p.lo i + p.hi i)/2 ∈ Set.Icc a b := by
      constructor <;> linarith [p.lo_lt_hi i]
    obtain ⟨x, hx, hd⟩ := Set.mem_iUnion₂.mp (ht' hmid)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hd
    have hx' := (hp x).mpr ⟨sub hx, Or.inr (Or.inr (Or.inr hx))⟩
    unfold len
    rcases hx'.side i with h|h <;> linarith only [h,hd]
  · exact fun x hx hl hr ↦ (hp x).mpr ⟨⟨hl,hr⟩, Or.inr (Or.inr (Or.inl hx))⟩

end OAI.NumberTheory.BSD.C04.G.Round.Partition
