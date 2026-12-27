module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Tile


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical

namespace Yard

/-- Positive and at or below the indicated layer number. -/
def Bright (Y : Yard) (x : ℝ) (k : ℕ) (i : Stamp Y) : Prop :=
  i.lev ≤ k ∧ 0 < i.inc x

variable (Y : Yard)

theorem finite_bright (x : ℝ) (k : ℕ) :
    Set.Finite {i | Y.Bright x k i} := by
  refine (Y.finite k (|x| + Y.σ)).subset (fun i hi => ⟨hi.1, ?_⟩)
  have l := abs_le.mp (i.near (subset_closure hi.2.ne'))
  exact abs_le.mpr ⟨by linarith only [l, neg_le_abs x],
    by linarith only [l, le_abs_self x]⟩

def links (x : ℝ) (k : ℕ) : Finset (Stamp Y) :=
  (Y.finite_bright x k).toFinset.biUnion Stamp.down

def chain (x : ℝ) (k : ℕ) (d : ℝ) : Window :=
  ∑ i ∈ Y.links x k, i.leaf d

variable {Y} {x : ℝ} {k : ℕ} {i : Stamp Y}

theorem mem_links :
    i ∈ Y.links x k ↔ ∃ j, Y.Bright x k j ∧ i ≤ j := by simp [links, Stamp.mem_down]

theorem chain_stamp {d : ℝ} (ne : Y.chain x k d ≠ 0) :
    ∃ i : Stamp Y, Y.Bright x k i ∧ Y.chain x k d = i.window d := by
  have hb : {i | Y.Bright x k i}.Nonempty := by
    by_contra e
    have e' : Y.links x k = ∅ := by
      ext i
      simp only [notMem_empty, iff_false, mem_links]
      rintro ⟨j,h,_⟩
      exact e ⟨j,h⟩
    exact ne (by rw [chain,e',sum_empty])
  obtain ⟨i,bi,max⟩ := (Y.finite_bright x k).exists_maximal hb
  refine ⟨i,bi,?_⟩
  have eq : Y.links x k = i.down := by
    ext j
    rw [mem_links, Stamp.mem_down]
    refine ⟨?_, fun l => ⟨i,bi,l⟩⟩
    rintro ⟨z,bz,l⟩
    apply l.trans
    exact (Stamp.compare (subset_closure bz.2.ne') (subset_closure bi.2.ne')).elim
      id (max bz)
  rw [chain,eq,Stamp.window]

theorem chain_width (Y : Yard) (x : ℝ) (k : ℕ) (d : ℝ) :
    Real.exp x * Y.chain x k d (x - d) = Y.f x + k * Y.σ := by
  have h := Stamp.sum_leaf_apply (Y.links x k) d (x - d)
  rw [sub_add_cancel] at h
  rw [mul_comm _ Y.σ]
  refine h.trans (Y.through_eq ?_ ?_)
  · intro i hi
    obtain ⟨j,b,l⟩ := mem_links.mp hi
    exact (Stamp.lev_mono l).trans b.1
  · exact fun i hi p => mem_links.mpr ⟨i, ⟨hi,p⟩, le_rfl⟩

theorem chain_ne (Y : Yard) (x : ℝ) (d : ℝ) {k : ℕ} (p : 0 < k) :
    Y.chain x k d ≠ 0 := by
  intro e
  have h := Y.chain_width x k d
  rw [e, Window.zero_apply, mul_zero] at h
  linarith only [h, Y.f.nonneg x,
    mul_pos (show (0:ℝ) < k by exact_mod_cast p) Y.σ_pos]

theorem chain_mono (Y : Yard) (x : ℝ) (d : ℝ) {k k' : ℕ} (le : k ≤ k') :
    Y.chain x k d ≤ Y.chain x k' d := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Window.zero_le _)
  intro i hi
  obtain ⟨j,b,l⟩ := mem_links.mp hi
  exact mem_links.mpr ⟨j, ⟨b.1.trans le, b.2⟩,l⟩

theorem chain_short (Y : Yard) (x : ℝ) (k : ℕ) (d : ℝ) :
    ∃ a b, b - a < Y.T + 10 ∧
      ∀ t, 0 < Y.chain x k d t → t ∈ Set.Icc a b := by
  by_cases e : Y.chain x k d = 0
  · exact ⟨0,0,by linarith only [Y.T_ge], by simp [e]⟩
  obtain ⟨i,_,eq⟩ := chain_stamp e
  rw [eq]
  exact i.window_short d

end Yard

namespace Dial

/-- Selection of chains is made where donor lag bounds have slack. -/
structure Clear {Y : Yard} (k : Dial Y) (f : ℝ)
    (s : Finset ℝ) (C : Pack Y) (t : ℝ → ℝ) : Prop where
  good : k.Good f
  face : k.Show s
  state : C.U ⊆ s
  score : -(k C).l + Y.η < C.score s t
  horizon : ∀ i ∈ s, C.x t i + Y.η < (k C).T i

/-- Earlier-state score margin permitting donor overlap only. -/
def Backed {Y : Yard} (k : Dial Y) (s : Finset ℝ) (C : Pack Y) (t : ℝ → ℝ) : Prop :=
  ∃ B : Pack Y, B < C ∧ B.U ⊆ s ∧ (k C).h + Y.η < B.score s t

variable {Y : Yard} {A B C : Pack Y} {s s' : Finset ℝ} {t t' : ℝ → ℝ}
  {k k' : Dial Y} {u v : Knob} {f : ℝ}
  {w z : Tile Y} {i : ℝ}

theorem clear_of_drop (g : k.Good f)
    (face : k.Show s) (hs' : s' ⊆ Y.V) (sub : s ⊆ s')
    (hc : C.U ⊆ s) (p : z.Play A (k A)) (ht : z.Foot A s' t)
    (score : -(k C).l + Y.η < C.score s t)
    (drop : Y.δ / 2 < C.p t - A.p t) :
    k.Clear f s C t := by
  refine ⟨g,face,hc,score,?_⟩
  intro i hi
  have l := (p.admissible g hs' ht).2 i (sub hi)
  unfold Pack.x at l ⊢
  linarith only [l,drop,g.Tclose A C i (face.sub hi),Y.gaps]

namespace Clear

variable (h : k.Clear f s C t)
include h

theorem root : C.r ∈ s := h.state C.mem

theorem active : C.Active s t :=
  ⟨h.state, by linarith only [h.good.l C, h.score, Y.gaps]⟩

theorem small (hi : i ∈ C.U) : C.x t i < 1 / 4 :=
  Pack.band_packed hi (h.active.high.trans_le (C.score_le_band _ (h.state hi)))

/-- A lag allowed by the selected link still passes all donor bounds. -/
theorem steady (hi : i ∈ s) {c : Stamp Y} (pos : 0 < c.inc (C.x t i))
    {x : ℝ} (hx : c.Hit x) :
    -(k C).l < C.band i x ∧ x < (k C).T i := by
  obtain ⟨u,d⟩ := Stamp.drift pos hx
  constructor
  · rcases d with d | ⟨late,late'⟩
    · have p := C.band_close i d
      linarith only [p,h.score,C.score_le_band t hi,Y.gaps]
    · have p : i ∉ C.U := fun hp => (h.small hp).not_ge late
      linarith only [Pack.band_late p late', h.good.l C, Y.gaps]
  · linarith only [u,h.horizon i hi,Y.gaps]

theorem packed_steady (hi : i ∈ C.U)
    {c : Stamp Y} (pos : 0 < c.inc (C.x t i))
    {x : ℝ} (hx : c.Hit x) :
    |x - C.x t i| ≤ 100 * Y.σ :=
  (Stamp.drift pos hx).2.resolve_right (fun l => (h.small hi).not_ge l.1)

theorem overlap (positive : ∀ i ∈ s.erase C.r, 0 < (z i).inc (C.x t i))
    (b : k.Backed s C t) : z.Overlap C (k C) := by
  obtain ⟨B,lt,sub,hb⟩ := b
  have ab : B.Active s t :=
    ⟨sub,by linarith only [hb,h.good.clears C B,h.good.l B,Y.gaps]⟩
  have inc := ab.packed_sub h.active (Pack.q_mono lt.le)
  intro t' ht'
  refine ⟨B, lt, inc, ?_⟩
  have lag (i : ℝ) (hi : i ∈ C.U) : |C.x t' i - C.x t i| ≤ 100 * Y.σ := by
    by_cases e : i = C.r
    · rw [e, Pack.x_r, Pack.x_r, sub_self, abs_zero]
      linarith only [Y.gaps]
    · exact h.packed_steady hi
        (positive i (mem_erase.mpr ⟨e,h.state hi⟩))
        (ht' i (mem_erase.mpr ⟨e,hi⟩))
  have lag' (i : ℝ) (hi : i ∈ C.U) : |B.x t' i - B.x t i| ≤ 200 * Y.σ := by
    have l := abs_le.mp (lag i hi)
    have r := abs_le.mp (lag B.r (inc B.mem))
    unfold Pack.x Pack.p at l r ⊢
    rw [abs_le]
    constructor <;> linarith only [l,r]
  linarith only [Pack.score_close (by linarith only [Y.gaps]) lag',
    B.shrink_score t h.state, hb, Y.gaps]

/-- Every in-budget corner of the chain product, omitting zero windows,
is a principal donor tile; in particular all bandwidth costs and bounds
are honored, even for the collar thickening argument. -/
theorem tile (n : ℝ → ℕ)
    (budget : ∑ i ∈ s.erase C.r, n i * Y.σ ≤ (k C).B)
    (ne : ∀ i ∈ s.erase C.r, Y.chain (C.x t i) (n i) C.d ≠ 0) :
    ∃ z : Tile Y, z.On s ∧ z.Play C (k C) ∧
      (k.Backed s C t → z.Overlap C (k C)) ∧
      ∀ i ∈ s.erase C.r, Y.chain (C.x t i) (n i) C.d = (z i).window C.d := by
  have pick (i : ℝ) : ∃ c : Stamp Y,
      (i ∉ s.erase C.r → c = Y.last) ∧
      (i ∈ s.erase C.r → Y.Bright (C.x t i) (n i) c ∧
        Y.chain (C.x t i) (n i) C.d = c.window C.d) := by
    by_cases hi : i ∈ s.erase C.r
    · obtain ⟨c, hc⟩ := Yard.chain_stamp (ne i hi)
      exact ⟨c, by intro; contradiction, fun _ => hc⟩
    · exact ⟨Y.last, fun _ => rfl, by intro; contradiction⟩
  choose c emp good using pick
  let z : Tile Y := ⟨c⟩
  have onFace : z.On s := fun _ hi => emp _ (fun hi' => hi (mem_of_mem_erase hi'))
  refine ⟨z,onFace,?_,h.overlap (fun i hi => (good i hi).1.2),fun i hi => (good i hi).2⟩
  refine ⟨onFace.mono h.face.sub,emp _ (notMem_erase _ _),?_,?_,?_⟩
  · change ∑ i ∈ Y.V, (c i).lev * Y.σ ≤ _
    rw [← sum_subset ((erase_subset C.r s).trans h.face.sub)]
    · refine le_trans (sum_le_sum fun i hi => ?_) budget
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (good i hi).1.1) Y.σ_pos.le
    · intro i _ hi
      rw [emp i hi,Y.last_lev,Nat.cast_zero,zero_mul]
  · linarith only [h.horizon C.r h.root,C.x_r t,Y.gaps]
  · intro i hi x hx
    by_cases m : i ∈ s
    · exact h.steady m (good i (mem_erase.mpr ⟨(mem_erase.mp hi).1,m⟩)).1.2 hx
    · exact Tile.passes_free h.good (fun hu => m (h.state hu))
        (h.face.carries C i (mem_of_mem_erase hi) m)
        (by rw [onFace i m,Y.last_lev]) hx

theorem in_ink (tight : (k C).Tight Y) {n : ℕ} (l : n * Y.σ ≤ (k C).B)
    (hi : i ∈ s) :
    Y.chain (C.x t i) n C.d ∈ Y.ink := by
  have hd : C.d ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> linarith only [C.spans,Y.gaps]
  by_cases e : Y.chain (C.x t i) n C.d = 0
  · rw [e]
    exact Y.ink_zero
  obtain ⟨c,⟨lc,pos⟩,eq⟩ := Yard.chain_stamp e
  rw [eq]
  refine ⟨_, Stamp.down_book ?_ ?_, _, hd, rfl⟩
  · intro x hx
    obtain ⟨b,low⟩ := h.steady hi pos hx
    exact ⟨Pack.band_lag_pos (A := C) (i := i) (by linarith only [h.good.l C,b]),
      low.le.trans (tight.2 i (h.face.sub hi))⟩
  · rw [← tight.1]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast lc) Y.σ_pos.le).trans l

end Clear
end Dial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
