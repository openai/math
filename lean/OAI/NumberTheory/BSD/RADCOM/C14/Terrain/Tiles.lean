module

public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Prices

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain
open OAI.NumberTheory.ShaFiniteness Set

variable (p : Param)

abbrev Ax := Fin p.d
abbrev Depth := Ax p → ℝ
abbrev Tile (m : ℕ) := Ax p → Fin m

def capD (w : ℝ) : Depth p := fun _ => grain p w

def score (x : Depth p) : ℝ := -p.P * ∑ i, x i

def endpoint (w : ℝ) (m : ℕ) (j : ℕ) : ℝ :=
  j * (grain p w / m)

def face (w : ℝ) {m : ℕ} (j : Tile p m) : Depth p :=
  fun i => endpoint p w m (j i + 1)

def tileScore (w : ℝ) {m : ℕ} (j : Tile p m) : ℝ :=
  score p (face p w j)

def tiles (w : ℝ) (m : ℕ) (s : ℝ) : Finset (Tile p m) :=
  Finset.univ.filter fun j => s ≤ tileScore p w j

lemma score_cap (w : ℝ) : score p (capD p w) = -height p w := by
  simp only [score, capD, Finset.sum_const, Finset.card_univ, Ax, Fintype.card_fin,
    nsmul_eq_mul, height]
  ring

variable {p} {w s : ℝ} {m : ℕ}

lemma score_anti : Antitone (score p) := fun _ _ h =>
  mul_le_mul_of_nonpos_left (Finset.sum_le_sum fun i _ => h i) (neg_nonpos.mpr p.P_pos.le)

lemma score_zero : score p 0 = 0 := by simp [score]

lemma endpoint_zero : endpoint p w m 0 = 0 := by simp [endpoint]

lemma endpoint_last (hm : 0 < m) : endpoint p w m m = grain p w :=
  mul_div_cancel₀ _ (by positivity)

lemma face_le (hw : 0 < w) (j : Tile p m) : face p w j ≤ capD p w := by
  intro i
  dsimp only [capD, face]
  have hm := Nat.zero_lt_of_lt (j i).isLt
  refine le_trans ?_ (endpoint_last hm).le
  have hg := grain_pos p hw
  unfold endpoint
  gcongr
  exact (j i).isLt

lemma face_pos (hw : 0 < w) (j : Tile p m) (i : Ax p) : 0 < face p w j i := by
  have hm := Nat.zero_lt_of_lt (j i).isLt
  have hg := grain_pos p hw
  unfold face endpoint
  positivity

lemma face_bounds (hw : 0 < w) (j : Tile p m) (i) : face p w j i ∈ Icc 0 w := by
  refine ⟨(face_pos hw j i).le, (face_le hw j i).trans ?_⟩
  exact (grain_small p hw).trans (by linarith)

lemma face_cap (hm : 0 < m) : ∃ j : Tile p m, face p w j = capD p w := by
  refine ⟨fun _ => ⟨m-1,by omega⟩, ?_⟩
  funext i
  exact (congrArg (endpoint p w m) (Nat.sub_add_cancel hm)).trans (endpoint_last hm)

@[simp] lemma mem_tiles {j : Tile p m} :
    j ∈ tiles p w m s ↔ s ≤ tileScore p w j := by simp [tiles]

lemma tiles_anti : Antitone (tiles p w m) := by
  intro s t h j hj
  exact mem_tiles.mpr (h.trans (mem_tiles.mp hj))

lemma tiles_floor (hw : 0 < w) (hs : s ≤ -height p w) :
    tiles p w m s = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro j
  refine mem_tiles.mpr (hs.trans ?_)
  rw [← score_cap]
  exact score_anti (face_le hw j)

lemma tiles_ceil (hw : 0 < w) (hs : height p w < s) :
    tiles p w m s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  apply hs.not_ge
  refine (mem_tiles.mp hj).trans (le_trans ?_ (height_pos p hw).le)
  rw [← score_zero (p := p)]
  exact score_anti (fun i => (face_pos hw j i).le)

lemma tiles_mesh (p : Param) (w : ℝ) (m : ℕ) : ∃ f : Finset ℝ,
    ∀ s ≤ height p w, ∃ t ∈ f, s ≤ t ∧ tiles p w m s = tiles p w m t := by
  refine ⟨insert (height p w)
    ((Finset.univ : Finset (Tile p m)).image (tileScore p w)), ?_⟩
  intro s hs
  by_cases h : (tiles p w m s).Nonempty
  · obtain ⟨j,hj,hl⟩ := Finset.exists_min_image _ (tileScore p w) h
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
      mem_tiles.mp hj, le_antisymm (fun i hi => mem_tiles.mpr (hl i hi))
        (tiles_anti (mem_tiles.mp hj))⟩
  · exact ⟨_, Finset.mem_insert_self .., hs,
      le_antisymm (fun _ hi => (h ⟨_,hi⟩).elim) (tiles_anti hs)⟩

lemma face_round (hm : 0 < m) (y : Depth p) (hp : 0 ≤ y) (hy : y ≤ capD p w) :
    ∃ j : Tile p m, y ≤ face p w j ∧
      (∑ i, face p w j i) ≤ (∑ i, y i) + bump p w m := by
  choose j hj hj' using fun i => step_of_le hm (endpoint p w m) (y i)
    (endpoint_zero.le.trans (hp i)) ((hy i).trans (endpoint_last hm).ge)
  refine ⟨j, hj', ?_⟩
  have : bump p w m = ∑ _ : Ax p, (grain p w / m) := by simp [Ax, bump]
  rw [this, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [face, endpoint, Nat.cast_add, add_mul, Nat.cast_one, one_mul]
  exact add_le_add (hj i) le_rfl

lemma tile_drop (hm : 0 < m) (hw : 0 < w)
    {gain d : ℝ} (hg : gain ≤ p.P * (d - bump p w m))
    {j} (hj : j ∈ tiles p w m s)
    {y : Depth p} (hp : 0 ≤ y) (hy : y ≤ face p w j)
    (drop : (∑ i, y i) + d ≤ ∑ i, face p w j i) :
    ∃ k ∈ tiles p w m (s+gain), y ≤ face p w k := by
  obtain ⟨k,hk,hb⟩ := face_round hm y hp (hy.trans (face_le hw j))
  refine ⟨k,mem_tiles.mpr ((add_le_add (mem_tiles.mp hj) hg).trans ?_),hk⟩
  unfold tileScore score
  linarith [mul_le_mul_of_nonneg_left drop p.P_pos.le,
    mul_le_mul_of_nonneg_left hb p.P_pos.le]

end OAI.NumberTheory.BSD.RADCOM.C14.Terrain
