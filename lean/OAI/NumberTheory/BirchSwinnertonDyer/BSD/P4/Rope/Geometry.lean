module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Core

/-!
# Config geometry and canonical tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope

open P3.Stars

lemma width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

lemma width_mono : Monotone width :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)

lemma width_succ (k : ℕ) : width (k+1) = width k * 4 := by simp [width, pow_succ, mul_assoc]

lemma width_lb (k : ℕ) : 10 ≤ width k :=
  (le_of_eq (by norm_num [width] : (10:ℝ) = width 0)).trans (width_mono (Nat.zero_le _))

lemma valid_base (a : Aster ℕ Unit) : base.Valid a :=
  ⟨Set.subset_univ _, fun i => ⟨a.wind i (), rfl⟩⟩

namespace Config

variable (P : Config)

lemma pos : 0 < P.T := lt_of_lt_of_le (by norm_num) P.large

abbrev Small (w : Window) := ShortWind (5*P.T) (fun (_ : Unit) => w)

/-- Make a test. -/
def test (I : Finset ℕ) (c : I) (w : ℕ → Window)
    (h : ∀ i ∈ I, i ≠ c → P.Small (w i)) : Test P :=
  let a : Aster ℕ Unit := ⟨I, c, c.2, fun i _ => w i⟩
  ⟨a, valid_base a, fun i hi => h i hi.1 hi.2⟩

def plane (k : ℕ) (s : ℝ) : ℝ :=
  P.scale * (1 + width k * Real.exp (-s))


lemma scale_le_plane (k : ℕ) (s : ℝ) : P.scale ≤ P.plane k s :=
  le_mul_of_one_le_right P.scale_pos.le
    (le_add_of_nonneg_right (mul_nonneg (width_pos k).le (Real.exp_pos _).le))

lemma plane_pos (k : ℕ) (s : ℝ) : 0 < P.plane k s :=
  P.scale_pos.trans_le (P.scale_le_plane k s)

lemma plane_mono : Monotone P.plane := by
  intro k l h s
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (width_mono h) (Real.exp_pos _).le))
    P.scale_pos.le

lemma withCut_mono {k l : ℕ} (h : k ≤ l) (w : Window) :
    P.withCut k w ≤ P.withCut l w :=
  fun s => mul_le_mul_of_nonneg_right (P.plane_mono h s) (w.nonneg s)

section
variable (k : ℕ) {s a b d : ℝ} (hd : 0 < d)

include hd in lemma pos_plateau :
    0 < P.withCut k (.plateau a b d) s ↔ s ∈ Set.Ioo (a-d) (b+d) :=
  (mul_pos_iff_of_pos_left (P.plane_pos k s)).trans (Window.plateau_pos hd)

lemma le_plateau : P.withCut k (.plateau a b d) s ≤ P.plane k s :=
  mul_le_of_le_one_right (P.plane_pos k s).le (Window.plateau_le_one ..)

include hd in lemma eq_plateau (hs : s ∈ Set.Icc a b) :
    P.withCut k (.plateau a b d) s = P.plane k s :=
  (congrArg (P.plane k s * ·) (Window.plateau_one hd hs)).trans (mul_one _)

end


lemma window_mono : Monotone P.window := fun _ _ h => P.withCut_mono h _

lemma window_pos (k : ℕ) (s : ℝ) :
    0 < P.window k s ↔ s ∈ Set.Ioo (-0.1) (P.T+0.1) := by
  rw [window, pos_plateau P k (by norm_num)]
  ring_nf

lemma window_le (k : ℕ) (s : ℝ) : P.window k s ≤ P.plane k s := P.le_plateau _

lemma window_eq (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-0.05) (P.T+0.05)) :
    P.window k s = P.plane k s := P.eq_plateau k (by norm_num) hs

lemma window_small (k : ℕ) : P.Small (P.window k) :=
  ⟨_,_,by linarith [P.large],
    fun _ s h => Set.Ioo_subset_Icc_self ((P.window_pos k s).mp h)⟩

lemma full_mono : Monotone P.full := fun _ _ h => P.withCut_mono h _

lemma full_pos (k : ℕ) (s : ℝ) :
    0 < P.full k s ↔ s ∈ Set.Ioo (-P.T-4) (P.T+4) := by
  rw [full, pos_plateau P k (by norm_num)]
  ring_nf

lemma full_le (k : ℕ) (s : ℝ) : P.full k s ≤ P.plane k s := P.le_plateau _

lemma full_eq (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-P.T-3) (P.T+3)) :
    P.full k s = P.plane k s := P.eq_plateau k (by norm_num) hs

lemma full_small (k : ℕ) : P.Small (P.full k) :=
  ⟨_,_,by linarith [P.large],
    fun _ s h => Set.Ioo_subset_Icc_self ((P.full_pos k s).mp h)⟩

lemma near_mono : Monotone P.near := fun _ _ h => P.withCut_mono h _

lemma near_pos (k : ℕ) (s : ℝ) :
    0 < P.near k s ↔ s ∈ Set.Ioo (-5.1) 0.1 := by
  rw [near, pos_plateau P k (by norm_num)]
  ring_nf

lemma near_le (k : ℕ) (s : ℝ) : P.near k s ≤ P.plane k s := P.le_plateau _

lemma near_eq (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-5) 0) :
    P.near k s = P.plane k s := P.eq_plateau k (by norm_num) hs

lemma near_small (k : ℕ) : P.Small (P.near k) :=
  ⟨_,_,by linarith [P.large],
    fun _ s h => Set.Ioo_subset_Icc_self ((P.near_pos k s).mp h)⟩


lemma window_full (k : ℕ) : P.window k ≤ P.full k := by
  intro s
  obtain h|h := le_or_gt (P.window k s) 0
  · exact h.trans ((P.full k).nonneg _)
  obtain ⟨ha,hb⟩ := (P.window_pos k s).mp h
  rw [full_eq]
  · exact P.window_le k s
  · constructor <;> linarith [P.large]

lemma near_full (k : ℕ) : P.near k ≤ P.full k := by
  intro s
  obtain h|h := le_or_gt (P.near k s) 0
  · exact h.trans ((P.full k).nonneg _)
  obtain ⟨ha,hb⟩ := (P.near_pos k s).mp h
  rw [full_eq]
  · exact P.near_le k s
  · constructor <;> linarith [P.large]

lemma F_small : P.Small P.F :=
  ⟨_,_,by linarith [P.large, P.min_le],fun _ _ h => (P.F_spec _ h).1⟩

lemma F_window (k : ℕ) : P.F ≤ P.window k := by
  intro s
  obtain h|h := le_or_gt (P.F s) 0
  · exact h.trans ((P.window k).nonneg _)
  obtain ⟨⟨ha,hb⟩,he⟩ := P.F_spec s h
  rw [window_eq]
  · refine he.trans ((mul_le_of_le_one_right P.scale_pos.le ?_).trans (P.scale_le_plane k s))
    exact sub_le_self _ (by positivity)
  · constructor <;> linarith [P.min_le]

lemma F_full (k : ℕ) : P.F ≤ P.full k := (P.F_window k).trans (P.window_full k)


/-- The coverage inequality behind branch removal. -/
lemma cover_branch (k : ℕ) {x y : ℝ} (hx : 0 < P.near k x) (hy : 0 < P.F y) :
    Real.exp (-y) * P.near k x + P.F y ≤ P.full k (x+y) := by
  obtain ⟨hx₁,hx₂⟩ := (P.near_pos k x).mp hx
  obtain ⟨⟨hy₁,hy₂⟩,he⟩ := P.F_spec _ hy
  rw [full_eq P k (by constructor <;> linarith [P.large, P.min_le])]
  calc
    _ ≤ Real.exp (-y) * P.plane k x + P.scale * (1 - 2 * Real.exp (-y)) :=
      add_le_add (mul_le_mul_of_nonneg_left (P.near_le k x) (Real.exp_pos _).le) he
    _ = P.plane k (x+y) - P.scale * Real.exp (-y) := by
      unfold plane
      rw [neg_add, Real.exp_add]
      ring
    _ ≤ _ := sub_le_self _ (mul_nonneg P.scale_pos.le (Real.exp_pos _).le)


/-- Root-window star (shortened). -/
def endpoint (k : ℕ) (I : Finset ℕ) (i : I) : Test P :=
  P.test I i (fun _ => P.window k) (fun _ _ _ => P.window_small _)

section
variable (k : ℕ) (I : Finset ℕ) (i : I)

@[simp] lemma endpoint_face : (P.endpoint k I i).face = I := rfl
@[simp] lemma endpoint_center : (P.endpoint k I i).center = i := rfl
@[simp] lemma endpoint_wind (j) : (P.endpoint k I i).wind j = P.window k := rfl


lemma endpoint_shrink {k l : ℕ} (h : k ≤ l) :
    (P.endpoint l I i).Shrink (P.endpoint k I i) :=
  ⟨⟨Finset.Subset.rfl, rfl, fun _ _ => P.window_mono h⟩, rfl⟩

end
end Config


namespace Test
variable {P : Config} (a : Test P)

/-- Test obtained by setting one leaf to F. -/
def setF (j : ℕ) : Test P :=
  P.test a.face ⟨_,a.mem⟩ (fun i => if i = j then P.F else a.wind i)
    (by
      intro i hi ne
      split
      · exact P.F_small
      · exact a.2.2 i ⟨hi,ne⟩)

@[simp] lemma setF_face (j : ℕ) : (a.setF j).face = a.face := rfl
@[simp] lemma setF_center (j : ℕ) : (a.setF j).center = a.center := rfl
@[simp] lemma setF_wind (j i : ℕ) :
    (a.setF j).wind i = if i = j then P.F else a.wind i := rfl

lemma setF_shrink {j : ℕ} (h : P.F ≤ a.wind j) : a.Shrink (a.setF j) := by
  refine ⟨⟨Finset.Subset.rfl,rfl,fun i _ => ?_⟩,rfl⟩
  rw [setF_wind]
  split
  · subst i; exact h
  · exact le_rfl


/-- Admissible removal: edge covers F. -/
structure Rem (a b : Test P) (j : ℕ) : Prop extends a.Graft b j where
  le_win : P.F ≤ b.wind j

variable {a} {b : Test P} {j : ℕ}

lemma Direct.rem (h : a.Direct b j) : a.Rem b j :=
  ⟨h.toGraft,h.win.ge⟩

lemma Rem.direct (h : a.Rem b j) : a.Direct (b.setF j) j := by
  refine ⟨⟨h.fresh,h.face,h.center,fun i hi => ?_⟩,by simp⟩
  rw [setF_wind,_root_.ite_eq_right (ne_of_mem_of_not_mem hi.1 h.fresh)]
  exact h.wind hi

lemma Rem.shrink (h : a.Rem b j) : b.Shrink (b.setF j) := b.setF_shrink h.le_win


/-- Erase a leaf. -/
def erase (a : Test P) {j : ℕ} (hj : a.Leaf j) : Test P :=
  P.test (a.face.erase j) ⟨_,Finset.mem_erase.mpr ⟨Ne.symm hj.2,a.mem⟩⟩ a.wind
    (fun i hi ne => a.2.2 i ⟨Finset.mem_of_mem_erase hi,ne⟩)

@[simp] lemma erase_face (hj : a.Leaf j) : (a.erase hj).face = a.face.erase j := rfl
@[simp] lemma erase_center (hj : a.Leaf j) : (a.erase hj).center = a.center := rfl
@[simp] lemma erase_wind (hj : a.Leaf j) : (a.erase hj).wind = a.wind := rfl


lemma erase_graft (hj : a.Leaf j) : (a.erase hj).Graft a j :=
  ⟨Finset.notMem_erase _ _,(Finset.insert_erase hj.1).symm,rfl,fun _ _ => rfl⟩

lemma erase_rem (hj : a.Leaf j) (hw : P.F ≤ a.wind j) :
    (a.erase hj).Rem a j := ⟨erase_graft hj,hw⟩


/-- Append an F-window. -/
def push (a : Test P) (j : ℕ) : Test P :=
  P.test (insert j a.face) ⟨_, Finset.mem_insert_of_mem a.mem⟩
    (fun i => if i = j then P.F else a.wind i)
    (fun i hi ne => by
      split
      · exact P.F_small
      · next h => exact a.2.2 i ⟨(Finset.mem_insert.mp hi).resolve_left h,ne⟩)

@[simp] lemma push_face : (a.push j).face = insert j a.face := rfl
@[simp] lemma push_center : (a.push j).center = a.center := rfl
@[simp] lemma push_wind (i) : (a.push j).wind i = if i = j then P.F else a.wind i := rfl

lemma push_direct (hj : j ∉ a.face) : a.Direct (a.push j) j :=
  ⟨⟨hj,rfl,rfl,fun _ hi => _root_.ite_eq_right (ne_of_mem_of_not_mem hi.1 hj)⟩,by simp⟩

end Test
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
