module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl


open P3.Stars

variable {P : Config} {k l : ℕ}

lemma exists_width_ge (x : ℝ) : ∃ k, x ≤ width k := by
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt (x/10) (by norm_num : (1:ℝ)<4)
  exact ⟨k,by unfold width; linarith⟩

/-- Width criterion: can change center across this advance. -/
def Can (k l : ℕ) (d : ℝ) : Prop :=
  1 + 2 * width l * Real.exp (-d) ≤ width k

private lemma add_plane {d : ℝ} (h : Can k l d) (s : ℝ) :
    P.plane l (s+d) + Real.exp (-s) * P.plane l d ≤ P.plane k s := by
  calc
    _ = P.scale * (1 + (1 + 2 * width l * Real.exp (-d)) * Real.exp (-s)) := by
      unfold Config.plane
      rw [neg_add, Real.exp_add]
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)) P.scale_pos.le


/-- General recentering criterion on whole windows. -/
lemma turn {a b : Test P} (k l : ℕ) (sub : a.face ⊆ b.face)
    (bound : ∀ i, b.Leaf i → ∀ s, b.wind i s ≤ P.plane l s)
    (on : ∀ t ∈ b.times, Can k l (t a.center - t b.center) ∧
      ∀ i, a.Leaf i → a.wind i (t i - t a.center) = P.plane k (t i - t a.center)) :
    a ≤ b := by
  apply (Aster.le_iff_edge a.val b.val).mpr
  refine ⟨sub,fun t g pos i hi => ?_⟩
  have eb (j : ℕ) (hj : j ∈ b.face) :
      b.val.edge t g j ≤ P.plane l (t j - t b.center) := by
    by_cases ne : j = b.val.root
    · subst j; rw [Aster.edge_root]; exact (P.plane_pos ..).le
    · rw [Aster.edge_leaf _ _ _ ⟨hj,ne⟩]
      exact bound j ⟨hj,ne⟩ _
  obtain ⟨can,eq⟩ := on t pos
  rw [Aster.edge_leaf _ _ _ hi]
  change _ ≤ a.wind i (t i - t a.center)
  refine (add_le_add (eb _ (sub hi.1))
    (mul_le_mul_of_nonneg_left (eb _ (sub a.mem)) (Real.exp_pos _).le)).trans ?_
  rw [eq _ hi]
  simpa using add_plane (P := P) can (t i - t a.center)


/-! ## Wide witnesses for the branch square -/

variable (P) in
private def gauge (l : ℕ) : ℝ :=
  max (1 + 2 * width l * Real.exp 5.1)
    (1000000 * width l + 1000 * Real.exp P.T)

private def top (P : Config) (l : ℕ) : Window :=
  P.withCut (exists_width_ge (gauge P l)).choose (.plateau (-P.T-10) (P.T+10) 1)

private lemma top_small (P : Config) (l : ℕ) : P.Small (top P l) :=
  ⟨_, _, by linarith [P.large], fun _ _ h => Set.Ioo_subset_Icc_self
    ((P.pos_plateau _ (by norm_num : (0:ℝ) < 1)).mp h)⟩

private lemma top_guard (z : ℝ) (hz : z ∈ Set.Icc 0 P.T) :
    P.scale * (1000000 * width l * Real.exp (-z) + 1000) ≤ top P l z := by
  obtain ⟨hz,hz'⟩ := hz
  rw [top, P.eq_plateau _ (by norm_num) (by constructor <;> linarith)]
  apply mul_le_mul_of_nonneg_left _ P.scale_pos.le
  calc
    _ = (1000000 * width l + 1000 * Real.exp z) * Real.exp (-z) := by
      simp [add_mul, mul_assoc, ← Real.exp_add]
    _ ≤ gauge P l * Real.exp (-z) := by
      refine mul_le_mul_of_nonneg_right (le_max_of_le_right ?_) (Real.exp_pos _).le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hz') (by norm_num))
    _ ≤ _ := le_add_of_nonneg_of_le (by norm_num)
      (mul_le_mul_of_nonneg_right (exists_width_ge _).choose_spec (Real.exp_pos _).le)

private lemma F_top : P.F ≤ top P l := by
  intro z
  obtain h|h := le_or_gt (P.F z) 0
  · exact h.trans ((top ..).nonneg _)
  obtain ⟨⟨lo,hi⟩,le⟩ := P.F_spec _ h
  rw [top, P.eq_plateau _ (by norm_num) (by constructor <;> linarith [P.min_le])]
  apply le.trans
  apply le_trans _ (P.scale_le_plane ..)
  apply mul_le_of_le_one_right P.scale_pos.le
  exact sub_le_self _ (by positivity)

private def wide (P : Config) (l : ℕ) (I : Finset ℕ) (r : I) : Test P :=
  P.test I r (fun _ => top P l) (fun _ _ _ => top_small P l)

private lemma wide_le (a : Test P) {r : ℕ} (hr : a.Leaf r)
    (shape : ∀ i, a.Leaf i → a.wind i = if i = r then P.near l else P.full l) :
    wide P l a.face ⟨_,hr.1⟩ ≤ a := by
  have bound (i) (hi : a.Leaf i) : a.wind i ≤ P.full l := by
    rw [shape i hi]
    split
    · exact P.near_full l
    · exact le_rfl
  refine turn (exists_width_ge (gauge P l)).choose l Finset.Subset.rfl
    (fun i hi s => (bound i hi s).trans (P.full_le l s)) ?_
  intro t ht
  have p := ht r hr
  rw [shape _ hr, _root_.ite_eq_left rfl, P.near_pos] at p
  obtain ⟨lo,hi⟩ := p
  constructor
  · apply le_trans _ (exists_width_ge _).choose_spec
    refine le_max_of_le_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by norm_num) (width_pos _).le)))
    exact Real.exp_le_exp.mpr (by change -(t r - _) ≤ _; linarith)
  · intro i hi'
    change top P l (t i - t r) = _
    refine P.eq_plateau _ (by norm_num) ?_
    by_cases e : i = a.center
    · rw [e]; constructor <;> linarith [P.large]
    · have leaf : a.Leaf i := ⟨hi'.1,e⟩
      obtain ⟨p₁,p₂⟩ := (P.full_pos l _).mp ((ht _ leaf).trans_le (bound _ leaf _))
      constructor <;> linarith


lemma branch_square {a b : Test P} {j r : ℕ} (h : a.Branch b j r l) :
    ∃ u v : Test P, u ≤ a ∧ v ≤ b ∧ u.Rem v j ∧
      u.face = a.face ∧ u.center = r ∧
      ∀ z ∈ Set.Icc 0 P.T,
        P.scale * (1000000 * width l * Real.exp (-z) + 1000) ≤ v.wind j z := by
  have hr := h.restrict.leaf h.attach
  refine ⟨_,_,wide_le a h.attach (fun i hi =>
          (h.wind hi).symm.trans (h.shape i (h.restrict.leaf hi))),
      wide_le b hr h.shape,
      ⟨⟨h.fresh,h.face,rfl,fun _ _ => rfl⟩, F_top⟩,
      rfl,rfl,top_guard⟩


/-! ## Progress inequalities -/

def gain (s : ℝ) : ℕ := ⌈s / 4⌉₊

lemma gain_least (s : ℝ) : s ≤ 4 * gain s := by
  unfold gain; linarith [Nat.le_ceil (s/4)]

private lemma forty : 40 ≤ Real.exp 3.99 := calc
  _ ≤ (1.124 : ℝ)^32 := by norm_num
  _ ≤ (Real.exp 0.124)^32 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 0.124]) _
  _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num)

private lemma pace (n : ℕ) :
    (4:ℝ)^n * 40 ≤ Real.exp (3.99 + 4*n) := by
  induction n with
  | zero => simpa using forty
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Real.exp_add,
      pow_succ, mul_right_comm _ (4:ℝ)]
    exact mul_le_mul ih (by linarith [Real.add_one_le_exp 4])
      (by norm_num) (Real.exp_pos _).le

private lemma can_of_width {d : ℝ}
    (h : 2.5 * width l ≤ width k * Real.exp d) :
    Can k l d := by
  have g := mul_le_mul_of_nonneg_right h (Real.exp_pos (-d)).le
  rw [mul_assoc (width k), ← Real.exp_add] at g
  simp only [add_neg_cancel, Real.exp_zero, mul_one] at g
  unfold Can
  linarith [width_lb k]

lemma can_slow {d : ℝ} (hd : -0.1 ≤ d) (hk : l+1 ≤ k) : Can k l d := by
  apply can_of_width
  calc
    _ ≤ 0.9 * width (l+1) := by rw [width_succ]; linarith [width_pos l]
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul (width_mono hk) (by linarith [Real.add_one_le_exp d])
        (by norm_num) (width_pos k).le

lemma can_fast {s d : ℝ} (hs : 4.5 ≤ s) (hd : s - 0.01 ≤ d)
    (hl : l ≤ k + gain s) : Can k l d := by
  have g : 2 ≤ gain s := by
    by_contra! h
    have : (gain s : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ h
    linarith [gain_least s]
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le g
  have lt : (gain s : ℝ) < s/4 + 1 := Nat.ceil_lt_add_one (by linarith)
  rw [hn] at lt hl
  push_cast at lt
  apply can_of_width
  calc
    _ ≤ 2.5 * width (k+(2+n)) :=
      mul_le_mul_of_nonneg_left (width_mono hl) (by norm_num)
    _ = width k * (4^n * 40) := by unfold width; rw [pow_add, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pace n).trans (Real.exp_le_exp.mpr (by linarith))) (width_pos k).le


/-! ## Binning the advances -/

/-- Bin width, also used in estimates. -/
def mesh (P : Config) : ℝ := 0.001 / P.T

lemma mesh_pos (P : Config) : 0 < mesh P := div_pos (by norm_num) P.pos

lemma mesh_T (P : Config) : mesh P * P.T = 0.001 :=
  div_mul_cancel₀ _ P.pos.ne'

lemma mesh_le (P : Config) : mesh P ≤ 0.001 :=
  (div_le_iff₀ P.pos).mpr (by linarith [P.large])

def count (P : Config) : ℕ := ⌊P.T / mesh P⌋₊ + 1

abbrev Bin (P : Config) := Fin (count P)

namespace Bin
variable (b : Bin P)

def start : ℝ := mesh P * b.val

def cell : Set ℝ := Set.Ico b.start (b.start + mesh P)

lemma start_mem : b.start ∈ Set.Icc (0:ℝ) P.T := by
  constructor
  · exact mul_nonneg (mesh_pos P).le (Nat.cast_nonneg _)
  unfold start
  rw [mul_comm]
  apply (le_div_iff₀ (mesh_pos P)).mp
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ b.isLt)).trans
    (Nat.floor_le (div_nonneg P.pos.le (mesh_pos P).le))

lemma mem_cell {s : ℝ} (hs : 0 ≤ s) :
    s ∈ b.cell ↔ ⌊s / mesh P⌋₊ = b.val := by
  rw [Nat.floor_eq_iff (div_nonneg hs (mesh_pos P).le),
    le_div_iff₀ (mesh_pos P), div_lt_iff₀ (mesh_pos P), add_mul, one_mul, mul_comm (_:ℝ) (mesh P)]
  rfl

variable {b} {s : ℝ} in
lemma cell_unique {b' : Bin P} (hb : s ∈ b.cell) (hb' : s ∈ b'.cell) : b = b' := by
  have hs := b.start_mem.1.trans hb.1
  exact Fin.ext (((b.mem_cell hs).mp hb).symm.trans ((b'.mem_cell hs).mp hb'))

lemma cover {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) P.T) : ∃ b : Bin P, s ∈ b.cell :=
  ⟨⟨_,Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right hs.2 (mesh_pos P).le))⟩, (mem_cell _ hs.1).mpr rfl⟩

/-- Target spoke for the old center. -/
def spoke (k : ℕ) : Window :=
  P.withCut k (.plateau b.start (b.start + mesh P) (mesh P))

variable (k : ℕ)

lemma spoke_pos (s : ℝ) :
    0 < b.spoke k s ↔ s ∈ Set.Ioo (b.start - mesh P) (b.start + mesh P + mesh P) :=
  P.pos_plateau k (mesh_pos P)

lemma spoke_eq {s : ℝ} (hs : s ∈ b.cell) : b.spoke k s = P.plane k s :=
  P.eq_plateau k (mesh_pos P) ⟨hs.1,hs.2.le⟩

lemma spoke_window : b.spoke k ≤ P.window k := by
  intro s
  obtain h|h := le_or_gt (b.spoke k s) 0
  · exact h.trans ((P.window k).nonneg _)
  obtain ⟨lo,hi⟩ := (b.spoke_pos k s).mp h
  rw [P.window_eq]
  · exact P.le_plateau k
  · obtain ⟨h₁,h₂⟩ := b.start_mem
    constructor <;> linarith [mesh_le P]


lemma spoke_small : P.Small (b.spoke k) :=
  (P.window_small k).of_le (fun _ => b.spoke_window k)

lemma spoke_pos_cell {s : ℝ} (hs : s ∈ b.cell) : 0 < b.spoke k s := by
  rw [b.spoke_eq k hs]; exact P.plane_pos k s

lemma spoke_bounds {s d : ℝ} (hs : s ∈ b.cell) (hd : 0 < b.spoke k d) :
    s - 2 * mesh P ≤ d ∧ d ≤ s + 2 * mesh P := by
  obtain ⟨lo,hi⟩ := (b.spoke_pos k d).mp hd
  constructor <;> linarith [hs.1,hs.2]

end Bin


/-! ## Tests along the way -/

/-- Test at the current center. -/
def here (P : Config) (k : ℕ) (I : Finset ℕ) (x : I) : Test P :=
  P.test I x (fun _ => P.full k) (fun _ _ _ => P.full_small k)

/-- Target clipped at a recentering (also shortening all windows). -/
def clip (k : ℕ) (I : Finset ℕ) (r : I) (x : ℕ) (b : Bin P) : Test P :=
  P.test I r (fun i => if i = x then b.spoke k else P.window k)
    (fun _ _ _ => by
      split
      · exact b.spoke_small k
      · exact P.window_small k)

/-- Test for a branch removal. -/
def shape (P : Config) (k : ℕ) (I : Finset ℕ) (x : I) (r : ℕ) : Test P :=
  P.test I x (fun i => if i = r then P.near k else P.full k)
    (fun _ _ _ => by
      split
      · exact P.near_small k
      · exact P.full_small k)


variable {I : Finset ℕ} {s : Set (ℕ → ℝ)}

lemma here_endpoint (r : I) (h : l ≤ k) :
    (here P k I r).Shrink (P.endpoint l I r) :=
  ⟨⟨Finset.Subset.rfl,rfl,fun _ _ => (P.window_mono h).trans (P.window_full k)⟩, rfl⟩

lemma here_root (k : ℕ) (r : I) (hs : IsSector I s)
    (hr : ∀ t ∈ s, ∀ i ∈ I, t i - t r ∈ Set.Icc 0 P.T) :
    (here P k I r).Clip (P.endpoint k I r) s := by
  refine ⟨here_endpoint _ le_rfl, hs, fun t ht i hi => ?_⟩
  obtain ⟨lo,hi⟩ := hr t ht i hi.1
  change P.window k (t i - t r) = P.full k (t i - t r)
  rw [P.window_eq, P.full_eq] <;> constructor <;> linarith [P.large]

lemma clip_wind (k : ℕ) (r : I) (x : ℕ) (b : Bin P) (i : ℕ) :
    (clip k I r x b).wind i = if i = x then b.spoke k else P.window k := rfl

lemma clip_le (k : ℕ) (r : I) (x : ℕ) (b : Bin P) (i : ℕ) :
    (clip k I r x b).wind i ≤ P.window k := by
  rw [clip_wind]
  split
  · exact b.spoke_window k
  · exact le_rfl


lemma here_clip (k : ℕ) (r x : I) (b : Bin P) (hs : IsSector I s)
    (hr : ∀ t ∈ s, ∀ i ∈ I, t i - t r ∈ Set.Icc 0 P.T)
    (hx : ∀ t ∈ s, t x - t r ∈ b.cell) :
    (here P k I r).Clip (clip k I r x b) s := by
  refine (here_root k r hs hr).trans
    ⟨⟨⟨Finset.Subset.rfl,rfl,fun _ _ => clip_le _ _ _ _ _⟩,rfl⟩,hs,?_⟩
  intro t ht i _
  rw [clip_wind]
  split
  · subst i
    obtain ⟨lo,hi⟩ := hr t ht _ x.2
    exact (b.spoke_eq k (hx t ht)).trans
      (P.window_eq k (by constructor <;> linarith)).symm
  · rfl

lemma recenter {r x : I} {z : ℝ} {b : Bin P}
    (hne : x.val ≠ r.val) (hz : z ∈ b.cell)
    (step : l+1 ≤ k ∨ (4.5 ≤ z ∧ l ≤ k + gain z)) :
    here P k I x ≤ clip l I r x b := by
  refine turn k l Finset.Subset.rfl (fun i _ s =>
    (clip_le _ _ _ _ i s).trans (P.window_le l s)) ?_
  intro t ht
  have offset (i) (hi : i ∈ I) :
      t i - t r ∈ Set.Ioo (-0.1) (P.T+0.1) := by
    by_cases e : i = r.val
    · subst i; constructor <;> linarith [P.large]
    · exact (P.window_pos l _).mp ((ht _ ⟨hi,e⟩).trans_le (clip_le ..))
  obtain ⟨lo,hi⟩ := offset _ x.2
  constructor
  · change Can k l (t x - t r)
    rcases step with slow|⟨fast,g⟩
    · exact can_slow lo.le slow
    · have h := ht x ⟨x.2,hne⟩
      rw [clip_wind,_root_.ite_eq_left rfl] at h
      have h' : z - 2 * mesh P ≤ t x - t r := (b.spoke_bounds _ hz h).1
      exact can_fast fast (by linarith [mesh_le P]) g
  · intro i hi'
    obtain ⟨l',u'⟩ := offset i hi'.1
    exact P.full_eq k (by change t i - t x ∈ _; constructor <;> linarith)


lemma shape_wind (P : Config) (k : ℕ) (x : I) (r i : ℕ) :
    (shape P k I x r).wind i = if i = r then P.near k else P.full k := rfl

lemma here_shape (P : Config) (k : ℕ) (x : I) (r : ℕ) :
    (here P k I x).Shrink (shape P k I x r) := by
  refine ⟨⟨Finset.Subset.rfl,rfl,fun _ _ => ?_⟩,rfl⟩
  rw [shape_wind]
  split
  · exact P.near_full k
  · exact le_rfl

lemma shape_clip (P : Config) (k : ℕ) (x : I) (r : ℕ)
    (hs : IsSector I s) (hr : ∀ t ∈ s, t r - t x ∈ Set.Icc (-5) 0) :
    (here P k I x).Clip (shape P k I x r) s := by
  refine ⟨here_shape ..,hs,fun t ht i _ => ?_⟩
  rw [shape_wind]
  split
  · subst i
    have h := hr t ht
    exact (P.near_eq k h).trans (P.full_eq k
      (by constructor <;> linarith [P.large,h.1,h.2])).symm
  · rfl

lemma here_shrink (x : I) (h : l ≤ k) : here P k I x ≤ here P l I x :=
  Aster.le_root Finset.Subset.rfl rfl (fun _ _ _ => P.full_mono h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl
