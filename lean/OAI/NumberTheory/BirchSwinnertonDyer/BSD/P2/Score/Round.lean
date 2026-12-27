module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ToScore

/-!
Quantization of scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
open Set

variable {L : Type*} [CompleteLattice L] (f : Score L)

def snap (a : ℝ) (s : Finset ℝ) : SimpleScore L :=
  SimpleScore.atoms (insert a s) id (fun t => if t ≤ a then ⊤ else f.level t)
    (by simp)

variable {a b t u ε : ℝ} {s : Finset ℝ}

theorem grid_snap : (f.snap a s).Grid (insert a s) := by
  unfold snap
  simpa using SimpleScore.grid_atoms _ id _ _

theorem level_snap_le_iff {y : L} :
    (f.snap a s).level t ≤ y ↔ (t ≤ a → ⊤ ≤ y) ∧ ∀ u ∈ s, t ≤ u → f.level u ≤ y := by
  simp [snap, SimpleScore.level_atoms_le_iff]
  refine fun ht => forall_congr' fun u => forall_congr' fun _ =>
    forall_congr' fun hu => ?_
  split
  next h => simp [ht (hu.trans h)]
  · rfl

theorem level_snap_low (h : t ≤ a) : (f.snap a s).level t = ⊤ :=
  top_unique (((level_snap_le_iff f).mp le_rfl).1 h)

theorem le_level_snap (h : u ∈ s) (htu : t ≤ u) : f.level u ≤ (f.snap a s).level t :=
  ((level_snap_le_iff f).mp le_rfl).2 _ h htu

theorem level_snap_empty (h : a < t) (hs : ∀ v ∈ s, v < t) :
    (f.snap a s).level t = ⊥ :=
  bot_unique ((level_snap_le_iff f).mpr ⟨by simp [h.not_ge],
    fun _ hv hv' => ((hs _ hv).not_ge hv').elim⟩)

theorem level_snap (h : a < t) (hu : u ∈ s) (htu : t ≤ u)
    (hm : ∀ v ∈ s, t ≤ v → u ≤ v) :
    (f.snap a s).level t = f.level u :=
  le_antisymm ((level_snap_le_iff f).mpr ⟨by simp [h.not_ge], fun _ hv htv =>
    f.antitone (hm _ hv htv)⟩) (le_level_snap f hu htu)

theorem snap_mono {f g : Score L} (h : f ≤ g) : f.snap a s ≤ g.snap a s :=
  fun _ => (level_snap_le_iff f).mpr ⟨fun ht => (g.level_snap_low ht).ge,
    fun _ hu htu => (h _).trans (g.le_level_snap hu htu)⟩

namespace Round

def mesh (a b ε : ℝ) : Finset ℝ :=
  if 0 < ε then (Finset.range (⌊(b-a)/ε⌋₊+1)).image (fun n : ℕ => b-n*ε) else ∅

theorem mesh_le (h : u ∈ mesh a b ε) : u ≤ b := by
  unfold mesh at h
  split at h
  · obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp h
    exact sub_le_self _ (by positivity)
  · simp at h

def least (b ε t : ℝ) : ℝ := b - ⌊(b-t)/ε⌋₊ * ε

theorem le_least (h : 0 < ε) (ht : t ≤ b) : t ≤ least b ε t :=
  le_sub_comm.mpr ((le_div_iff₀ h).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) h.le)))

theorem least_lt (h : 0 < ε) : least b ε t < t + ε := by
  have := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one ((b-t)/ε))
  unfold least; linarith

theorem least_le (h : 0 < ε) : least b ε t ≤ b :=
  sub_le_self _ (by positivity)

theorem least_mem (h : 0 < ε) (ht : a ≤ t) : least b ε t ∈ mesh a b ε := by
  rw [mesh, _root_.ite_eq_left h]
  refine Finset.mem_image_of_mem _ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact Nat.floor_mono (by gcongr)

theorem least_min (hu : u ∈ mesh a b ε) (htu : t ≤ u) : least b ε t ≤ u := by
  unfold mesh at hu
  split at hu
  next h =>
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hu
    unfold least
    have : n ≤ ⌊(b-t)/ε⌋₊ := Nat.le_floor ((le_div_iff₀ h).mpr (le_sub_comm.mp htu))
    gcongr
  · simp at hu

end Round

open Round

def round (a b ε : ℝ) : SimpleScore L := f.snap a (mesh a b ε)

theorem grid_round : (f.round a b ε).Grid (insert a (mesh a b ε)) := grid_snap f

theorem round_mono {f g : Score L} (h : f ≤ g) : f.round a b ε ≤ g.round a b ε := snap_mono h

theorem level_round (h : 0 < ε) (ht : t ∈ Ioc a b) :
    (f.round a b ε).level t = f.level (least b ε t) :=
  f.level_snap ht.1 (least_mem h ht.1.le) (le_least h ht.2) (fun _ => least_min)

theorem level_round_low (h : t ≤ a) : (f.round a b ε).level t = ⊤ := f.level_snap_low h

theorem level_round_high (ha : a < t) (hb : b < t) :
    (f.round a b ε).level t = ⊥ :=
  f.level_snap_empty ha fun _ hu => (mesh_le hu).trans_lt hb

theorem level_round_eq (h : 0 < ε) :
    (f.round a b ε).level t = if t ≤ a then ⊤ else if t ≤ b then f.level (least b ε t) else ⊥ := by
  split
  · exact level_round_low f ‹_›
  next ha =>
    split
    · exact level_round f h ⟨not_le.mp ha,‹_›⟩
    · exact level_round_high f (not_le.mp ha) (not_le.mp ‹_›)

theorem round_nonpos (h : ε ≤ 0) : f.round a b ε = SimpleScore.const a := by
  ext t
  rw [SimpleScore.level_const, round, mesh, _root_.ite_eq_right h.not_gt]
  split
  · exact level_snap_low f ‹_›
  · exact level_snap_empty f (not_le.mp ‹_›) (by simp)

theorem const_le_round : SimpleScore.const a ≤ f.round a b ε :=
  (SimpleScore.const_le_iff _).mpr (level_round_low f le_rfl)

theorem round_le_const (ha : a ≤ u) (hb : b ≤ u) : f.round a b ε ≤ SimpleScore.const u := by
  intro t
  rw [SimpleScore.level_const]
  split
  · exact le_top
  next h => exact (f.level_round_high (ha.trans_lt (not_le.mp h)) (hb.trans_lt (not_le.mp h))).le

theorem level_round_le (ht : a < t) : (f.round a b ε).level t ≤ f.level t :=
  (level_snap_le_iff f).mpr ⟨by simp [ht.not_ge], fun _ _ htu => f.antitone htu⟩

theorem le_level_round (h : 0 < ε) (ht : t ≤ b) :
    f.level t ≤ (f.round a b ε).level (t - ε) := by
  rcases le_or_gt (t-ε) a with ha|ha
  · rw [f.level_round_low ha]; exact le_top
  rw [f.level_round h ⟨ha,(sub_lt_self _ h).le.trans ht⟩]
  exact f.antitone ((least_lt h).trans_eq (sub_add_cancel _ _)).le

theorem round_le (hf : const a ≤ f) : (f.round a b ε).toScore ≤ f := by
  intro t
  rcases le_or_gt t a with ha|ha
  · exact le_trans (by simp [ha]) (hf t)
  · exact f.level_round_le ha

theorem le_round_shift (h : 0 < ε) (hf : f ≤ const b) :
    f ≤ (f.round a b ε).toScore.shift ε := by
  intro t
  by_cases ht : t ≤ b
  · exact f.le_level_round h ht
  · exact (hf t).trans (by simp [ht])

variable [HasGap L]

theorem round_clip : (f ⊓ const b ⊔ const a).round a b ε = f.round a b ε := by
  rcases le_or_gt ε 0 with h|h
  · rw [round_nonpos _ h, round_nonpos _ h]
  ext t
  rw [level_round_eq _ h, level_round_eq _ h]
  split
  · rfl
  next ha =>
    split
    next hb =>
      have hu := (not_le.mp ha).trans_le (le_least h hb)
      simp [least_le h, hu.not_ge]
    · rfl

theorem round_le_clip : (f.round a b ε).toScore ≤ (f ⊓ const b ⊔ const a) := by
  nth_rw 1 [← f.round_clip]
  exact round_le _ le_sup_right

theorem clip_le_round_shift (h : 0 < ε) :
    (f ⊓ const b ⊔ const a) ≤ (f.round a b ε).toScore.shift ε := by
  refine sup_le ?_ ?_
  · exact (le_round_shift (a := a) _ h inf_le_right).trans fun t =>
      round_mono (f := f ⊓ const b) (g := f) inf_le_left (t-ε)
  · intro t
    exact (f.const_le_round (b := b) (ε := ε) t).trans
      ((f.round a b ε).antitone (sub_lt_self _ h).le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
