module
public import OAI.NumberTheory.BSD.C04.G.Planner.Quota

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open Finset Function
open scoped BigOperators

variable {b : GRW} {r : Round b}

variable (r)

@[ext]
structure Script (i : Fin b.D) where
  seq : r.Schedule i
  start : Finset (r.Cell i)
  center : Finset (r.Cell i)

variable {r} {i : Fin b.D}

namespace Script

structure Good (s : r.Script i) : Prop where
  fits : s.seq.Fits s.start
  stem : Stem s.start
  stem_union : Stem (s.start ∪ s.center)
  disjoint : Disjoint s.start s.center

variable (s : r.Script i)

/-- Probe request at a slot. -/
def probe (p : r.Pos) : Finset (r.Cell i) :=
  s.seq.packet (blockOf p).castSucc (offOf p)

variable {s} {c : r.Cell i}

lemma Good.probe_stem (hs : s.Good) (p) : Stem (s.probe p) :=
  hs.fits.packet_stem _ _

lemma Good.probe_subset (hs : s.Good) (p) : s.probe p ⊆ s.start :=
  hs.fits.packet_subset _ _

lemma Good.not_start (hs : s.Good) (hc : c ∈ s.center) : c ∉ s.start :=
  disjoint_left.mp hs.disjoint.symm hc

lemma Good.list_stage (hs : s.Good) (hc : c ∈ s.center) :
    Roll.Stage s.start (s.start ∪ s.center) c (Roll.list s.start s.center c) :=
  (Roll.good_list hs.stem hs.stem_union).stage
    (mem_sdiff.mpr ⟨mem_union_right _ hc, hs.not_start hc⟩)

section

variable [r.Room]

/-- Canonical placement of a central cell. -/
def canonical (s : r.Script i) (v : Fin r.k) (c : r.Cell i) : r.Step i :=
  .forward (s.seq.through v.castSucc) (r.star i) (Roll.list s.start s.center c) c

lemma Good.canonical_valid (hs : s.Good) (v : Fin r.k) (hc : c ∈ s.center) :
    (s.canonical v c).Valid :=
  (hs.list_stage hc).forward_valid (hs.fits.valid _).rooted
    (hs.fits.valid_plus _ hs.stem_union) (s.seq.fresh_star _)

end

/-! ### Trials -/

variable (s) (t : r.Track i)

/-- Stock of all trials at earlier slots. -/
def past (p : r.Pos) : r.Stock i :=
  ({q | q < p} : Finset r.Pos).biUnion fun q ↦ batch (t.query q) (s.probe q)

/-- Step of a trial. -/
def trial (p : r.Pos) (c : r.Cell i) : r.Step i :=
  .forward (s.past t p) (t.query p) (Roll.list ∅ (s.probe p) c) c

lemma trial_cell (p c) : (s.trial t p c).cell = c := rfl

lemma trial_label (p c) : ∃ a, (s.trial t p c).prior = some (a, t.query p) := ⟨_,rfl⟩

variable {s t} {s' : r.Script i} {t' : r.Track i} {p q : r.Pos} {d : r.Cell i}

lemma trial_congr (he : s.seq = s'.seq)
    (ht : ∀ q ≤ p, t.query q = t'.query q) (c) :
    s.trial t p c = s'.trial t' p c := by
  have hp : s.past t p = s'.past t' p :=
    biUnion_congr rfl fun q hq ↦ by rw [ht q (mem_filter.mp hq).2.le]; simp [probe, he]
  unfold trial
  rw [hp, ht p le_rfl]
  simp [probe, he]

lemma Good.past_rooted (hs : s.Good) (t : r.Track i) (p) :
    (s.past t p).Rooted :=
  Stock.Rooted.biUnion _ _ fun _ _ ↦ (hs.probe_stem _).batch

lemma past_fresh (ht : t.Good) :
    (s.past t p).Fresh (t.query p) :=
  Stock.Fresh.biUnion _ _ fun _ hq ↦ Stock.Fresh.batch
    (ht.inj.ne (mem_filter.mp hq).2.ne')

lemma past_subset {a : r.Stock i} (h : ∀ q ≤ p, batch (t.query q) (s.probe q) ⊆ a) :
    s.past t p ∪ batch (t.query p) (s.probe p) ⊆ a :=
  union_subset (biUnion_subset.mpr fun q hq ↦ h q (mem_filter.mp hq).2.le) (h p le_rfl)

lemma Good.probe_roll (hs : s.Good) (p) :
    (Roll.list ∅ (s.probe p)).Good ∅ (s.probe p) :=
  Roll.good_list_of_subset .empty (hs.probe_stem _) (empty_subset _)

lemma Good.probe_stage (hs : s.Good) (hc : c ∈ s.probe p) :
    Roll.Stage ∅ (s.probe p) c (Roll.list ∅ (s.probe p) c) :=
  (hs.probe_roll p).stage (by simpa)

lemma Good.trial_before (hs : s.Good)
    (hc : c ∈ s.probe p) (hd : d ∈ s.probe q) (hpq : p < q) :
    (s.trial t p c).Before (s.trial t q d) := by
  refine (hs.probe_stage hc).forward_before (hs.probe_stage hd) ?_
  rw [batch_empty, union_empty]
  exact past_subset fun x hx _ hy ↦ mem_biUnion.mpr ⟨x, by simp [hx.trans_lt hpq], hy⟩

lemma Good.trial_compat (hs : s.Good) (hc : c ∈ s.probe p) (hd : d ∈ s.probe q) :
    (s.trial t p c).Compat (s.trial t q d) := by
  rcases lt_trichotomy p q with hpq|rfl|hqp
  · exact .inr (.inl (hs.trial_before hc hd hpq))
  · exact (hs.probe_roll p).forward_compat (by simpa) (by simpa)
  · exact .inr (.inr (hs.trial_before hd hc hqp))

/-! ### Patch and target -/

variable (s t)

/-- Probe already tried on the target label. -/
def early : Finset (r.Cell i) :=
  if t.query t.pos = t.label then s.probe t.pos else ∅

/-- Traversal on target label after trials.
Stages: finishing initial, central, the rest. -/
def walk : r.Roll i :=
  (Roll.list (s.early t) s.start).thenVia s.start
    ((Roll.list s.start s.center).thenVia (s.start ∪ s.center)
      (Roll.list (s.start ∪ s.center) univ))

variable {s t}

lemma early_congr (he : s.seq = s'.seq) : s.early t = s'.early t := by
  simp [early, probe, he]

lemma early_mem (h : c ∈ s.early t) :
    t.query t.pos = t.label ∧ c ∈ s.probe t.pos := by
  unfold early at h
  split at h <;> simp_all

lemma Good.early_subset (hs : s.Good) (t) :
    s.early t ⊆ s.start := by
  unfold early
  split
  · exact hs.probe_subset _
  · exact empty_subset _

lemma Good.walk_good (hs : s.Good) (t) :
    (s.walk t).Good (s.early t) univ := by
  have he : Stem (s.early t) := by
    unfold early
    split
    · exact hs.probe_stem _
    · exact .empty
  exact (Roll.good_list_of_subset he hs.stem (hs.early_subset t)).thenVia
    ((Roll.good_list hs.stem hs.stem_union).thenVia
      (Roll.good_list_of_subset hs.stem_union .univ (subset_univ _)))

lemma Good.walk_stage (hs : s.Good) (h : c ∉ s.early t) :
    Roll.Stage (s.early t) univ c (s.walk t c) :=
  (hs.walk_good t).stage (by simpa)

variable [r.Room] (s t)

/-- Patched stock, apart from requests on target label. -/
def patched : r.Stock i :=
  (s.seq.through (blockOf t.pos).castSucc).move t.perm

/-- Target placement. -/
def target (c : r.Cell i) : r.Step i :=
  if c ∈ s.early t then s.trial t t.pos c
  else .forward (s.patched t) t.label (s.walk t c) c

lemma target_cell (c) : (s.target t c).cell = c := by
  unfold target
  split <;> rfl

lemma target_label (c) : ∃ a, (s.target t c).prior = some (a, t.label) := by
  unfold target
  split
  · rename_i h
    rw [← (early_mem h).1]
    exact s.trial_label ..
  · exact ⟨_, rfl⟩

variable {s t}

lemma trial_eq_target (ht : t.Good) (hp : t.query p = t.label) (hc : c ∈ s.probe p) :
    s.trial t p c = s.target t c := by
  cases ht.only_pos hp
  simp [target, early, hp, hc]

lemma target_congr_start (he : s.seq = s'.seq) (h : s.start = s'.start) (hc : c ∈ s.start) :
    s.target t c = s'.target t c := by
  unfold target
  rw [early_congr he]
  split
  · exact trial_congr he (fun _ _ ↦ rfl) _
  · simp [patched, walk, Roll.thenVia, he, ← h, hc, early_congr he]

lemma Good.target_center (hs : s.Good) (ht : t.Good) (hc : c ∈ s.center) :
    s.target t c = (s.canonical (blockOf t.pos) c).move t.perm := by
  have h := hs.not_start hc
  have h' : c ∉ s.early t := fun he ↦ h (hs.early_subset t he)
  simp [target, canonical, Step.move_forward, ht.perm_spec.1, patched, walk, Roll.thenVia,
    h, h', hc]

lemma past_patched (ht : t.Good) (hp : p ≤ t.pos) :
    s.past t p ∪ batch (t.query p) (s.probe p) ⊆
      s.patched t ∪ batch t.label (s.early t) := by
  apply past_subset
  intro q hq
  by_cases h : t.query q = t.label
  · cases ht.only_pos h
    rw [h, early, ite_eq_left h]
    exact subset_union_right
  · refine Subset.trans ?_ subset_union_left
    rw [← ht.perm_spec.2 q h, ← move_batch]
    have hb : (blockOf q).castSucc ≤ (blockOf t.pos).castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (block_mono (hq.trans hp))
    exact Stock.move_subset _ (s.seq.batch_subset_through _ hb _)

lemma Good.patched_valid (hs : s.Good) (ht : t.Good) :
    Stock.Valid (s.patched t ∪ batch t.label univ) := by
  rw [← ht.perm_spec.1, ← move_batch, patched, ← Stock.move_union]
  exact (hs.fits.valid_plus _ .univ).move _

lemma Good.trial_valid (hs : s.Good) (ht : t.Good) (hp : p ≤ t.pos) (hc : c ∈ s.probe p) :
    (s.trial t p c).Valid := by
  have r := hs.past_rooted t p
  exact (hs.probe_stage hc).forward_valid r
    ((hs.patched_valid ht).of_subset (r.union (hs.probe_stem p).batch)
      ((past_patched ht hp).trans
        (union_subset_union (Subset.refl _) (batch_subset (subset_univ _)))))
    (past_fresh ht)

lemma Good.target_valid (hs : s.Good) (ht : t.Good) (c) :
    (s.target t c).Valid := by
  unfold target
  split
  · rename_i h
    exact hs.trial_valid ht le_rfl (early_mem h).2
  · rename_i h
    refine (hs.walk_stage h).forward_valid
      ((hs.fits.valid _).move _).rooted (hs.patched_valid ht) ?_
    rw [← ht.perm_spec.1]
    exact (s.seq.fresh_star _).move _

lemma Good.trial_target_compat (hs : s.Good) (ht : t.Good)
    (hp : p ≤ t.pos) (hc : c ∈ s.probe p) (d) :
    (s.trial t p c).Compat (s.target t d) := by
  unfold target
  split
  · rename_i h
    exact hs.trial_compat hc (early_mem h).2
  · rename_i h
    exact .inr (.inl ((hs.probe_stage hc).forward_before (hs.walk_stage h) (past_patched ht hp)))

lemma Good.target_compat (hs : s.Good) (ht : t.Good) (c d) :
    (s.target t c).Compat (s.target t d) := by
  by_cases h : c ∈ s.early t
  · rw [target, ite_eq_left h]
    exact hs.trial_target_compat ht le_rfl (early_mem h).2 d
  by_cases h' : d ∈ s.early t
  · apply Step.Compat.symm
    rw [target, ite_eq_left h']
    exact hs.trial_target_compat ht le_rfl (early_mem h').2 c
  rw [target, ite_eq_right h, target, ite_eq_right h']
  exact (hs.walk_good t).forward_compat (by simpa) (by simpa)

/-! ### Unified step API -/

variable (s t)

/-- Local step: `none` on target, `some p` for an extra trial. -/
def take (c : r.Cell i) : Option r.Pos → r.Step i
  | none => s.target t c
  | some p => s.trial t p c

def Allowed (c : r.Cell i) : Option r.Pos → Prop
  | none => True
  | some p => p ≤ t.pos ∧ c ∈ s.probe p ∧ t.query p ≠ t.label

lemma take_cell (c o) : (s.take t c o).cell = c := by
  cases o
  · exact s.target_cell ..
  · exact s.trial_cell ..

variable {s t} {o o' : Option r.Pos}

lemma Good.valid (hs : s.Good) (ht : t.Good) (h : s.Allowed t c o) :
    (s.take t c o).Valid := by
  cases o
  · exact hs.target_valid ht c
  · exact hs.trial_valid ht h.1 h.2.1

lemma Good.compat (hs : s.Good) (ht : t.Good) (h : s.Allowed t c o) (h' : s.Allowed t d o') :
    (s.take t c o).Compat (s.take t d o') := by
  cases o <;> cases o'
  · exact hs.target_compat ht ..
  · exact (hs.trial_target_compat ht h'.1 h'.2.1 c).symm
  · exact hs.trial_target_compat ht h.1 h.2.1 d
  · exact hs.trial_compat h.2.1 h'.2.1

lemma take_label (s : r.Script i) (t : r.Track i) (c o) :
    ∃ a, (s.take t c o).prior = some (a, o.elim t.label t.query) := by
  cases o
  · exact s.target_label ..
  · exact s.trial_label ..

lemma take_inj (ht : t.Good) (h : s.Allowed t c o) (h' : s.Allowed t d o')
    (e : s.take t c o = s.take t d o') : o = o' := by
  obtain ⟨_,hc⟩ := s.take_label t c o
  obtain ⟨_,hd⟩ := s.take_label t d o'
  rw [e, hd] at hc
  have he := (Prod.mk.inj (Option.some.inj hc.symm)).2
  cases o <;> cases o'
  · rfl
  · exact (h'.2.2 he.symm).elim
  · exact (h.2.2 he).elim
  · exact congrArg some (ht.inj he)

end Script

end OAI.NumberTheory.BSD.C04.G.Round
