module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Partition
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Plane

/-! Gaussian decoding from graded score keys on a tuple-lift tape.

The observation keys occupy single factors. Thus the partition and
target-tracking hypotheses are factorwise. Step increments (using
indicator endpoint keys) have formulas here to support later Gaussian tests.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.M.Gauss MeasureTheory
open scoped BigOperators

universe u
variable [FlagTheory.{u}]

abbrev Keys (L : Type u) [RankLat L] (ι : Type*) := ι → F L

variable {L R : Type u} [RankLat L] [RankLat R] {ι : Type*}

open Classical in
def single (i : ι) (f : F L) : Keys L ι := fun j => if j = i then f else 0

lemma single_eq (i : ι) (f : F L) : single i f i = f := by simp [single]

lemma single_ne {i j : ι} (h : j ≠ i) (f : F L) : single i f j = 0 := by simp [single, h]

/-- Step increment. -/
def incr (i : ι) (s : Step L) : RV (Keys L ι) :=
  coord (single i (indic s.hi)) - coord (single i (indic s.lo))

def Step.Marked (s : Step L) (i : ι) (q : Set (Keys L ι)) : Prop :=
  single i (indic s.lo) ∈ q ∧ single i (indic s.hi) ∈ q

lemma Step.Marked.meas {q} {i : ι} {s : Step L} (h : s.Marked i q) :
    Measurable[fields q] (incr i s) :=
  (fields_eval h.2).sub (fields_eval h.1)

lemma Step.Marked.mono {q r} {i : ι} {s : Step L} (h : s.Marked i q) (sub : q ⊆ r) :
    s.Marked i r :=
  ⟨sub h.1, sub h.2⟩

variable [Fintype ι] {T : Tape L R ι} {i j : ι} {f g : F L} {s t : Step L} {k : Keys L ι}

section
variable (W : Plane T.lift)

lemma single_cov (hi : single i f ∈ W.keys) (hk : k ∈ W.keys) :
    W.c (coord (single i f)) (coord k) = pair f (k i) / Fintype.card ι := by
  rw [T.cov W hi hk, Finset.expect_eq_sum_div_card,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Finset.card_univ, single_eq]
  intro j _ h
  simp [single_ne h]

lemma incr_cov (h : s.Marked i W.keys) (hk : k ∈ W.keys) :
    W.c (incr i s) (coord k) = s.diff (bill (k i)) / Fintype.card ι := by
  rw [incr, Model.c_sub_left, single_cov W h.2 hk, single_cov W h.1 hk, ← sub_div]
  rfl

lemma incr_var (h : s.Marked i W.keys) (v : s.Valid) :
    W.c (incr i s) (incr i s) = s.rank / Fintype.card ι := by
  conv => lhs; arg 3; unfold incr
  rw [Model.c_sub_right, incr_cov W h h.2, incr_cov W h h.1, single_eq, single_eq]
  simp [Step.diff, Step.rank, bill_indic, inf_eq_left.mpr v, inf_eq_right.mpr v]

lemma incr_zero (h : s.Marked i W.keys) (g : t.Marked j W.keys)
    (vs : s.Valid) (vt : t.Valid) (sep : i = j → s.Apart t) :
    W.c (incr i s) (incr j t) = 0 := by
  conv => lhs; arg 3; unfold incr
  rw [Model.c_sub_right, incr_cov W h g.2, incr_cov W h g.1]
  by_cases e : i = j
  · subst j
    simp only [single_eq, Step.diff, bill_indic]
    have ls : s.lo ≤ s.hi := vs
    have lt : t.lo ≤ t.hi := vt
    rcases sep rfl with l | l
    · rw [inf_eq_left.mpr (l.trans lt), inf_eq_left.mpr (ls.trans (l.trans lt)),
        inf_eq_left.mpr l, inf_eq_left.mpr (ls.trans l), sub_self]
    · rw [inf_eq_right.mpr (l.trans ls), inf_eq_right.mpr l,
        inf_eq_right.mpr (lt.trans (l.trans ls)), inf_eq_right.mpr (lt.trans l),
        sub_self, sub_self, sub_self]
  · rw [single_ne e, single_ne e, sub_self]

end

structure Decoder (L : Type u) [RankLat L] (ι : Type*) where
  p : ι → Finset (Step L)
  targets : Set (F L)
  tracks (i : ι) : Tracks (p i) targets

namespace Decoder
variable (D : Decoder L ι)

def keys : Set (Keys L ι) :=
  {k | ∃ i f, Obs (D.p i) D.targets f ∧ k = single i f}

def score (f : F L) : RV (Keys L ι) :=
  ∑ i, ∑ s ∈ D.p i,
    (coord (single i (s.piece f)) - coord (single i (indic s.lo)))

omit [Fintype ι] in
lemma key (o : Obs (D.p i) D.targets f) : single i f ∈ D.keys :=
  ⟨i, f, o, rfl⟩

omit [Fintype ι] in
lemma marked (hs : s ∈ D.p i) : s.Marked i D.keys :=
  ⟨D.key (.lo hs), D.key (.hi hs)⟩

lemma meas (hf : f ∈ D.targets) : Measurable[fields D.keys] (D.score f) := by
  show Measurable[fields D.keys] (fun ω => D.score f ω)
  simp only [score, RV.sum_eval]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun _ hs =>
    (fields_eval (D.key (.part hs hf))).sub (fields_eval (D.key (.lo hs)))

lemma extend (T : Tape L R ι) (one : total R = 1) (k : Keys L ι) :
    ∃ W : Plane T.lift, D.keys ⊆ W.keys ∧ k ∈ W.keys := by
  choose A m a b using fun i => (D.tracks i).flat (k i)
  obtain ⟨W, e⟩ := T.plane one (fun i => (m i).flat)
  refine ⟨W, ?_⟩
  rw [e]
  refine ⟨?_, a⟩
  rintro _ ⟨i, f, o, rfl⟩ j
  by_cases h : j = i
  · rw [h, single_eq]; exact b i f o
  · rw [single_ne h]; exact (m j).flat.zero_mem

variable (W : Plane T.lift) (h : D.keys ⊆ W.keys)
include h

/-- Against an external key, get grading earnings (not necessarily
true covariance). -/
lemma cov (hf : f ∈ D.targets) (hk : k ∈ W.keys) :
    W.c (D.score f) (coord k) = 𝔼 i, ∑ s ∈ D.p i, s.earn f (k i) := by
  simp only [score, Model.c_sum_left, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s hs => ?_
  rw [Model.c_sub_left, single_cov W (h (D.key (.part hs hf))) hk,
    single_cov W (h (D.key (.lo hs))) hk, ← sub_div]
  rfl

lemma obs_cov (o : Obs (D.p i) D.targets g) (hf : f ∈ D.targets) :
    W.c (coord (single i g)) (D.score f) = pair g f / Fintype.card ι := by
  rw [Model.symm, D.cov W h hf (h (D.key o)), Finset.expect_eq_sum_div_card,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _), single_eq, (D.tracks i).sum_earn_obs hf o,
    pair_comm, Finset.card_univ]
  intro j _ hj
  simp [single_ne hj, Step.earn, bill]

lemma cross (hs : s ∈ D.p i) (hf : f ∈ D.targets) :
    W.c (incr i s) (D.score f) = s.diff (bill f) / Fintype.card ι := by
  rw [incr, Model.c_sub_left, D.obs_cov W h (.hi hs) hf, D.obs_cov W h (.lo hs) hf, ← sub_div]
  rfl

variable [Nonempty ι]

lemma scores (hf : f ∈ D.targets) (hg : g ∈ D.targets) :
    W.c (D.score f) (D.score g) = pair f g := by
  have e : pair f g = 𝔼 i, ∑ s ∈ D.p i, s.earn f g := by
    simp only [(D.tracks _).sum_earn hf hg, Fintype.expect_const]
  conv => lhs; arg 2; unfold score
  rw [e]
  simp only [Model.c_sum_left, Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s hs => ?_
  rw [Model.c_sub_left, D.obs_cov W h (.part hs hf) hg, D.obs_cov W h (.lo hs) hg, ← sub_div]
  rfl

/-- On planes also supporting the true target key, reconstruction
is almost surely exact. -/
lemma decode (hf : f ∈ D.targets) (hk : (fun _ => f) ∈ W.keys) :
    ∀ᵐ ω ∂W.P, D.score f ω = ω (fun _ => f) := by
  let k : Keys L ι := fun _ => f
  have e : W.c (D.score f - coord k) (D.score f - coord k) = 0 := by
    rw [Model.c_sub_left, Model.c_sub_right, Model.c_sub_right, Model.symm _ (coord k) (D.score f),
      D.scores W h hf hf, D.cov W h hf hk, T.cov W hk hk]
    simp only [(D.tracks _).sum_earn hf hf, Fintype.expect_const, sub_self]
  simpa [sub_eq_zero] using W.toModel.zero_ae _ e

end Decoder

end OAI.NumberTheory.BSD.RADCOM.Find.Search
