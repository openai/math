module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Step

/-! Chain partitions into steps, telescoping, and observation keys for
recovering the target scores. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

universe u

variable {L : Type u} [RankLat L]

/-- A partition of a step, specified by pairwise separation and telescoping. -/
structure Parts (s : Step L) (p : Finset (Step L)) : Prop where
  valid : s.Valid
  step {r} : r ∈ p → r.Valid
  inside {r} : r ∈ p → r.Inside s
  apart : (p : Set (Step L)).Pairwise Step.Apart
  telescopes (e : L → ℝ) : ∑ r ∈ p, r.diff e = s.diff e

namespace Parts

variable {s t : Step L} {p q : Finset (Step L)}

lemma one (v : s.Valid) : Parts s {s} where
  valid := v
  step := by simpa
  inside := by simpa using s.inside_self
  apart := by simp
  telescopes _ := by simp

lemma append [DecidableEq (Step L)] {x y z : L}
    (h : Parts ⟨x, y⟩ p) (k : Parts ⟨y, z⟩ q) :
    Parts ⟨x, z⟩ (p ∪ q) := by
  have xy : x ≤ y := h.valid
  have yz : y ≤ z := k.valid
  have sep {a b} (ha : a ∈ p) (hb : b ∈ q) : a.hi ≤ b.lo :=
    (h.inside ha).2.trans (k.inside hb).1
  constructor
  · exact xy.trans yz
  · exact fun hr => (Finset.mem_union.mp hr).elim (fun e => h.step e) (fun e => k.step e)
  · intro r hr
    rcases Finset.mem_union.mp hr with e | e
    · exact (h.inside e).trans ⟨le_rfl, yz⟩
    · exact (k.inside e).trans ⟨xy, le_rfl⟩
  · rw [Finset.coe_union, Set.pairwise_union]
    exact ⟨h.apart, k.apart, fun _ a _ b _ => ⟨Or.inl (sep a b), Or.inr (sep a b)⟩⟩
  · intro f
    have e := Finset.sum_union_inter (s₁ := p) (s₂ := q) (f := fun r => r.diff f)
    have : ∑ r ∈ p ∩ q, r.diff f = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      obtain ⟨a, b⟩ := Finset.mem_inter.mp hr
      rw [Step.diff, (sep a b).antisymm (h.step a), sub_self]
    rw [this, add_zero, h.telescopes, k.telescopes] at e
    rw [e]
    simp only [Step.diff]
    ring

lemma extend (v : s.Valid) (q : Finset (Step L))
    (ok : ∀ r ∈ q, r.Valid)
    (inside : ∀ r ∈ q, r.Inside s)
    (apart : (q : Set (Step L)).Pairwise Step.Apart) :
    ∃ p, Parts s p ∧ q ⊆ p := by
  classical
  induction q using Finset.strongInductionOn generalizing s with
  | _ q ih =>
    rcases q.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · exact ⟨_, one v, by simp⟩
    have sub (r : Step L) (vr : r.Valid) :
        ∃ p, Parts r p ∧ ∀ z ∈ q, z ≠ t → z.Inside r → z ∈ p := by
      let a := q.filter (fun z => z ≠ t ∧ z.Inside r)
      have lt : a ⊂ q := Finset.filter_ssubset.mpr ⟨t, ht, by simp⟩
      obtain ⟨p, hp, inc⟩ := ih a lt vr (fun z hz => ok _ (lt.1 hz))
        (fun z hz => (Finset.mem_filter.mp hz).2.2) (apart.mono lt.1)
      exact ⟨p, hp, fun z hz h i => inc (Finset.mem_filter.mpr ⟨hz, h, i⟩)⟩
    obtain ⟨a, ha, ia⟩ := sub ⟨s.lo, t.lo⟩ (inside t ht).1
    obtain ⟨b, hb, ib⟩ := sub ⟨t.hi, s.hi⟩ (inside t ht).2
    refine ⟨_, ha.append ((one (ok t ht)).append hb), ?_⟩
    intro z hz
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases e : z = t
    · exact Or.inr (Or.inl e)
    rcases apart hz ht e with h | h
    · exact Or.inl (ia _ hz e ⟨(inside _ hz).1, h⟩)
    · exact Or.inr (Or.inr (ib _ hz e ⟨h, (inside _ hz).2⟩))

end Parts

variable [FlagTheory.{u}]

/-- Requirements on grades for simultaneous recovery of one or more
targets: true covariance will be seen, and grades on the step give a
single chain. -/
structure Step.Tracks (s : Step L) (T : Set (F L)) : Prop where
  clean : ∀ f ∈ T, ∀ g ∈ T, s.Exact f g
  chain : ∀ f ∈ T, ∀ g ∈ T, ∀ x ∈ UnitBand, ∀ y ∈ UnitBand,
    s.grade (cut f x) ≤ s.grade (cut g y) ∨ s.grade (cut g y) ≤ s.grade (cut f x)

structure Tracks (p : Finset (Step L)) (T : Set (F L)) : Prop extends Parts Step.full p where
  cap : ∀ f ∈ T, B01 f
  tracks : ∀ s ∈ p, s.Tracks T

/-- Single-factor flags used for observations. -/
inductive Obs (p : Finset (Step L)) (T : Set (F L)) : F L → Prop
  | lo {s} (hs : s ∈ p) : Obs p T (indic s.lo)
  | hi {s} (hs : s ∈ p) : Obs p T (indic s.hi)
  | part {s f} (hs : s ∈ p) (hf : f ∈ T) : Obs p T (s.piece f)

namespace Tracks
variable {p : Finset (Step L)} {T : Set (F L)}
  (h : Tracks p T) {s t : Step L} {f g : F L}
include h

lemma obs_cap (hf : Obs p T f) : B01 f := by
  cases hf with
  | lo => exact b01_indic _
  | hi => exact b01_indic _
  | part hs hf => exact Step.b01_piece _ (h.cap _ hf)

private def levels (s : Step L) (T : Set (F L)) : Set L :=
  insert s.lo (insert s.hi {u | ∃ f ∈ T, ∃ x ∈ UnitBand, u = s.grade (cut f x)})

private lemma level_inside (hs : s ∈ p) {u} (a : u ∈ levels s T) :
    s.lo ≤ u ∧ u ≤ s.hi := by
  rcases a with rfl | rfl | ⟨_, _, _, _, rfl⟩
  · exact ⟨le_rfl, h.step hs⟩
  · exact ⟨h.step hs, le_rfl⟩
  · exact ⟨s.lo_grade _, (h.step hs).grade_hi _⟩

private lemma levels_cmp (hs : s ∈ p) (ht : t ∈ p) {u v}
    (a : u ∈ levels s T) (b : v ∈ levels t T) :
    u ≤ v ∨ v ≤ u := by
  have i := h.level_inside hs a
  have j := h.level_inside ht b
  by_cases e : s = t
  · subst t
    rcases a with rfl | rfl | ⟨_, hf, _, hx, rfl⟩
    · exact Or.inl j.1
    · exact Or.inr j.2
    rcases b with rfl | rfl | ⟨_, hg, _, hy, rfl⟩
    · exact Or.inr i.1
    · exact Or.inl i.2
    exact (h.tracks _ hs).chain _ hf _ hg _ hx _ hy
  rcases h.apart hs ht e with l | r
  · exact Or.inl (i.2.trans (l.trans j.1))
  · exact Or.inr (j.2.trans (r.trans i.1))

omit h in
private lemma level (hf : Obs p T f) {x} (hx : x ∈ UnitBand) :
    ∃ s ∈ p, cut f x ∈ levels s T := by
  cases hf with
  | lo hs => exact ⟨_, hs, Or.inl (cut_indic _ hx)⟩
  | hi hs => exact ⟨_, hs, Or.inr (Or.inl (cut_indic _ hx))⟩
  | part hs hf => exact ⟨_, hs, Or.inr (Or.inr ⟨_, hf, _, hx, Step.cut_piece _ _ hx⟩)⟩

lemma obs_sorted (hs : s ∈ p) (hf : Obs p T f) : s.Sorted f := by
  intro x hx
  obtain ⟨_, ht, a⟩ := level hf hx
  exact h.levels_cmp hs ht (Or.inl rfl) a

/-- Any other flag (e.g., test or target) fits together with the observations. -/
lemma flat (g : F L) : ∃ A, MaxFlat A ∧ g ∈ A ∧ ∀ f, Obs p T f → f ∈ A := by
  let s : Set L := {x | ∃ a ∈ p, x ∈ levels a T}
  have c : IsChain (· ≤ ·) s := by
    rintro _ ⟨_, ha, a⟩ _ ⟨_, hb, b⟩ _
    exact h.levels_cmp ha hb a b
  have d : IsChain (· ≤ ·) (Set.range (cut g)) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    exact (le_total y x).imp (fun e => (isFil_cut g).anti e) (fun e => (isFil_cut g).anti e)
  obtain ⟨A, m, i, j⟩ := chains_flat (X := F L) c d
  refine ⟨A, m, m.of_cuts (fun x => j _ ⟨_, rfl⟩), fun f hf => m.of_cuts (fun x => ?_)⟩
  by_cases lo : x ≤ 0
  · rw [(h.obs_cap hf).low lo]
    exact m.patch.top_mem
  by_cases hi : x ≤ 1
  · exact i _ (level hf ⟨lt_of_not_ge lo, hi⟩)
  · rw [(h.obs_cap hf).high hi]
    exact m.patch.bot_mem

lemma sum_earn_of (hf : f ∈ T) (cap : B01 g) (exact' : ∀ s ∈ p, s.Exact f g) :
    ∑ s ∈ p, s.earn f g = pair f g := by
  have lo : indic ⊥ ≤ f := by
    have : indic (⊥ : L) = anchor 0 := ind_bot.trans (by simp)
    rw [this]
    exact (h.cap _ hf).1
  have hi : f ≤ indic ⊤ := (h.cap _ hf).2.trans (le_of_eq ind_top.symm)
  rw [Finset.sum_congr rfl (fun s hs => (exact' s hs).earn (h.step hs) (h.cap _ hf) cap),
    h.telescopes]
  change pair (indic ⊤ ⊓ f) g - pair (indic ⊥ ⊓ f) g = _
  rw [inf_eq_right.mpr hi, inf_eq_left.mpr lo]
  change pair f g - bill g ⊥ = _
  rw [bill_bot, sub_zero]

lemma sum_earn (hf : f ∈ T) (hg : g ∈ T) :
    ∑ s ∈ p, s.earn f g = pair f g :=
  h.sum_earn_of hf (h.cap _ hg) (fun _ hs => (h.tracks _ hs).clean _ hf _ hg)

lemma sum_earn_obs (hf : f ∈ T) (hg : Obs p T g) :
    ∑ s ∈ p, s.earn f g = pair f g :=
  h.sum_earn_of hf (h.obs_cap hg) (fun _ hs => Step.exact_sorted (h.step hs) (h.obs_sorted hs hg) f)

/-- Capture covariance savings from selected steps with known grade lower bounds. -/
lemma sum_earn_le (hf : f ∈ T) {u : ℝ} (hg : g ≤ anchor u)
    {ι : Type*} [Fintype ι] {r : ι → Step L} {a : ι → ℝ}
    (inj : Function.Injective r) (mem : ∀ i, r i ∈ p)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (solid : ∀ i, (r i).Solid f (a i)) :
    ∑ s ∈ p, s.earn f g ≤
      u * len f - ∑ i, a i * (u * (r i).rank - (r i).diff (bill g)) := by
  classical
  rw [← Step.full_diff, ← h.telescopes, Finset.mul_sum, le_sub_comm, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.univ.image r ⊆ p from Finset.image_subset_iff.mpr fun i _ => mem i)
    (fun _ hs _ => sub_nonneg.mpr (Step.earn_le (h.step hs) (h.cap _ hf) hg)))
  rw [Finset.sum_image inj.injOn]
  exact Finset.sum_le_sum fun i _ =>
    le_sub_comm.mp ((solid i).earn (ha i) (h.step (mem i)) (h.cap _ hf) hg)

lemma captured (hf : f ∈ T)
    {ι : Type*} [Fintype ι] {r : ι → Step L} {a : ι → ℝ}
    (inj : Function.Injective r) (mem : ∀ i, r i ∈ p)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (solid : ∀ i, (r i).Solid f (a i)) :
    ∑ i, a i * (r i).rank ≤ len f := by
  classical
  have nn (s) (hs : s ∈ p) : 0 ≤ s.diff (bill f) := by
    have := (h.step hs).diff_mono (h.cap _ hf).1
    rwa [Step.diff_anchor, zero_mul] at this
  rw [← Step.full_diff, ← h.telescopes]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.univ.image r ⊆ p from Finset.image_subset_iff.mpr fun i _ => mem i)
    (fun _ hs _ => nn _ hs))
  rw [Finset.sum_image inj.injOn]
  exact Finset.sum_le_sum fun i _ =>
    (solid i).diff (ha i) (h.step (mem i)) (h.cap _ hf)

end Tracks

end OAI.NumberTheory.BSD.RADCOM.Find.Search
