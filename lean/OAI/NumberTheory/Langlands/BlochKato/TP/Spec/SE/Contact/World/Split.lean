module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.World.Quot

/-!
# Plot confinement and splitting before quotient

Scalars fit at a positive infinitesimal radial coordinate. Weaken marks
using plot confinement, and lift signal splitting to the raw algebra.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.World

open Tap NNReal

variable {ι : Type}

private lemma neg_neg_dir (d : Dir ι) : - -d = d := by
  rcases d with ⟨_, _ | _⟩ <;> rfl

private lemma allowed_side (p : Page ι) (d : Dir ι) (b : ℝ) :
    Allows (.edge (d.key p)) (-b) ∨ Allows (.edge ((-d).key p)) (- -b) := by
  rcases d with ⟨u, _ | _⟩
  · change -b ≤ 0 ∨ - -b < 0
    simp only [neg_nonpos, neg_neg]
    exact le_or_gt ..
  · change -b < 0 ∨ - -b ≤ 0
    simp only [neg_neg, neg_neg_iff_pos]
    exact lt_or_ge ..

section Origin

open Filter Topology

private def εmom (t : ℝ) : Mom ι :=
  WithLp.toLp 2 (Option.elim · t (fun _ => 0))

private lemma rad_ε (t : ℝ) : rad (εmom (ι := ι) t) = t := rfl

private lemma val_ε (d : Axis ι) (t : ℝ) : d.val (εmom t) = t := by
  cases d with
  | vert => rfl
  | side i pos =>
    cases pos
    · exact add_zero t
    · exact sub_zero t

private lemma holds_ε {d : Dir ι} {p b} (h : Allows (.edge (d.key p)) (-b)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), d.val (εmom t) < b := by
  simp only [Dir.val, val_ε]
  rcases d with ⟨u, _ | _⟩
  · change -b ≤ 0 at h
    exact (eventually_mem_nhdsWithin).mono fun _ ht =>
      (neg_neg_of_pos ht).trans_le (neg_nonpos.mp h)
  · change -b < 0 at h
    exact (eventually_lt_nhds (neg_neg_iff_pos.mp h)).filter_mono nhdsWithin_le_nhds

private lemma limit {P : Plot ι} {h k c c' : ℝ}
    (a : ∀ d b, (d, b) ∈ P.tests → Allows (.edge (d.key P.page)) (-b))
    (le : ∀ ξ ∈ P.region 0, k - c' * rad ξ ≤ h - c * rad ξ) : k ≤ h := by
  have ok : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ m ∈ P.tests, m.1.val (εmom t) < m.2 :=
    (eventually_all_finite P.tests.finite_toSet).mpr (fun m e => holds_ε (a _ _ e))
  have lim (h c : ℝ) : Tendsto (fun t : ℝ => h - c * t) (𝓝[>] 0) (𝓝 h) := by
    have u : Continuous (fun t : ℝ => h - c * t) := by fun_prop
    simpa using (u.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine le_of_tendsto_of_tendsto (lim k c') (lim h c) ?_
  filter_upwards [ok, eventually_mem_nhdsWithin] with t ok pos
  rw [← rad_ε (ι := ι) t]
  exact le _ ⟨pos, fun _ _ m => ok _ m⟩

end Origin

variable {A Row : Type} [Ring A] [Algebra ℚ A] (W : World ι A Row)
  {x : W.raw} {P : Plot ι} {h k : ℝ} {c c' : ℝ≥0}

/-- Plot tags for a raw element. -/
def tagged (P : Plot ι) (x : W.raw) : Prop :=
  ∀ d b, (d, b) ∈ P.tests → x ∈ W.facet P.page d b

lemma tagged_nil (p) (x) : W.tagged ⟨p, []⟩ x := by simp [tagged]

lemma tagged_cons (p) (L) (d b) (x) :
    W.tagged ⟨p, (d, b)::L⟩ x ↔ x ∈ W.facet p d b ∧ W.tagged ⟨p, L⟩ x := by
  constructor
  · intro t
    exact ⟨t d b (by simp), fun d b m => t d b (List.mem_cons_of_mem _ m)⟩
  · rintro ⟨s, t⟩ u v m
    rcases List.mem_cons.mp m with e | m
    · cases e; exact s
    · exact t _ _ m

lemma tagged_one (p) (d b) (x) :
    W.tagged ⟨p, [(d, b)]⟩ x ↔ x ∈ W.facet p d b := by rw [tagged_cons]; simp [tagged_nil]

lemma bundle_tail (t : W.tagged P x) (m : x ∈ W.mark c h) :
    ∃ l, (Bundle.mk P l c h).taps (tail x.val) ⊆ W.scene :=
  (W.based x).imp (fun _ b => taps_iff.mpr ⟨b, m.1, fun d k e => (t d k e).1⟩)

lemma transport (t : W.tagged P x) (m : x ∈ W.mark c h)
    (le : ∀ ξ ∈ P.region 0, k - c' * rad ξ ≤ h - c * rad ξ) : x ∈ W.mark c' k := by
  obtain ⟨l, old⟩ := W.bundle_tail t m
  constructor
  · refine W.free (.mark _ _ _ _ ?_) old
    exact fun ξ e => le ξ ⟨W.pos.trans e.1, e.2⟩
  · intro nz
    exact (limit (fun d b e => (t d b e).2 nz) le).trans (m.2 nz)

lemma null_of_empty (empty : ∀ ξ ∈ P.inside, ¬ 0 < rad ξ) (t : W.tagged P x) :
    W.Q x = 0 := by
  obtain ⟨h, m⟩ := W.mark_all 0 x
  exact W.null_iff.mpr (fun _ => W.transport t m (fun ξ e => (empty ξ e.2 e.1).elim))

lemma null_of_opposite {p d b}
    (s : x ∈ W.facet p d b) (t : x ∈ W.facet p (-d) (-b)) : W.Q x = 0 := by
  apply W.null_of_empty (P := ⟨p, [(d, b), (-d, -b)]⟩)
  · intro ξ e _
    have hd : (-d).val ξ = -d.val ξ := by
      rcases d with ⟨_, _ | _⟩
      · exact (neg_neg _).symm
      · rfl
    exact not_lt_of_gt (e d b (by simp)) (neg_lt_neg_iff.mp
      (by rw [← hd]; exact e (-d) (-b) (by simp)))
  · exact (W.tagged_cons ..).mpr ⟨s, (W.tagged_one ..).mpr t⟩

private lemma split_when (t : W.tagged P x) (m : x ∈ W.mark c h)
    {d b} (ok : Allows (.edge ((-d).key P.page)) (- -b)) :
    ∃ y ∈ W.facet P.page d b, x - y ∈ W.facet P.page (-d) (-b) ∧
      y ∈ W.mark c h ∧ W.tagged P y := by
  obtain ⟨l, old⟩ := W.bundle_tail t m
  obtain ⟨i, add⟩ := W.split _ _ old d b
  unfold Bundle.split at add
  rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.union_subset_iff, taps_iff] at add
  obtain ⟨plus, minus, ⟨base, my, ty⟩, -⟩ := add
  have based : W.Based (X i) := ⟨_, base⟩
  let y := based.raw
  have z : apex y.val = 0 := based.apex_zero
  refine ⟨y, (W.tap_iff _ z).mpr plus, ⟨?_, fun _ => ok⟩, (W.tap_iff _ z).mpr my,
    fun d b e => (W.tap_iff _ z).mpr (ty d b e)⟩
  change (tail (x.val - y.val), _, - -b) ∈ _
  rw [map_sub, tail_self z, neg_neg]
  exact minus

lemma split_tagged (t : W.tagged P x) (m : x ∈ W.mark c h) (d b) :
    ∃ y ∈ W.facet P.page d b, x - y ∈ W.facet P.page (-d) (-b) ∧
      y ∈ W.mark c h ∧ W.tagged P y := by
  rcases allowed_side P.page d b with a | a
  · obtain ⟨y, pos, neg, my, ty⟩ := W.split_when t m (d := -d) (b := -b)
      (by rw [neg_neg_dir, neg_neg]; exact a)
    rw [neg_neg_dir, neg_neg] at neg
    exact ⟨x - y, neg, by rwa [sub_sub_cancel], sub_mem m my,
      fun d b e => sub_mem (t d b e) (ty d b e)⟩
  · exact W.split_when t m a

lemma split_mark (m : x ∈ W.mark c h) (p d b) :
    ∃ y ∈ W.facet p d b, x - y ∈ W.facet p (-d) (-b) ∧ y ∈ W.mark c h := by
  obtain ⟨y, s, t, n, -⟩ := W.split_tagged (W.tagged_nil p _) m d b
  exact ⟨y, s, t, n⟩

lemma null_of_opposite_mod {p d b} {y : W.raw}
    (s : x ∈ W.facet p d b) (t : y ∈ W.facet p (-d) (-b))
    (e : W.Q x = W.Q y) : W.Q x = 0 := by
  apply W.null_iff.mpr
  intro h
  have en : W.Q (x - y) = 0 := by rw [map_sub, e, sub_self]
  obtain ⟨u, pos, neg, m⟩ := W.split_mark (W.mark_of_null en 0 h) p d b
  have n := add_mem neg t
  rw [show x - y - u + y = x - u by abel] at n
  have z := W.null_of_opposite (sub_mem s pos) n
  rw [map_sub, sub_eq_zero] at z
  exact W.mark_of_eq m z.symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.World
