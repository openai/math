module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A summably narrow coordinatewise strong unit
-/

@[expose] public section
noncomputable section

open Filter
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

/-- Tacit background and pad. -/
structure Kit (A : Chart P) (w : Widths) where
  H (n : ℕ) : Local P n
  lw_H {n : ℕ} (i : Axes n) : A.lw i (H n) = w.refWidth (ax n i)
  D (n : ℕ) : Local P n
  nonneg (n : ℕ) : 0 ≤ D n
  bound (c : Cost P) : ∃ t : ℝ, 0 < t ∧ ∀ n, restrict n c ≤ t • D n
  weight : Axis → ℝ
  pos (i : Axis) : 0 < weight i
  sum (s : Finset Axis) : ∑ i ∈ s, weight i ≤ 1
  lw_D {n : ℕ} (i : Axes n) :
    A.lw i (D n) = weight (ax n i) * w.refWidth (ax n i)

private theorem half_pair (r : ℝ) (hr : 0 < r) : Strong (r/2, r/2) where
  nonneg := ⟨(half_pos hr).le, (half_pos hr).le⟩
  bound x := by
    obtain ⟨t, ht, h1, h2⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((eventually_ge_atTop (x.1 / (r/2))).and (eventually_ge_atTop (x.2 / (r/2))))).exists
    exact ⟨t, ht, (div_le_iff₀ (half_pos hr)).mp h1, (div_le_iff₀ (half_pos hr)).mp h2⟩

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]

private theorem eventually_strong {ι : Type} {e : ι → P} (he : ∀ i, Strong (e i))
    (c : ι →₀ P) : ∀ᶠ t : ℝ in atTop, ∀ i, c i ≤ t • e i := by
  have major : ∀ᶠ t : ℝ in atTop, ∀ i ∈ c.support, c i ≤ t • e i := by
    rw [eventually_all_finset]
    intro i _
    obtain ⟨t, _, h⟩ := (he i).bound (c i)
    exact (eventually_ge_atTop t).mono fun _ ht =>
      h.trans (smul_le_smul_of_nonneg_right ht (he i).nonneg)
  filter_upwards [major, eventually_ge_atTop (0 : ℝ)] with t h ht i
  by_cases hi : c i = 0
  · exact hi.trans_le (smul_nonneg ht (he i).nonneg)
  · exact h i (Finsupp.mem_support_iff.mpr hi)

omit [IsOrderedAddMonoid P] in
private theorem get_strong (he : ∃ e : P, Strong e) (A : Chart P)
    (r : ℝ) (hr : 0 < r) : ∃ p, Strong p ∧ A.width p = r := by
  obtain ⟨e, he⟩ := he
  have hp : 0 < A.width e := by
    obtain ⟨t, ht, h⟩ := he.bound A.H
    have := A.mono h
    rw [A.width_H, map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_right (one_pos.trans_le this) ht.le
  have hc := div_pos hr hp
  refine ⟨_ • e, ⟨smul_nonneg hc.le he.nonneg, ?_⟩,
    by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne']⟩
  intro x
  obtain ⟨t, ht, h⟩ := he.bound x
  exact ⟨_, div_pos ht hc, by simpa only [smul_smul, div_mul_cancel₀ _ hc.ne']⟩

theorem kit_nonempty (he : ∃ e : P, Strong e) (A : Chart P) (w : Widths) :
    Nonempty (Kit A w) := by
  obtain ⟨f, hf, hsum⟩ := (Set.countable_univ (α := Axis)).exists_pos_forall_sum_le one_pos
  let g i := f i * w.refWidth i
  have hg (i) : 0 < g i := mul_pos (hf _) (w.pos _)
  choose p hp hp' using fun i => get_strong he A _ (hg (.inl i))
  let m q := (g (.inr q) / 2, g (.inr q) / 2)
  have hm (q) : Strong (m q) := half_pair _ (hg _)
  exact ⟨{
    H n := (fun i => w.b i • A.H, fun q => (w.l q.2, 0))
    lw_H := by rintro _ (i | q) <;> simp
    D n := (fun i => p i, fun q => m (q.1, q.2))
    nonneg := fun _ => ⟨fun _ => (hp _).nonneg, fun _ => (hm _).nonneg⟩
    bound := fun c => by
      obtain ⟨t, ht, h1, h2⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        ((eventually_strong hp c.1).and (eventually_strong hm c.2))).exists
      exact ⟨t, ht, fun _ => ⟨fun _ => h1 _, fun _ => h2 _⟩⟩
    weight := f
    pos := hf
    sum := fun s => hsum s (Set.subset_univ _)
    lw_D := by rintro _ (i | q); exact hp' _; exact add_halves _
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
