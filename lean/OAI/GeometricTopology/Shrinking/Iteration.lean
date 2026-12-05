module

public import OAI.GeometricTopology.Shrinking.NullFamily
public import Mathlib.Topology.MetricSpace.Thickening

namespace OAI

@[expose] public section
namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Filter Metric

set_option autoImplicit false
noncomputable section

/-!
A proof for the starlike shrinking step with a scalar epidemic (slowly varying as function
of distance to the entire star, not just point) — build a *single* time-independent radial
map `f(z) = φ(infDist z A) • z` rather than trying to estimate a composition of increasingly
steep local radial squeezes. This part uses alternating scales for the distance coordinate.
-/

namespace DisjointNullFamily
variable {X : Type*} [MetricSpace X] {A : Set X} {C : Set (Set X)}

lemma uniform_distance_bound (a : IsCompact A) (b : A.Nonempty) (v : DisjointNullFamily A C)
    {δ : ℝ} (h : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ S ∈ C, ∀ x ∈ S, infDist x A < ε → ∀ y ∈ S, infDist y A < δ := by
  obtain ⟨f, k, o,-, W⟩ := v.exists_small_neighborhood (half_pos h) (show univ ∈ 𝓝ˢ A from univ_mem)
  obtain ⟨d, e, E⟩ := a.exists_thickening_subset_open o (subset_of_mem_nhdsSet k)
  refine ⟨min (δ/2) d, lt_min (half_pos h) e, fun S u x b' t y v => ?_⟩
  have P := W S u (fun m => disjoint_left.mp m (E ((mem_thickening_iff_infDist_lt b).mpr
    (lt_of_lt_of_le t (min_le_right ..)))) b')
  have p : dist y x < δ/2 := P y v x b'
  have q := t.trans_le (min_le_left ..)
  exact infDist_le_infDist_add_dist.trans_lt (by linarith)

structure RadialProfile (A : Set X) (C : Set (Set X)) (d r s : ℝ) where
  profile : ℝ → ℝ
  cont : Continuous profile
  mono : Monotone profile
  zero : profile 0 = 0
  eventually_constant (x : ℝ) : s ≤ x → profile x = r
  oscillation_bound (S : Set X) (u : S ∈ C) (x y : X) : x ∈ S → y ∈ S → profile (infDist x A) - profile (infDist y A) ≤ d

lemma exists_monotone_cutoff {r w : ℝ} (t : r < w) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ (∀ x ≤ r, f x = 0) ∧ (∀ x ≥ w, f x = 1) ∧
      (∀ x, f x ∈ Icc 0 1) ∧ (∀ x > r, 0 < f x) := by
  let f (x : ℝ) := max 0 (min 1 ((x-r)/(w-r)))
  refine ⟨f, by unfold f; fun_prop, fun x y h => ?_, fun x p => ?_, fun x p => ?_, fun x => ?_, fun x u => ?_⟩
  · unfold f; gcongr
  · exact max_eq_left ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p) (sub_nonneg.mpr t.le)))
  · unfold f; rw [min_eq_left ((one_le_div (sub_pos.mpr t)).mpr (by linarith))]; simp
  · exact ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  · exact lt_of_lt_of_le (lt_min zero_lt_one (div_pos (sub_pos.mpr u) (sub_pos.mpr t))) (le_max_right ..)

theorem exists_radialProfile (a : IsCompact A) (b : A.Nonempty) (v : DisjointNullFamily A C) {s : ℝ}
    (d : 0 < s) (n : ℕ) : Nonempty (RadialProfile A C 1 n s) := by
  induction n generalizing s with
  | zero => exact ⟨⟨fun _ => 0, continuous_const, monotone_const, rfl, fun x h => by simp, fun S u x y h k => by simp⟩⟩
  | succ n i =>
    obtain ⟨e, h, j⟩ := uniform_distance_bound a b v (half_pos d)
    obtain ⟨p⟩ := i (lt_min h (half_pos d))
    let W := min e (s/2)
    obtain ⟨f, k, v, q, r, A0,-⟩ := exists_monotone_cutoff (half_lt_self d)
    have H (S : Set X) (u : S ∈ C) : (∀ x ∈ S, p.profile (infDist x A) = n) ∨
        ∀ x ∈ S, f (infDist x A) = 0 := by
      by_cases m : ∃ x ∈ S, infDist x A < W
      · obtain ⟨x, X, j'⟩ := m; exact Or.inr (fun y t => q _ (j S u x X (j'.trans_le (min_le_left ..)) y t).le)
      exact Or.inl (fun x k => p.eventually_constant _ (le_of_not_gt (fun h => m ⟨x, k, h⟩)))
    refine ⟨{
      profile := fun x => p.profile x + f x
      cont := p.cont.add k
      mono := p.mono.add v
      zero := by rw [p.zero, q 0 (half_pos d).le, add_zero]
      eventually_constant := ?t
      oscillation_bound := ?u }⟩
    case t =>
      intro x h; rw [Nat.cast_add_one, p.eventually_constant x ((min_le_right ..).trans ((half_le_self d.le).trans h)), r x h]
    case u =>
      intro S b x y c d
      rcases H S b with t|t
      · have q := (A0 (infDist x A)).2; have r := (A0 (infDist y A)).1
        have h := t x c; have k := t y d; linarith
      simpa [t x c, t y d] using (p.oscillation_bound S b x y c d)

theorem exists_oscillation_bound (a : IsCompact A) (b : A.Nonempty) (v : DisjointNullFamily A C)
    {s ε : ℝ} (d : 0 < s) (e : 0 < ε) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ f 0 = 0 ∧ (∀ x ≥ s, f x = 1) ∧
      (∀ x > 0, 0 < f x) ∧ ∀ S ∈ C, ∀ x ∈ S, ∀ y ∈ S, |f (infDist x A) - f (infDist y A)| ≤ ε := by
  obtain ⟨n, h⟩ := exists_nat_gt (2/ε)
  obtain ⟨p⟩ := exists_radialProfile a b v d n
  obtain ⟨f, k, u, q, r, w, t⟩ := exists_monotone_cutoff d
  let g (x : ℝ) := (p.profile x + f x)/(n+1)
  have o : 0 < (n : ℝ)+1 := by positivity
  refine ⟨g, p.cont.add k |>.div_const _, (p.mono.add u).div_const o.le,?_,?_,?_, fun S v x X y Y => ?_⟩
  · unfold g; rw [p.zero, q 0 le_rfl]; simp
  · intro x h; unfold g; rw [p.eventually_constant x h, r x h, div_self o.ne']
  · intro x v; exact div_pos (add_pos_of_nonneg_of_pos (p.zero ▸ p.mono v.le) (t x v)) o
  have H {x y v u : ℝ} (b : x-y ≤ 1) (c : v-u ≤ 1) :
      (x+v)/((n : ℝ)+1) - (y+u)/(n+1) ≤ ε := by
    rw [← sub_div, div_le_iff₀ o]; have m := (div_lt_iff₀ e).mp h; linarith
  apply abs_le.mpr; constructor
  · have a := H (p.oscillation_bound _ v y x Y X) (show f (infDist y A) - f (infDist x A) ≤ 1 from
      by linarith [(w (infDist x A)).1, (w (infDist y A)).2])
    unfold g; linarith
  apply H (p.oscillation_bound _ v x y X Y); linarith [(w (infDist y A)).1, (w (infDist x A)).2]

end DisjointNullFamily
end
end GeometricTopology.Shrinking

end

end OAI
