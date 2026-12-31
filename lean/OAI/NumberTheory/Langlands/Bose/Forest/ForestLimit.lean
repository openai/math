module

public import OAI.NumberTheory.Langlands.Bose.Forest
import OAI.NumberTheory.Langlands.Bose.Forest.ForestModel

/-!
# Forest insertion

Perturb path fees down (stable coverage) and pass to the limit from
distinct-fee comparison.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Forest

open Tensor Filter Topology _root_.MeasureTheory

variable {E : Type}

private theorem perturb (t : Finset (AffineEnd E)) {ε : ℝ} (he : 0 < ε) :
    ∃ t' : Finset (AffineEnd E),
      Set.InjOn Prod.snd (t' : Set (AffineEnd E)) ∧
      ∀ a ∈ t, ∃ b ∈ t', b.1 = a.1 ∧ a.2-ε ≤ b.2 ∧ b.2 ≤ a.2 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨t', inj, h⟩ := ih
    obtain ⟨r, ⟨hr, hr'⟩, nr⟩ := (Set.Ioo_infinite (sub_lt_self a.2 he)).exists_notMem_finset
      (t'.image Prod.snd)
    refine ⟨insert (a.1, r) t', ?_, fun b hb => ?_⟩
    · intro u hu v hv e
      rcases Finset.mem_insert.mp hu with rfl|hu'
      · rcases Finset.mem_insert.mp hv with rfl|hv'
        · rfl
        · exact (nr (Finset.mem_image.mpr ⟨_, hv', e.symm⟩)).elim
      · rcases Finset.mem_insert.mp hv with rfl|hv'
        · exact (nr (Finset.mem_image.mpr ⟨_, hu', e⟩)).elim
        · exact inj hu' hv' e
    · rcases Finset.mem_insert.mp hb with rfl|hb'
      · exact ⟨_, Finset.mem_insert_self .., rfl, hr.le, hr'.le⟩
      obtain ⟨c, hc, l⟩ := h b hb'
      exact ⟨c, Finset.mem_insert_of_mem hc, l⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type} [Fintype J] [Nonempty J] {P : J → Fan E}
  {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {q : ℕ} {σ : Stage E K} {s : Back E K A} {x : Sheet E A} {y : A}

private theorem approx (paths : ∀ j, Path (P j) σ q s x y) {ε : ℝ} (he : 0 < ε) :
    ∃ (P' : J → Fan E) (t : Finset (AffineEnd E)),
      On P' t ∧ Set.InjOn Prod.snd (t : Set (AffineEnd E)) ∧
      (∀ j, Path (P' j) σ q s x y) ∧ (fun z => profile P z - ε) ≤ profile P' := by
  classical
  obtain ⟨t, inj, h⟩ := perturb (Finset.univ.biUnion (fun j => (P j).set)) he
  choose b hb h1 l r using fun j i => h ((P j).e i) (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, Fan.mem_set.mpr ((P j).mem i)⟩)
  let P' : J → Fan E := fun j => ⟨_, b j⟩
  refine ⟨P', t, hb, inj, ?_, ?_⟩
  · intro j
    obtain ⟨u, sum, hid, taps⟩ := paths j
    exact ⟨u, sum, hid, fun i => (taps i).mono (h1 j i) (r j i)⟩
  intro z
  obtain ⟨j, hj⟩ := best P z
  obtain ⟨i, hi⟩ := bottleneck (P' j) z
  refine le_trans ?_ (le_profile P' j z)
  change profile P z - ε ≤ low (P' j) z
  rw [hj, hi]
  refine (sub_le_sub (low_le (P j) i z) le_rfl).trans ?_
  change _ ≤ aff (b j i) z
  rw [aff, aff, h1]
  linarith [l j i]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

public theorem insert (hok : CutOK K q) (hd : σ.Euclidean)
    (paths : ∀ j, Path (P j) σ q s x y)
    {F : Fan E} (lt : q = 0 → F.prof 0 < profile P 0) :
    Pays σ.p s x (F.sheet σ.b y)
      (∫ z, delta F.prof (profile P) z ∂cutNu E σ.b q) := by
  have slack : ∀ᶠ ε in 𝓝[>] 0, q = 0 → F.prof 0 < profile P 0 - ε := by
    by_cases h : q = 0
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (lt h))] with _ k
      intro; linarith [k.2]
    · simp [h]
  apply Pays.delta_limit
  filter_upwards [self_mem_nhdsWithin, slack] with ε he ltε
  have i := integrable_delta σ.pos F.pl ((pl P).sub (.const ε)) ltε
  obtain ⟨P', t, pt, inj, paths', le⟩ := approx paths he
  have lt' h := (ltε h).trans_le (le _)
  exact ⟨i, (distinct pt inj hok hd paths' lt').mono
    (integral_mono (integrable_delta σ.pos F.pl (pl P') lt') i (delta_le le_rfl le))⟩

end OAI.NumberTheory.Langlands.Bose.Forest
