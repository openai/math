module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.PF
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.Motion

/-!
# Buckets assembly

Product formula and arch motion for scored tensors.
-/

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits Config Filter

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Deck E} {K : Type} [Field K] [NumberField K]
  {B : Board D K} {u : Ultrafilter ℕ+}

lemma width_bound {v : Flavor K} (s : Sample B u v) (A : Finset D.S.Site) :
    ∃ C : ℝ, ∀ᶠ i in s.f.toFilter, i.2.price.width A ≤ C := by
  have h (x : D.S.Site) : ∃ C : ℝ, ∀ᶠ i in s.f.toFilter, i.2.price.dist 0 x ≤ C := by
    obtain ⟨a, p, rfl⟩ := Scene.exists_site x
    have h : Scene.Step 0 (a.site p) (dist 0 p) := by simpa using Scene.Step.apt a 0 p
    exact ⟨_, (s.good.step h).eventually (ge_mem_nhds (lt_add_one _))⟩
  choose c hc using h
  refine ⟨c 0 + ∑ x ∈ A, c x, ?_⟩
  filter_upwards [hc 0, (eventually_all_finset A).mpr (fun x _ => hc x)] with i hi hi'
  exact (i.2.price.width_le_star 0 A).trans (add_le_add hi (Finset.sum_le_sum hi'))

/-- Amortize toll of any one fixed partition size. -/
lemma toll {v : Flavor K} (s : Sample B u v) (A : Finset D.S.Site)
    (f : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in s.f.toFilter, i.2.price.width A * f ≤ n * δ := by
  obtain ⟨C,hC⟩ := width_bound s A
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C * |f| / δ))
  obtain ⟨hn,h⟩ := max_lt_iff.mp hn
  exact ⟨n, by exact_mod_cast hn, hC.mono fun i hi =>
    (mul_le_mul_of_nonneg_left (le_abs_self f) (i.2.price.width_nonneg A)).trans
      ((mul_le_mul_of_nonneg_right hi (abs_nonneg f)).trans ((div_lt_iff₀ hδ).mp h).le)⟩

public theorem serviceBuckets [ArchMotion] : Buckets := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ pc _ _ _ _ _ l _ _ hw hT ht
    exact netPF l pc hT hw ht
  intro E _ _ _ D K _ _ B u hu σ s J _ τ hτ l r m hm C ε hC hε
  classical
  let A := insert 0 (Finset.univ.image m)
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨I, _, hI⟩ := uniform J C hδ
  obtain ⟨n, hn, htoll⟩ := toll s A (Real.log (Nat.card (I × I))) hδ
  filter_upwards [htoll, ArchMotion.convex hu s hτ hm
    (show 0 ≤ n*C by positivity) (show 0 < n*(ε/3) by positivity)] with i hi motion
  intro X _ N mob w z hw hz hb hb' T
  have hA : (N.map m).supp ⊆ A := by
    rw [Layout.supp_map]
    rintro _ ⟨j, -, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact convex_panel i.2 hε hI n hn hτ (Finset.insert_nonempty ..) hA hi
    motion mob hw hz hb hb' T

end OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing
