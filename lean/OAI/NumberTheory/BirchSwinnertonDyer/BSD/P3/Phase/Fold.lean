module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Unfold
public import Mathlib.Topology.UrysohnsLemma

/-!
# Folding continuous functions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BSD.P3
open P2 WeilGroup

variable {p : Nat.Primes}

namespace Phase

lemma compactDeck {S : Set (TimeAxis × TimeAxis)} {K : Set TimeAxis}
    (hs : IsCompact S) (hk : IsCompact K) :
    ∃ T : Set (WeilGroup p), IsCompact T ∧
      ∀ y x, (y,x) ∈ S → ∀ w, x * deck w / y ∈ K → w ∈ T := by
  let g (a : (TimeAxis × TimeAxis) × TimeAxis) := a.1.2⁻¹ * (a.2 * a.1.1)
  refine ⟨_, proper_deck.isCompact_preimage ((hs.prod hk).image (f := g) (by fun_prop)), ?_⟩
  exact fun y x h w hw => ⟨((y,x),_), ⟨h, hw⟩, by simp [g]⟩

variable {f g : TimeAxis → ℝ}

/-- Integrable on deck orbits. -/
def DeckInt (p : Nat.Primes) (f : TimeAxis → ℝ) : Prop :=
  ∀ x y : TimeAxis, Integrable (fun w : WeilGroup p => f (x * deck w / y))

lemma DeckInt.continuous (hf : Continuous f) (hc : HasCompactSupport f) :
    DeckInt p f := by
  intro x y
  obtain ⟨T,ht,h⟩ := compactDeck (p := p) (isCompact_singleton (x := (y,x))) hc
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact HasCompactSupport.of_support_subset_isCompact ht fun w hw =>
    h y x rfl w (subset_tsupport f hw)

lemma DeckInt.add (hf : DeckInt p f) (hg : DeckInt p g) :
    DeckInt p (fun x => f x + g x) := fun x y => (hf x y).add (hg x y)

lemma DeckInt.sub (hf : DeckInt p f) (hg : DeckInt p g) :
    DeckInt p (fun x => f x - g x) := fun x y => (hf x y).sub (hg x y)

lemma DeckInt.mul (hf : DeckInt p f) (c : ℝ) :
    DeckInt p (fun x => c * f x) := fun x y => (hf x y).const_mul _

lemma DeckInt.one (hf : DeckInt p f) (x : TimeAxis) :
    Integrable (fun w : WeilGroup p => f (x * deck w)) := by simpa using hf x 1

lemma DeckInt.mono (hg : DeckInt p g) (hf : Measurable f) (h : ∀ x, |f x| ≤ g x) :
    DeckInt p f := fun x y =>
  (hg x y).mono' ((hf.comp
    ((measurable_const.mul deck.continuous.measurable).div_const y)).aestronglyMeasurable) (Eventually.of_forall fun w => by simpa using h _)

lemma foldAt_add (hf : DeckInt p f) (hg : DeckInt p g) (r q : Phase p) :
    foldAt (fun x => f x + g x) r q = foldAt f r q + foldAt g r q := by
  rw [foldAt, integral_add (hf ..) (hg ..), mul_add]; rfl

lemma fold_add (hf : DeckInt p f) (hg : DeckInt p g) (q : Phase p) :
    fold (fun x => f x + g x) q = fold f q + fold g q := by
  simpa using foldAt_add hf hg (of p 1) q

lemma fold_sub (hf : DeckInt p f) (hg : DeckInt p g) (q : Phase p) :
    fold (fun x => f x - g x) q = fold f q - fold g q := by
  rw [fold, integral_sub (hf.one ..) (hg.one ..), mul_sub]; rfl

lemma fold_mono (hf : DeckInt p f) (hg : DeckInt p g) (h : ∀ x, f x ≤ g x) (q : Phase p) :
    fold f q ≤ fold g q :=
  mul_le_mul_of_nonneg_left (integral_mono (hf.one _) (hg.one _) fun _ => h _) (period_pos _).le

lemma fold_mul (f) (c : ℝ) (q : Phase p) :
    fold (fun x => c * f x) q = c * fold f q := by
  rw [fold, integral_const_mul, mul_left_comm, fold]

lemma abs_fold_le (hf : DeckInt p f) (hg : DeckInt p g) (h : ∀ x, |f x| ≤ g x) (q : Phase p) :
    |fold f q| ≤ fold g q := by
  rw [abs_le]
  have hn := fold_mono (hf.mul (-1)) hg (fun x => by
    simpa using (neg_le_abs (f x)).trans (h x)) q
  rw [fold_mul, neg_one_mul, neg_le] at hn
  exact ⟨hn, fold_mono hf hg (fun x => (le_abs_self _).trans (h x)) _⟩

lemma continuous_foldAt (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fun z : Phase p × Phase p => foldAt f z.1 z.2) := by
  have om := isOpenQuotientMap_of (p := p)
  rw [(om.prodMap om).isQuotientMap.continuous_iff]
  simp_rw [Function.comp_def, Prod.map_fst, Prod.map_snd, foldAt_of, fold_of]
  apply continuous_const.mul
  rw [continuous_iff_continuousAt]; intro z
  obtain ⟨S, hs, hsz⟩ := exists_compact_mem_nhds z
  obtain ⟨T, ht, ht'⟩ := compactDeck (p := p) hs hc
  let F (z : TimeAxis × TimeAxis) (w : WeilGroup p) := f (z.2 * deck w / z.1)
  have hF : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  apply (continuous_parametric_integral_of_continuous (μ := volume) hF ht).continuousAt.congr_of_eventuallyEq
  filter_upwards [hsz] with z hz
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw =>
    by_contra fun k => hw (ht' _ _ hz w (subset_tsupport f k))

lemma continuous_fold (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fold f : Phase p → ℝ) := by
  have : Continuous (fun q : Phase p => foldAt f (of p 1) q) :=
    (continuous_foldAt hf hc).comp (continuous_const.prodMk continuous_id)
  simpa using this

lemma fold_pos (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    {x} (h : 0 < f x) : 0 < fold f (of p x) := by
  rw [fold_of]
  refine mul_pos (period_pos p) (integral_pos_of_integrable_nonneg_nonzero (x := 1)
    (by fun_prop) ((DeckInt.continuous hf hc).one _) (fun _ => hn _) ?_)
  simpa using h.ne'

theorem exists_spike (p : Nat.Primes) :
    ∃ β : TimeAxis → ℝ, Continuous β ∧ HasCompactSupport β ∧
      (∀ x, 0 ≤ β x) ∧ ∀ q : Phase p, fold β q = 1 := by
  let K : Set TimeAxis := {x | x.t ∈ Icc 0 (0 + period p)}
  have hk : IsCompact K := by
    have : K = TimeType.homeo ⁻¹' (Icc 0 (0 + period p) ×ˢ univ) := by ext; simp [K]; rfl
    rw [this, TimeType.homeo.isCompact_preimage]
    exact isCompact_Icc.prod isCompact_univ
  obtain ⟨b, hb, -, hc, hn⟩ :=
    exists_continuous_one_zero_of_isCompact hk isClosed_empty (disjoint_empty _)
  have hp (q : Phase p) : 0 < fold b q := by
    obtain ⟨x,hx,rfl⟩ := exists_of_mem q 0
    apply fold_pos b.continuous hc (fun x => (hn x).1)
    rw [hb (show x ∈ K from Ico_subset_Icc_self hx)]; exact zero_lt_one
  let h := fun q : Phase p => (fold b q)⁻¹
  have hh : Continuous h := (continuous_fold b.continuous hc).inv₀ fun q => (hp q).ne'
  refine ⟨fun x => b x * h (of p x), b.continuous.mul (hh.comp continuous_of), ?_,
    fun x => mul_nonneg (hn x).1 (inv_nonneg.mpr (hp _).le), fun q => ?_⟩
  · exact hc.mul_right (f' := h ∘ of p)
  · rw [fold_mul_pull]; exact mul_inv_cancel₀ (hp q).ne'

lemma fold_L1 (hf : DeckInt p f) (hi : Integrable f) :
    ∫ q : Phase p, |fold f q| ≤ ∫ x, |f x| := by
  have hj : Integrable (fun x => |f x|) := hi.abs
  rw [← integral_fold p hj]
  exact integral_mono (integrable_fold _ hi).abs (integrable_fold _ hj)
    (abs_fold_le hf (fun x y => (hf x y).abs) (fun _ => le_rfl))

lemma fold_small {K : Set TimeAxis} (p : Nat.Primes) (hk : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : TimeAxis → ℝ, DeckInt p f → Function.support f ⊆ K →
      (∀ x, |f x| ≤ δ) → ∀ q : Phase p, |fold f q| ≤ ε := by
  obtain ⟨b, hb, -, hc, hn⟩ :=
    exists_continuous_one_zero_of_isCompact hk isClosed_empty (disjoint_empty _)
  obtain ⟨B,hB⟩ := (isCompact_range (continuous_fold (p := p) b.continuous hc)).bddAbove
  let δ := ε / max B 1
  have hpos : 0 < max B 1 := lt_max_of_lt_right zero_lt_one
  have hd := div_pos hε hpos
  refine ⟨δ, hd, fun f hf hs h q => ?_⟩
  refine (abs_fold_le hf ((DeckInt.continuous b.continuous hc).mul δ) ?_ q).trans ?_
  · intro x
    by_cases hx : f x = 0
    · rw [hx, abs_zero]; exact mul_nonneg hd.le (hn _).1
    · rw [hb (hs hx), Pi.one_apply, mul_one]; exact h x
  · rw [fold_mul]
    exact (mul_le_mul_of_nonneg_left ((hB ⟨_, rfl⟩).trans (le_max_left ..)) hd.le).trans
      (div_mul_cancel₀ _ hpos.ne').le

lemma fold_perturb (hf : Continuous f) (hc : HasCompactSupport f) (r : Phase p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r' in 𝓝 r, ∀ q, foldAt f r' q ≤ foldAt f r q + ε := by
  have h := continuous_foldAt (p := p) hf hc
  let n := {z : Phase p × Phase p | foldAt f z.1 z.2 < foldAt f r z.2 + ε}
  have hn : IsOpen n := isOpen_lt h ((h.comp (continuous_const.prodMk continuous_snd)).add continuous_const)
  obtain ⟨u,v,hu,-,hru,hv,k⟩ := generalized_tube_lemma (isCompact_singleton (x := r))
    isCompact_univ hn (by
      rintro ⟨x,y⟩ ⟨hx,-⟩; rcases mem_singleton_iff.mp hx with rfl
      exact lt_add_of_pos_right _ hε)
  filter_upwards [hu.mem_nhds (hru rfl)] with x hx
  intro q
  exact le_of_lt (k (a := (x,q)) ⟨hx, hv trivial⟩)

end Phase
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
