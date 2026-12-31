module

public import OAI.NumberTheory.Langlands.BlochKato.Assay
import OAI.NumberTheory.Langlands.Surplus

/-!
# Aggregate revenue variant of the flat assay

Often one knows lower bounds only for the whole stage revenue (net
plus rewards minus charges). This suffices for a budget conclusion,
without any extra cost convergence or bounded-charge assumptions.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open Filter EN Lab
open scoped Topology RealInnerProductSpace


private lemma lim {I : Type} {U : UFrame I} {f : I → ℝ} {a b : ℝ}
    (ha : ∀ᶠ i in U.f, a ≤ f i) (hb : ∀ᶠ i in U.f, f i ≤ b) :
    ∃ x, Tendsto f U.f (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
    (U.ultra.map f) (le_principal_iff.mpr (ha.and hb))
  exact ⟨x,hx⟩

private lemma limNet {I : Type} {U : UFrame I} {ι : Type} [Fintype ι]
    {f q : ι → I → ℝ} {r : ι → ℝ} {m : I → ℝ} {v M : ℝ}
    (hf : ∀ j, Tendsto (f j) U.f (𝓝 (r j)))
    (hq : ∀ᶠ i in U.f, ∀ j, 0 ≤ q j i)
    (hm : ∀ᶠ i in U.f, m i ≤ M)
    (hv : ∀ a < v, ∀ᶠ i in U.f, a ≤ m i + ∑ j, (f j i - q j i / 2)) :
    ∃ x, ∃ y : ι → ℝ, Tendsto m U.f (𝓝 x) ∧ (∀ j, Tendsto (q j) U.f (𝓝 (y j))) ∧
      v ≤ x + ∑ j, (r j - y j / 2) := by
  set L := (∑ j, r j) + 1
  have hf' : ∀ᶠ i in U.f, ∑ j, f j i ≤ L :=
    (tendsto_finsetSum _ (fun j _ => hf j)).eventually (ge_mem_nhds (lt_add_one _))

  have key : ∀ᶠ i in U.f, v-1-L ≤ m i ∧ ∀ j, q j i ≤ 2*(M+L-(v-1)) := by
    filter_upwards [hv _ (sub_one_lt _), hq, hm, hf'] with i hi hq' hM hL
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hi
    constructor
    · have : 0 ≤ ∑ j, q j i := Finset.sum_nonneg fun j _ => hq' j
      linarith
    · intro j
      have : q j i ≤ ∑ j, q j i := Finset.single_le_sum (fun j _ => hq' j) (Finset.mem_univ _)
      linarith
  obtain ⟨x,hx⟩ := lim (key.mono fun _ h => h.1) hm
  choose y hy using fun j => lim (hq.mono fun _ h => h j) (key.mono fun _ h => h.2 j)
  refine ⟨x, y, hx, hy, le_of_forall_lt_imp_le_of_dense fun a ha => ?_⟩
  exact ge_of_tendsto
    (hx.add (tendsto_finsetSum _ fun j _ => (hf j).sub ((hy j).div_const _)))
    (hv a ha)

variable {I V : Type} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (U : UFrame I) (E : ∀ i, Engine (B i))
  (P : ∀ i, Plan (E i).remote (A i)) (c : ∀ i, Chart (E i).X (A i) V)
  {F : Fan} (T : ∀ i, Tilts (G i) F (P i).both (A i))

/-- The tilt-independent part of Aim. -/
structure Path (g : Bool → V) : Prop where
  lip : ∃ C, ∀ᶠ i in U.f, ∀ j x y,
    |(E i).ordinary (P i) j x - (E i).ordinary (P i) j y| ≤ C * dist x y
  grad (j) : Deriv U (fun i v => (E i).ordinary (P i) j ((c i).pt v)) (g j)

/-- A column at a direction x with stage rewards f. -/
structure Earns (s : ∀ i, Pickup (G i) F (P i).both) (x : V) (f : I → ℝ) : Prop where
  valid : ∀ᶠ i in U.f, (s i).Valid (B i) (T i)
  bounded : ∃ C, ∀ᶠ i in U.f, ∀ k p z j, |((s i).curve k p z).curv j| ≤ C
  reward : ∃ w, Deriv U (fun i v => (E i).signal (P i) (T i) (s i) ((c i).pt v)) w ∧
    Tendsto f U.f (𝓝 ⟪w, x⟫)

variable {U E P c T} {lam rate : ℝ} {g : Bool → V}

/-- Revenue cannot exceed the assay budget (one-sided limits suffice). -/
theorem Loaded.revenue [Law]
    (h : Loaded U E P c lam rate)
    (hp : Path U E P c g)
    (ht : ∀ᶠ i in U.f, (E i).Allows (P i) (T i))
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {s : ι → ∀ i, Pickup (G i) F (P i).both} {f : ι → I → ℝ}
    (he : ∀ j : ι, Earns U E P c T (s j) (b j) (f j))
    {v : ℝ}
    (hv : ∀ a < v, ∀ᶠ i in U.f,
      a ≤ (E i).net (P i) (T i) + ∑ j, (f j i - (s j i).charge (B i) / 2)) :
    ∃ r h, Tube U E P c lam g r h ∧ v ≤ budget lam rate g h := by
  choose w hw hw' using fun j => (he j).reward
  obtain ⟨b', hrate, hb⟩ := h.slope
  have hq : ∀ᶠ i in U.f, ∀ j, 0 ≤ (s j i).charge (B i) := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [h.sound, h.valid, ht, (he j).valid] with i hs hv' ht' he'
    obtain ⟨_,_,_,_,-,hr⟩ := hs.energy.field _ hv' _ ht'
    obtain ⟨_,hn,-⟩ := hr _ he'
    exact (sq_nonneg _).trans hn
  have hm : ∀ᶠ i in U.f, (E i).net (P i) (T i) ≤ (rate^2 + 1)/(2*lam) := by
    filter_upwards [h.sound, h.valid, ht, hb,
      (hrate.pow 2).eventually (ge_mem_nhds (lt_add_one _))] with i hs hv' ht' hslope hb'
    obtain ⟨_,_,_,_,tr,-⟩ := hs.energy.field _ hv' _ ht'
    have hsep := DegreePair.ascSlope_sq h.pos zero_lt_one
      (tr.reserve.ray h.pos zero_lt_one) hslope
    refine (le_div_iff₀' (mul_pos (by norm_num) h.pos)).mpr ?_
    have hn : (0:ℝ) ≤ _ := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans hsep
    linear_combination hn + hb'

  obtain ⟨x,y,hx,hy,hv'⟩ := limNet hw' hq hm hv
  obtain ⟨r,z,hz,hb'⟩ := Law.assay h (g := g) (net := x) (T := T)
    ⟨hp.lip, hp.grad, ht, fun _ h => hx.eventually (le_mem_nhds h)⟩
  refine ⟨r,z,hz,hv'.trans (hb' b (s := s) fun j => ?_)⟩
  exact ⟨(he j).valid, hw j, (he j).bounded, fun _ h => (hy j).eventually (ge_mem_nhds h)⟩

end OAI.NumberTheory.Langlands.BlochKato.Assay
