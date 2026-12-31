module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Spray

/-!
# Finite tiles

Tessellate a spray on the factorial scale into a fixed finite number
of tiles. Binning terms by their tags, lose arbitrarily little in
discount rates or hard-test weight.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type} [Fintype μ]

/-- Lower approximation; coordinates can be negative. -/
def Near (w : μ → ℝ) (ε : ℝ) (l k : μ → ℝ) :=
  l ≤ k ∧ dot w k ≤ dot w l + ε

lemma net (w d : μ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset (μ → ℝ), ∀ k ∈ Set.Icc 0 d, ∃ l ∈ t, Near w ε l k := by
  let U (l : μ → ℝ) := {k | (∀ i, l i < k i) ∧ dot w k < dot w l + ε}
  have hd : Continuous (dot w) := by unfold dot; fun_prop
  have op (l) : IsOpen (U l) := by
    apply IsOpen.inter _ (isOpen_lt hd continuous_const)
    change IsOpen {k : μ → ℝ | ∀ i, l i < k i}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have cov : Set.Icc 0 d ⊆ ⋃ l, U l := by
    intro k _
    let f (s : ℝ) (i : μ) := k i - s
    have hf : Continuous f := by unfold f; fun_prop
    have hk : dot w k - ε < dot w (f 0) := by
      rw [show f 0 = k from funext fun _ => sub_zero _]
      exact sub_lt_self _ hε
    have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), dot w k - ε < dot w (f s) :=
      ((hd.comp hf).continuousAt.eventually (lt_mem_nhds hk)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,hs,hpos⟩ := (h.and self_mem_nhdsWithin).exists
    exact Set.mem_iUnion.mpr ⟨f s,(fun _ => sub_lt_self _ hpos),sub_lt_iff_lt_add.mp hs⟩
  obtain ⟨t,ht⟩ := isCompact_Icc.elim_finite_subcover U op cov
  refine ⟨t,fun k hk => ?_⟩
  obtain ⟨l,hl,h,h'⟩ := Set.mem_iUnion₂.mp (ht hk)
  exact ⟨l,hl,(fun i => (h i).le),h'.le⟩

/-- Bounds on one tile, at n. -/
structure Tile (S : Spot μ) (n : ℕ) (F : GField) (d : μ → ℝ) (b c ε : ℝ)
    (l : μ → ℝ) (f : Poly μ) : Prop where
  over : overAt F f
  int : Integral f
  box (i : μ) : width f i ≤ n.factorial * d i
  mass (σ : Emb) : MPoly.mass f σ ≤ Real.exp (n.factorial * b)
  jet (i : μ) : jetAt n i (S.x i) (l i) f
  weight : f ≠ 0 → S.hard → -c ≤ dot S.w l + ε
  watch (σ : Emb) (hs : σ ∈ S.watch) :
    MPoly.mass f σ ≤ Real.exp (n.factorial * (c + (dot S.w l + ε)))

variable {S : Spot μ} {n : ℕ} {F : GField} {d : μ → ℝ} {b c ε : ℝ}

lemma tile_of {ι : Type} [Fintype ι] (hd : 0 ≤ d)
    (f : ι → Poly μ) (k : ι → μ → ℕ)
    (hf : ∀ j, Fleck S F ((n.factorial:ℝ) • d) (n.factorial * c) (k j) (f j))
    (hb : ∀ σ, ∑ j, mass (f j) σ ≤ Real.exp (n.factorial * b))
    (hc : ∀ σ ∈ S.watch, ∑ j, mass (f j) σ * discountTag S (k j) ≤ Real.exp (n.factorial * c))
    (l : μ → ℝ) (s : Finset ι)
    (hs : ∀ j ∈ s, f j ≠ 0 →
      Near S.w ε l ((n.factorial:ℝ)⁻¹ • fun i => (k j i : ℝ))) :
    Tile S n F d b c ε l (∑ j ∈ s, f j) := by
  have near (j) (hj : j ∈ s) (hne : f j ≠ 0) :
      dot S.w (fun i => k j i) ≤ n.factorial * (dot S.w l + ε) :=
    (inv_mul_le_iff₀ (fac_pos n)).mp (by rw [← dot_smul]; exact (hs j hj hne).2)
  constructor
  · exact over_sum _ _ (fun j _ => (hf j).over)
  · exact integral_sum _ _ (fun j _ => (hf j).int)
  · exact fun i => width_sum _ _ (mul_nonneg (fac_pos n).le (hd i))
      (fun j _ => (hf j).box i)
  · exact fun σ => (mass_sum_le ..).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => mass_nonneg ..)).trans (hb σ))
  · intro i
    refine Finset.dvd_sum fun j hj => ?_
    rcases eq_or_ne (f j) 0 with h|h
    · rw [h]; exact dvd_zero _
    refine dvd_trans (pow_dvd_pow _ ?_) ((hf j).tag i)
    have le : n.factorial * l i ≤ (k j i : ℝ) :=
      (le_inv_mul_iff₀ (fac_pos n)).mp ((hs j hj h).1 i)
    simpa using Nat.floor_mono le
  · intro h hh
    obtain ⟨j,hj,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have he := (hf j).high hne hh
    rw [← mul_neg] at he
    exact le_of_mul_le_mul_left (he.trans (near j hj hne)) (fac_pos n)
  · intro σ hw
    apply (mass_sum_le ..).trans
    rw [mul_add, Real.exp_add]
    have hs' : ∑ j ∈ s, mass (f j) σ * discountTag S (k j) ≤ Real.exp (n.factorial * c) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_nonneg (mass_nonneg ..) (Real.exp_pos _).le)).trans (hc σ hw)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs' (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rcases eq_or_ne (f j) 0 with h|h
    · simp [h,mass_zero]
    rw [mul_assoc,discountTag,← Real.exp_add]
    exact le_mul_of_one_le_right (mass_nonneg ..)
      (Real.one_le_exp (by linarith only [near j hj h]))

lemma Spray.tiled {t : Finset (μ → ℝ)}
    (hd : 0 ≤ d) (ht : ∀ k ∈ Set.Icc 0 d, ∃ l ∈ t, Near S.w ε l k)
    {f : Poly μ} (hf : Spray S F ((n.factorial:ℝ) • d)
      (n.factorial * b) (n.factorial * c) f) :
    ∃ g : t → Poly μ, (∑ l, g l) = f ∧ ∀ l, Tile S n F d b c ε l.val (g l) := by
  classical
  obtain ⟨ι,_,f,k,rfl,h,hb,hc⟩ := hf
  have pick (j : ι) : ∃ l : t, f j ≠ 0 →
      Near S.w ε l.val ((n.factorial:ℝ)⁻¹ • fun i => (k j i : ℝ)) := by
    rcases eq_or_ne (f j) 0 with e|hne
    · obtain ⟨l,hl,_⟩ := ht 0 ⟨le_rfl,hd⟩
      exact ⟨⟨l,hl⟩, fun h => (h e).elim⟩
    let v := (n.factorial:ℝ)⁻¹ • fun i => (k j i : ℝ)
    have vlo : 0 ≤ v := fun i =>
      mul_nonneg (inv_nonneg.mpr (fac_pos n).le) (Nat.cast_nonneg _)
    have vhi : v ≤ d := fun i =>
      (inv_mul_le_iff₀ (fac_pos n)).mpr ((h j).lim hne i)
    obtain ⟨l,hl,hn⟩ := ht v ⟨vlo,vhi⟩
    exact ⟨⟨l,hl⟩,fun _ => hn⟩
  choose sl hs using pick
  refine ⟨fun l => ∑ j ∈ Finset.univ.filter (sl · = l), f j,
    Finset.sum_fiberwise .., fun l => tile_of hd f k h hb hc _ _ ?_⟩
  intro j hj
  rw [← (Finset.mem_filter.mp hj).2]
  exact hs j

/-- A charge admits factorial spray tilings. -/
structure TileRun (S : Spot μ) (u : Ultrafilter ℕ) (F : GField) (t : Tw μ)
    (c ε : ℝ) (l : μ → ℝ) (g : ℕ → Poly μ) : Prop where
  eventuallyTile : ∀ᶠ n in u, Tile S n F (rise t) (bill premium t) c ε l (g n)

/-- Threshold independent of tesselation. -/
def Tiled (S : Spot μ) (u : Ultrafilter ℕ) (F : GField) (t : Tw μ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (s : Finset (μ → ℝ)) (g : s → ℕ → Poly μ),
    (∀ᶠ n in u, ∑ l, g l n = rope n t) ∧
      ∀ l, TileRun S u F t c ε l.val (g l)

lemma Pays.tiled {u : Ultrafilter ℕ} {v : Poly μ → ℝ} (h : Pays S v)
    (hu : (u : Filter ℕ) ≤ atTop) (t : Tw μ) :
    ∀ᶠ F in atTop, Tiled S u F t (bill v t) := by
  classical
  filter_upwards [h.rope_spray t] with F hF ε hε
  obtain ⟨s,hs⟩ := net S.w (rise t) hε
  have hd : 0 ≤ rise t := fun i => bill_nonneg (fun f => width_nonneg f i) t
  let ok (n : ℕ) (g : s → Poly μ) := (∑ l, g l) = rope n t ∧
    ∀ l, Tile S n F (rise t) (bill premium t) (bill v t) ε l.val (g l)
  have h : ∀ᶠ n in u, ∃ g, ok n g :=
    (hF.filter_mono hu).mono fun n hn => hn.tiled hd hs
  let g (n : ℕ) : s → Poly μ := if he : ∃ g, ok n g then he.choose else 0
  have ev : ∀ᶠ n in u, ok n (g n) := by
    filter_upwards [h] with n hn
    simpa only [g,dite_eq_left hn] using hn.choose_spec
  exact ⟨s,fun l n => g n l,ev.mono (fun _ h => h.1),fun l => ⟨ev.mono fun _ h => h.2 l⟩⟩

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
