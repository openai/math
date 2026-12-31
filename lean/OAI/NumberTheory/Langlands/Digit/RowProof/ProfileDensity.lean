module

public import OAI.NumberTheory.Langlands.Digit.RowAPI

/-!
# Density by profiled rows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.RowProof


set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology

variable {a b B : ℝ} {c : Set ℝ}

def tent (B : ℝ) (s : Set ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  min B (max 0 (n * Metric.infDist u sᶜ - 1))

variable {s : Set ℝ}

lemma plateau (hs : s ⊆ Ioo a b) (B : ℝ) {u : ℝ} (hu : s ∈ 𝓝 u) :
    ∀ᶠ n in atTop, tent B s n u = B := by
  have ne : (sᶜ).Nonempty := ⟨a, fun h => lt_irrefl _ (hs h).1⟩
  have hpos : 0 < Metric.infDist u sᶜ := by
    refine Metric.infDist_nonneg.lt_of_ne ?_
    rw [ne_comm, Ne, ← Metric.mem_closure_iff_infDist_zero ne, closure_compl]
    exact not_not_intro (mem_interior_iff_mem_nhds.mpr hu)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos
  filter_upwards [ht.eventually (eventually_ge_atTop (B+1))] with n hn
  exact min_eq_left ((le_sub_iff_add_le.mpr hn).trans (le_max_right ..))

lemma tent_off (hB : 0 ≤ B) (n : ℕ) {u} (hu : u ∉ s) : tent B s n u = 0 := by
  simp [tent, Metric.infDist_zero_of_mem (show u ∈ sᶜ from hu), hB]

lemma profile (hs : s ⊆ Ioo a b) (hB : 0 ≤ B)
    (hc : ∀ x ∈ s, ∀ y ∈ s, SameCell c x y) (n : ℕ) :
    Profile a b B c (tent B s n) := by
  have lc := (lipschitzWith_smul (n : ℝ)).comp (Metric.lipschitz_infDist_pt sᶜ)
  let t := {u | 1 ≤ (n:ℝ) * Metric.infDist u sᶜ}
  have closed : IsClosed t := isClosed_le continuous_const lc.continuous
  have sub : t ⊆ s := by
    intro u hu
    by_contra h
    norm_num [t, Metric.infDist_zero_of_mem (show u ∈ sᶜ from h)] at hu
  have supp : Function.support (tent B s n) ⊆ t := by
    intro u hu
    by_contra! h
    have hn : n * Metric.infDist u sᶜ < (1:ℝ) := lt_of_not_ge h
    exact hu (by rw [tent, max_eq_left (sub_nonpos.mpr hn.le), min_eq_right hB])
  have cp := isCompact_Icc.of_isClosed_subset closed
    (sub.trans (hs.trans Ioo_subset_Icc_self))
  exact ⟨⟨_, (LipschitzWith.const B).min ((LipschitzWith.const _).max
      (lc.sub (LipschitzWith.const _)))⟩,
    fun _ => le_min hB (le_max_left ..), fun _ => min_le_left ..,
    ⟨_,cp,sub.trans hs,supp⟩, fun _ hx _ hy => hc _ (sub (supp hx)) _ (sub (supp hy))⟩

def color (c : Set ℝ) (u : ℝ) : c → Prop := fun t => u ≤ t.val

lemma stable (hc : c.Finite) :
    ∀ᵐ u ∂volume.restrict (Ioc a b), u ∈ Ioo a b ∧
      {x | x ∈ Ioo a b ∧ color c x = color c u} ∈ 𝓝 u := by
  have : ∀ᵐ u : ℝ, u ∉ insert b c := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using (hc.insert b).measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [this] with u h hu
  have hu' : u ∈ Ioo a b := ⟨hu.1,hu.2.lt_of_ne (fun e => h (.inl e))⟩
  have hst : ∀ᶠ x in 𝓝 u, ∀ t ∈ c, x ≤ t ↔ u ≤ t := by
    rw [eventually_all_finite hc]
    intro t ht
    rcases lt_or_gt_of_ne (show u ≠ t from fun e => h (.inr (e.symm ▸ ht))) with hl|hg
    · exact (ge_mem_nhds hl).mono (fun _ hx => iff_of_true hx hl.le)
    · exact (lt_mem_nhds hg).mono (fun _ hx => iff_of_false (not_le_of_gt hx) (not_le_of_gt hg))
  exact ⟨hu', ((isOpen_Ioo.eventually_mem hu').and hst).mono
    (fun _ h => ⟨h.1, funext (fun t => propext (h.2 _ t.property))⟩)⟩

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]

def cover {ι : Type} [Fintype ι] (ls : ι → List (Row p D)) (f : ι → ℝ → ℝ) :
    List (Row p D) :=
  Finset.univ.toList.flatMap (fun i => (ls i).map (fun r => {r with depth := f i}))

lemma mem_cover {ι : Type} [Fintype ι] {ls : ι → List (Row p D)} {f : ι → ℝ → ℝ}
    {r : Row p D} :
    r ∈ cover ls f ↔ ∃ i, ∃ r' ∈ ls i, {r' with depth := f i} = r := by
  simp [cover]

lemma select {ι : Type} [Fintype ι] {ls : ι → List (Row p D)} {f : ι → ℝ → ℝ}
    {u : ℝ} (i : ι)
    (hi : ∀ r ∈ ls i, r.depth u = f i u)
    (hj : ∀ j ≠ i, f j u = 0) :
    rows (cover ls f) u = rows (ls i) u := by
  ext x
  rw [mem_rows_iff, mem_rows_iff]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx, fun r hr => ?_⟩
    rw [hi r hr]
    exact h _ (mem_cover.mpr ⟨i,r,hr,rfl⟩)
  · rintro ⟨hx,h⟩
    refine ⟨hx, fun r hr => ?_⟩
    obtain ⟨j,r',hr',rfl⟩ := mem_cover.mp hr
    dsimp only
    by_cases e : j = i
    · subst j
      rw [← hi r' hr']
      exact h r' hr'
    · rw [hj j e, shift_zero]
      exact map_std_le _ ⟨x,hx,rfl⟩

variable {k : ℕ} {U : DShell p D}

def ConstantRows (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D]
    (k : ℕ) (B : ℝ) : Prop :=
  ∀ X : DRaw p D, Between 0 B X → X.FG → ∃ rs : List (Row p D),
    (∀ r ∈ rs, r.k = k ∧ ∀ u, r.depth u = B) ∧ (∀ u, rows rs u = X)

def Good (k : ℕ) (a b B : ℝ) (c : Set ℝ) (rs : List (Row p D)) : Prop :=
  ∀ r ∈ rs, r.k = k ∧ Profile a b B c r.depth

lemma density_step (hB : 0 ≤ B) (hf : ConstantRows p D k B)
    (hu : FGOn U a b) (hb : BDepth 0 B U a b) (hc : c.Finite) :
    ∃ rs : ℕ → List (Row p D), (∀ n, Good k a b B c (rs n)) ∧
      ∀ᵐ u ∂volume.restrict (Ioc a b), ∀ᶠ n in atTop, rows (rs n) u = U u := by
  obtain ⟨d,hd,hs⟩ := hu.step
  let e := c ∪ d
  have he : e.Finite := hc.union hd
  let ι := ↥(color e '' Ioo a b)
  let : Finite e := he
  let : Fintype ι := Fintype.ofFinite _
  let cell (i : ι) := {x | x ∈ Ioo a b ∧ color e x = i.val}
  have sub (i : ι) : cell i ⊆ Ioo a b := fun _ h => h.1
  have same (i : ι) (x) (hx : x ∈ cell i) (y) (hy : y ∈ cell i) : SameCell e x y :=
    fun t ht => (congrFun (hx.2.trans hy.2.symm) ⟨t,ht⟩).to_iff
  choose x hx hx' using fun i : ι => i.property
  have xt (i : ι) : x i ∈ Ioc a b := Ioo_subset_Ioc_self (hx i)
  choose ls hl hl' using fun i => hf _ (hb (xt i)) (hu.fg (xt i))
  refine ⟨fun n => cover ls (fun i => tent B (cell i) n), ?_, ?_⟩
  · intro n r hr
    obtain ⟨i,r',hr',rfl⟩ := mem_cover.mp hr
    exact ⟨(hl i r' hr').1, profile (sub i) hB
      (fun x hx y hy => (same i x hx y hy).mono subset_union_left) n⟩
  · filter_upwards [stable he] with u h
    let i : ι := ⟨_,u,h.1,rfl⟩
    filter_upwards [plateau (sub i) B h.2] with n hn
    have sel (r) (hr : r ∈ ls i) : r.depth u = tent B (cell i) n u :=
      ((hl i r hr).2 _).trans hn.symm
    have off j (hj : j ≠ i) : tent B (cell j) n u = 0 :=
      tent_off hB n (fun h => hj (Subtype.ext h.2.symm))
    rw [select i sel off, hl']
    exact hs (xt i) (Ioo_subset_Ioc_self h.1)
      ((same i _ ⟨hx i, hx' i⟩ _ ⟨h.1, rfl⟩).mono subset_union_right)

variable [API] [Finite D] [PPower p D]

lemma facts (hf : ∀ k : ℕ, (∀ x : D, p^k • x = 0) → ∀ q : ℚ, 0 ≤ q →
    ConstantRows p D k (q * logP p)) : RowFacts p D where
  fiber hk _ hq _ := hf _ hk _ hq _
  dense := by
    intro k hk q hq U a b hu hb c hc ε he
    obtain ⟨V,hv,hb',h⟩ := ShellFacts.approx_fg hu hq (by simpa using hb) _ (half_pos he)
    rw [Rat.cast_zero, zero_mul] at hb'
    have hB := mul_nonneg (Rat.cast_nonneg (K := ℝ) |>.mpr hq) (logP_pos p).le
    obtain ⟨rs,g,t⟩ := density_step hB (hf k hk q hq) hv hb' hc
    have s (n) : IsShellOn (rows (rs n)) a b := rows_shell fun r hr => (g n r hr).2.row_shell
    have bd n : BDepth 0 _ (rows (rs n)) a b :=
      fun _ _ => rows_between hB fun r hr => (g n r hr).2.bound _
    have lim := ShellFacts.tendsto_rank hv.isShellOn s
      (fun n => (bd n).betweenOn le_rfl hB) (by
        filter_upwards [t, ae_restrict_mem measurableSet_Ioc] with u ht hu'
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ht] with n hn
        rw [hn, Geometry.rank_self _ (hv.isLat hu')])
    obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds (half_pos he))).exists

    exact ⟨_, g n, ((shellOn p _ a b).rank_triangle (s n) hv.isShellOn hu).trans_lt
      ((add_lt_add hn h).trans_eq (add_halves _))⟩

end OAI.NumberTheory.Langlands.Digit.RowProof
