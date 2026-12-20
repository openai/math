module

public import OAI.NumberTheory.BSD.C04.RLim.Basic
public import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Rank lattice limit into a possibly larger rank lattice

See `RLim`; here we do not need surjectivity (but ask for endpoint
preservation). For rank lattice inputs we recover an `RLim` into the image.
This lets us apply `RLim` API, especially limit theory for flags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD
open HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*}

@[ext] structure RMap (U : Ultrafilter ι) (k : ι → ℝ)
    (L : ι → Type*) (K : Type*) [∀ i, RankLat (L i)] [RankLat K] where
  lim : (∀ i, L i) → K
  lim_bot : lim (fun _ => ⊥) = ⊥
  lim_top : lim (fun _ => ⊤) = ⊤
  lim_inf (x y) : lim (fun i => x i ⊓ y i) = lim x ⊓ lim y
  lim_sup (x y) : lim (fun i => x i ⊔ y i) = lim x ⊔ lim y
  tendsto_len (x) : Tendsto (fun i => k i * len (x i)) U (𝓝 (len (lim x)))
  nonneg : ∀ᶠ i in (U : Filter ι), 0 ≤ k i

variable {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]

/-- Forget surjectivity. -/
def RLim.toRMap (r : RLim U k L K) : RMap U k L K where
  lim := r.lim
  lim_bot := r.lim_bot
  lim_top := r.lim_top
  lim_inf := r.lim_inf
  lim_sup := r.lim_sup
  tendsto_len := r.tendsto_len
  nonneg := r.nonneg

namespace RMap
variable (r : RMap U k L K) {x y : ∀ i, L i}

/-! Basic estimates, adapting `RLim`. -/

lemma tendsto_gap (x y) : Tendsto (fun i => k i * gap (x i) (y i)) U
    (𝓝 (gap (r.lim x) (r.lim y))) := by
  simp only [gap_eq, ← r.lim_inf, mul_sub]
  exact (r.tendsto_len x).sub (r.tendsto_len _)

lemma tendsto_d1 (x y) : Tendsto (fun i => k i * d1 (x i) (y i)) U
    (𝓝 (d1 (r.lim x) (r.lim y))) := by
  simp only [d1_eq, mul_add]
  exact (r.tendsto_gap x y).add (r.tendsto_gap _ _)

lemma lim_le_iff : r.lim x ≤ r.lim y ↔ Tendsto (fun i => k i * gap (x i) (y i)) U (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun h => h ▸ r.tendsto_gap .., tendsto_nhds_unique (r.tendsto_gap ..)⟩

lemma lim_eq_iff : r.lim x = r.lim y ↔ Tendsto (fun i => k i * d1 (x i) (y i)) U (𝓝 0) := by
  rw [← d1_eq_zero]
  exact ⟨fun h => h ▸ r.tendsto_d1 .., tendsto_nhds_unique (r.tendsto_d1 ..)⟩

lemma lim_mono (h : ∀ᶠ i in (U : Filter ι), x i ≤ y i) : r.lim x ≤ r.lim y := by
  apply r.lim_le_iff.mpr
  refine tendsto_const_nhds.congr' (h.mono fun i hi => ?_)
  change 0 = _ * _
  rw [gap_of_le hi, mul_zero]

lemma monotone : Monotone r.lim := fun _ _ h => r.lim_mono (.of_forall h)

lemma lim_congr (h : ∀ᶠ i in (U : Filter ι), x i = y i) : r.lim x = r.lim y :=
  le_antisymm (r.lim_mono (h.mono fun _ => le_of_eq)) (r.lim_mono (h.mono fun _ => ge_of_eq))

lemma tendsto_dist (x y) : Tendsto (fun i => k i * dist (x i) (y i)) U
    (𝓝 (dist (r.lim x) (r.lim y))) := by
  simp_rw [dist_eq_d1]
  exact r.tendsto_d1 x y

lemma isClosed_range : IsClosed (Set.range r.lim) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨e, es, ep, et⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ex (n) : ∃ x, dist z (r.lim x) < e n / 2 := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hz _ (half_pos (ep n))
    exact ⟨x, hx⟩
  choose x hx using ex
  -- Record the initial segments that are good at position i.
  let good (i : ι) : Set ℕ :=
    {a | ∀ m ∈ Set.Iic a, ∀ n ∈ Set.Iic m, k i * dist (x m i) (x n i) ≤ e n}
  have ev (a) : ∀ᶠ i in (U : Filter ι), a ∈ good i := by
    refine (eventually_all_finite (Set.finite_Iic a)).mpr fun m _ =>
      (eventually_all_finite (Set.finite_Iic m)).mpr fun n hn =>
        (r.tendsto_dist ..).eventually (ge_mem_nhds ?_)
    refine lt_of_le_of_lt (dist_triangle _ z _) ?_
    rw [dist_comm (r.lim (x m)) z]
    have eh : e m / 2 ≤ e n / 2 :=
      div_le_div_of_nonneg_right (es.antitone hn) (by norm_num)
    exact lt_of_lt_of_eq
      (add_lt_add ((hx m).trans_le eh) (hx n)) (add_halves _)
  -- Find one approximant at all good lengths, using completeness if unbounded.
  have pick (i) : ∃ y, ∀ a ∈ good i, k i * dist y (x a i) ≤ e a := by
    rcases le_or_gt (k i) 0 with h | h
    · exact ⟨⊥, fun n _ => (mul_nonpos_of_nonpos_of_nonneg h dist_nonneg).trans (ep n).le⟩
    by_cases hb : BddAbove (good i)
    · exact ⟨x (sSup (good i)) i, fun n hn =>
        (Nat.sSup_mem ⟨n, hn⟩ hb) _ Set.self_mem_Iic n (le_csSup hb hn)⟩
    have step {m n} (h : n ≤ m) : k i * dist (x m i) (x n i) ≤ e n := by
      obtain ⟨a, ha, hma⟩ := not_bddAbove_iff.mp hb m
      exact ha m hma.le n h
    have c : CauchySeq (fun n => x n i) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨n, hn⟩ := (et.eventually (gt_mem_nhds (mul_pos h hε))).exists
      exact ⟨n, fun _ hm => (mul_lt_mul_iff_right₀ h).mp ((step hm).trans_lt hn)⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete c
    exact ⟨y, fun n _ =>
      le_of_tendsto (tendsto_const_nhds.mul (hy.dist tendsto_const_nhds))
        ((eventually_ge_atTop n).mono fun _ => step)⟩
  choose y hy using pick
  refine ⟨y, tendsto_nhds_unique (f := fun n => r.lim (x n)) (l := atTop) ?_ ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm ..).le.trans
        (le_of_tendsto (r.tendsto_dist ..) ((ev n).mono fun i => hy i n))) et
  · exact tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm ..).le.trans ((hx n).le.trans (half_le_self (ep n).le))) et

/-- The image is a complete sublattice. -/
def image : CompleteSublattice K :=
  CompleteSublattice.ofClosed (Set.range r.lim) ⟨_, r.lim_bot⟩ ⟨_, r.lim_top⟩
    (by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, r.lim_sup x y⟩)
    (by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, r.lim_inf x y⟩)
    r.isClosed_range

/-- Corestrict to the image. -/
def core : RLim U k L r.image where
  lim x := ⟨r.lim x, x, rfl⟩
  lim_inf x y := Subtype.ext (r.lim_inf x y)
  lim_sup x y := Subtype.ext (r.lim_sup x y)
  surj := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  tendsto_len := r.tendsto_len
  nonneg := r.nonneg

lemma coe_core_lim (x) : (r.core.lim x : K) = r.lim x := rfl

end RMap
end OAI.NumberTheory.BSD
