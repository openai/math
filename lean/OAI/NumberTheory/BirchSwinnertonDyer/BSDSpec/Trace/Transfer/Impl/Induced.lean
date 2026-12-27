module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Higher

/-!
# First transfer via induction

For quality inputs (semisimple), induction to ℚ preserves
quality. Comparing the primes to number-field sums: difference
supported at a thin set (growth at all aggregations, Small on
difference). Shared by both paths of the induction argument: the
quantitative transfer and the simpler mild path for abelian
varieties.

For the unweighted application of this induction step, see
`OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl.Unit`.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl

open Sums Filter BSD NumberField
open scoped Abelian

variable {K : Type} [Field K] [NumberField K] [Places K]
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    {E : IntermediateField ℚ ℂ} {α : ℝ}

/-- The aggregates (after choosing the output embedding). -/
@[expose] public def seq (σ : ℂ →+* ℂ) (V : Rho (GalAbs K)) :=
  aggregate FPlace.q (fun v => σ (V.char v.arithFrob))

variable (σ : ℂ →+* ℂ)

public lemma seq_growth (g : GoodQ (FPlace.q : FPlace K → ℕ)) {V : Rho (GalAbs K)}
    (h : Quality (standard K) ℓ E α V) : Growth (seq σ V) α := by
  obtain ⟨_, _, hc⟩ := h.small
  exact g.growth (hc.mono fun _ hv => hv.2.2 σ)

public lemma aggregate_rat (c : FPlace ℚ → ℂ) (n : ℕ) :
    aggregate FPlace.q c n = if h : n.Prime then c (⟨n, h⟩ : Nat.Primes) else 0 := by
  split
  · rename_i h
    have : {v : FPlace ℚ | v.q = n} = {(show FPlace ℚ from (⟨n, h⟩ : Nat.Primes))} := by
      ext v
      rw [Set.mem_singleton_iff]
      exact ⟨fun hv => Subtype.ext hv, fun e => by rw [e]; rfl⟩
    rw [aggregate, this, finsum_mem_singleton]
  · rename_i h
    have : {v : FPlace ℚ | v.q = n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun v hv => h ((show v.q = n from hv) ▸ v.2)
    rw [aggregate, this, finsum_mem_empty]

variable {V : Rho (GalAbs K)}
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)

private lemma induced_note (h : Quality (standard K) ℓ E α V) :
    ∀ᶠ v : FPlace ℚ in cofinite,
      v.inertia ≤ (V.induced i).ρ.ker ∧
      (V.induced i).char v.arithFrob =
        aggregate FPlace.q (V.char ∘ FPlace.arithFrob) v.q := by
  have he : ∀ᶠ v : Nat.Primes in cofinite,
      ∀ w : FPlace K, w.p = v → w.inertia ≤ V.ρ.ker := by
    exact eventually_cofinite.mpr
      (((eventually_cofinite.mp h.unram).image FPlace.p).subset fun v hv => by
        obtain ⟨w, hw⟩ := not_forall.mp hv
        obtain ⟨hw, hw'⟩ := Classical.not_imp.mp hw
        exact ⟨w, hw', hw⟩)
  filter_upwards [eventually_induced K, he] with v hv hv'
  exact hv V i hv'

variable (g : GoodQ (FPlace.q : FPlace K → ℕ))

include g in
private lemma induced_formula (h : Quality (standard K) ℓ E α V) :
    ∀ᶠ v : FPlace ℚ in cofinite,
      σ ((V.induced i).char v.arithFrob) = seq σ V v.q := by
  filter_upwards [induced_note i h] with v hv
  rw [hv.2, g.aggregate_sum, seq, g.aggregate_sum, map_sum]
  rfl

include g

private lemma quality_induced (h : Quality (standard K) ℓ E α V)
    (hs : V.Semisimple) :
    Quality (standard ℚ) ℓ E α (V.induced i) := by
  have hj := induced_note i h
  refine ⟨h.finite, h.nonneg, ((hs.soft h.weak).induced i).char, hj.mono (fun _ hv => hv.1), ?_⟩
  obtain ⟨C, hC, hc⟩ := h.small
  obtain ⟨N, hn⟩ := g.bound
  refine ⟨((N:ℝ)+1)*C, by positivity, ?_⟩
  have ht : Tendsto (FPlace.q : FPlace ℚ → ℕ) cofinite cofinite :=
    Subtype.val_injective.tendsto_cofinite
  filter_upwards [hj, ht.eventually (eventually_fiber (q := FPlace.q) hc)] with v hv he
  rw [Function.comp_apply, hv.2, g.aggregate_sum]
  refine ⟨sum_mem (fun w hw => (he w ((g.finite _).mem_toFinset.mp hw)).1),
    IsIntegral.sum _ (fun w hw => (he w ((g.finite _).mem_toFinset.mp hw)).2.1), fun τ => ?_⟩
  rw [map_sum, ← g.aggregate_sum]
  rw [mul_assoc]
  refine (g.norm_aggregate _ _ (C := C * (v.q : ℝ) ^ α) ?_).trans ?_
  · intro w hw
    rw [← hw]
    exact (he w hw).2.2 τ
  · exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (hn _)).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

omit g in
private lemma prime_power {n : ℕ} (hn : seq σ V n ≠ 0) : IsPrimePow n := by
  obtain ⟨v, rfl⟩ : ∃ v : FPlace K, v.q = n := by
    by_contra! h
    have he : {v : FPlace K | v.q = n} = ∅ := Set.eq_empty_of_forall_notMem h
    exact hn (by rw [seq, aggregate, he, finsum_mem_empty])
  rw [v.q_eq_p_pow]
  exact ⟨_, _, Nat.prime_iff.mp v.p.2, v.inertiaDeg_pos ℚ, rfl⟩

public lemma induced_compare (g' : GoodQ (FPlace.q : FPlace ℚ → ℕ))
    (h : Quality (standard K) ℓ E α V)
    (hs : V.Semisimple) :
    ∃ i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K,
      Quality (standard ℚ) ℓ E α (V.induced i) ∧
        Growth (fun n => seq σ V n - seq σ (V.induced i) n) α ∧
        Small (fun n => seq σ V n - seq σ (V.induced i) n) α := by
  let ext (F L : Type) [Field F] [Field L] [IsAlgClosed L] [Algebra F L] :
      AlgebraicClosure F →+* L :=
    (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] L).toRingHom
  let i := (ext ℚ (AlgebraicClosure K)).toRatAlgHom
  have h' := quality_induced i g h hs
  have hg : Growth (fun n => seq σ V n - seq σ (V.induced i) n) α := by
    simpa [sub_eq_add_neg] using (seq_growth σ g h).add ((seq_growth σ g' h').smul (-1))
  refine ⟨i, h', hg, hg.small_higher ?_⟩
  filter_upwards [eventually_fiber (q := FPlace.q) (induced_formula σ i g h)] with n hn hd
  have hne := sub_ne_zero.mp hd
  unfold seq at hne
  rw [aggregate_rat] at hne
  split at hne
  · rename_i hp
    exact (hne (hn ⟨n, hp⟩ rfl).symm).elim
  · exact ⟨prime_power σ hne, ‹_›⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl
