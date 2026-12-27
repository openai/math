module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.PatternGoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Freeze
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Reduce
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Small
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Uniform twist estimate

Reduce to rational primes by induction. Fit the induced traces to
finitely many templates. The varying-run theorem now gives uniformity
for bounded-order twists and omissions of small cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Abelian Filter Sums NumberField
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K] [Places K]
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {E : IntermediateField ℚ ℂ} {α : ℝ} {V : Rho (Galois K)}
  {c : FPlace K → ℂ} {m : ℕ}

private def Small (E : IntermediateField ℚ ℂ) (r : ℝ) (z : ℂ) : Prop :=
  z ∈ E ∧ IsIntegral ℤ z ∧ ∀ σ : ℂ →+* ℂ, ‖σ z‖ ≤ r

private lemma norm_root {z : ℂ} (hm : 0 < m) (hz : z^m = 1) : ‖z‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne', ← norm_pow, hz, norm_one, one_pow]

private lemma Small.mul {z w : ℂ} {r : ℝ} (h : Small E r z)
    (hm : 0 < m) (hw : w^m = 1) (he : w ∈ E) :
    Small E r (w*z) := by
  refine ⟨E.mul_mem he h.1, (IsIntegral.of_pow hm ?_).mul h.2.1, fun σ => ?_⟩
  · rw [hw]; exact isIntegral_one
  · rw [map_mul, norm_mul, norm_root hm (show (σ w)^m = 1 by rw [← map_pow, hw, map_one]),
      one_mul]
    exact h.2.2 σ

private lemma field (hq : Transfer.Quality (standard K) ℓ E α V) (hm : 0 < m) :
    ∃ E' : IntermediateField ℚ ℂ,
      Transfer.Quality (standard K) ℓ E' α V ∧ (∀ z : ℂ, z^m = 1 → z ∈ E') := by
  let S := Polynomial.nthRootsFinset m (1:ℂ)
  let D := IntermediateField.adjoin ℚ (S : Set ℂ)
  have := hq.finite
  have : FiniteDimensional ℚ D := by
    refine IntermediateField.finiteDimensional_adjoin fun z hz => IsIntegral.of_pow hm ?_
    rw [(Polynomial.mem_nthRootsFinset hm _).mp hz]
    exact isIntegral_one
  refine ⟨E ⊔ D, hq.enlarge le_sup_left inferInstance, fun z hz => ?_⟩
  exact (le_sup_right (a := E) (b := D)) <| IntermediateField.subset_adjoin _ _
    ((Polynomial.mem_nthRootsFinset hm _).mpr hz)

private def scale (α : ℝ) (n : ℕ) := ((n : ℝ)^α : ℝ)

/-- The basic pointwise arithmetic check passed to induction. -/
private def FitsPrime (E : IntermediateField ℚ ℂ) (α C : ℝ) (V : Rho (Galois K))
    (c : FPlace K → ℂ) (v : FPlace K) : Prop :=
  v.inertia ≤ V.ρ.ker ∧
  Small E (C * scale α v.q) (V.char v.arithFrob) ∧
  V.char v.arithFrob = (scale α v.q : ℂ) * c v

variable {C : ℝ}

private lemma ready (hq : Transfer.Quality (standard K) ℓ E α V)
    (hc : ∀ᶠ v in cofinite, V.char v.arithFrob = (scale α v.q : ℂ) * c v) :
    ∃ C > (0:ℝ), (∀ᶠ v in cofinite, FitsPrime E α C V c v) ∧
      ∃ C', 0 ≤ C' ∧ ∀ v, ‖c v‖ ≤ C' := by
  obtain ⟨C, hp, hC⟩ := hq.small
  have he : ∀ᶠ v in cofinite, FitsPrime E α C V c v := by
    filter_upwards [hc, hC, hq.unram] with v hv hs hu
    exact ⟨hu, hs, hv⟩
  refine ⟨C, hp, he, ?_⟩
  obtain ⟨D, hd⟩ := ((eventually_cofinite.mp he).image (fun v => ‖c v‖)).bddAbove
  refine ⟨max C D, hp.le.trans (le_max_left ..), fun v => ?_⟩
  by_cases h : FitsPrime E α C V c v
  · have hi : 0 < scale α v.q := Real.rpow_pos_of_pos (by exact_mod_cast
      (Nat.zero_lt_one.trans v.one_lt_q)) _
    have hs := h.2.1.2.2 (RingHom.id ℂ)
    rw [RingHom.id_apply, h.2.2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hi.le,
      mul_comm C, mul_le_mul_iff_right₀ hi] at hs
    exact hs.trans (le_max_left ..)
  · exact (hd ⟨v, h, rfl⟩).trans (le_max_right ..)

private lemma FitsPrime.twist {v} (h : FitsPrime E α C V c v)
    (hm : 0 < m) (he : ∀ z : ℂ, z^m = 1 → z ∈ E)
    {θ : Galois K →* ℂ} (hp : ∀ g, θ g ^ m = 1)
    (hu : v.inertia ≤ θ.ker) {R} (hr : v.p ∉ R) :
    FitsPrime E α C (V.twist θ) (twistMask (standard K) R θ c) v := by
  refine ⟨fun g hg => MonoidHom.mem_ker.mpr ?_, ?_, ?_⟩
  · change θ g • V.ρ g = 1
    rw [MonoidHom.mem_ker.mp (hu hg), MonoidHom.mem_ker.mp (h.1 hg), one_smul]
  · rw [Rho.char_twist]
    exact h.2.1.mul hm (hp _) (he _ (hp _))
  · rw [Rho.char_twist, h.2.2, twistMask, _root_.ite_eq_right hr, mul_comm, mul_assoc]

variable (K E α) (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)

private lemma fitting_induced (hc : 0 ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ v : FPlace ℚ in cofinite, ∀ V : Rho (Galois K), ∀ c : FPlace K → ℂ,
      (∀ w : FPlace K, w.p = v.p → FitsPrime E α C V c w) →
      FitsPrime E α D (V.induced i) (fun p => aggregate FPlace.q c p.q) v := by
  have hq : GoodQ (FPlace.q (K := K)) := standard_goodQ K
  obtain ⟨N, hN⟩ := hq.bound
  refine ⟨N * C, by positivity, ?_⟩
  filter_upwards [eventually_induced K] with v hv W d h
  obtain ⟨hu, ht⟩ := hv W i fun w e => (h w e).1
  let s := (hq.finite v.q).toFinset
  have hs : s.card ≤ N := by rw [← Set.ncard_coe_finset]; simpa [s] using hN v.q
  have hf (w) (hw : w ∈ s) :
      Small E (C * scale α v.q) (W.char w.arithFrob) ∧
      W.char w.arithFrob = (scale α v.q : ℂ) * d w := by
    have he : w.q = v.q := by simpa [s] using hw
    rw [← he]
    exact (h w (p_eq_of_q_eq w v he)).2
  rw [hq.aggregate_sum] at ht
  rw [FitsPrime, ht, hq.aggregate_sum, Finset.mul_sum]
  refine ⟨hu, ?_, Finset.sum_congr rfl fun w hw => (hf w hw).2⟩
  refine ⟨E.sum_mem (fun w hw => (hf w hw).1.1),
    IsIntegral.sum _ (fun w hw => (hf w hw).1.2.1), fun σ => ?_⟩
  rw [map_sum, mul_assoc]
  refine (norm_sum_le_of_le s (fun w hw => (hf w hw).1.2.2 σ)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by unfold scale; positivity)

variable {K E α}

section Runs

variable [NumberField E] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {u χ : Γ → ℂ}

private lemma run (h : Table ℓ u χ) (ha : 0 ≤ α) (hc : 0 ≤ C) (B : Finset Nat.Primes)
    (W : Rho (Galois ℚ)) (d : FPlace ℚ → ℂ) (hB : ℓ ∈ B)
    (hp : Pull W.char (cyclo ℚ ℓ) u χ)
    (hf : ∀ v : FPlace ℚ, v.p ∉ B → FitsPrime E α C W d v) :
    ∃ r : Run (standard ℚ) (h.template E ha hc),
      r.bad = B ∧ ∀ v : FPlace ℚ, v.p ∉ B →
        r.atPlace v = (scale α v.q : ℂ) * d v := by
  obtain ⟨π, hπ, hcont, htr, hχ⟩ := hp
  have vv (v : FPlace ℚ) : ∃ x : 𝓞 E,
      (v.p ∉ B → ((x : E) : ℂ) = W.char v.arithFrob) ∧
      (v.p ∈ B → x = 0) ∧
      ∀ j : InfinitePlace E, j (x : E) ≤ C * scale α v.q := by
    by_cases hv : v.p ∈ B
    · refine ⟨0, fun hn => False.elim (hn hv), fun _ => rfl, fun j => ?_⟩
      change j 0 ≤ _
      rw [map_zero]
      unfold scale; positivity
    · obtain ⟨he, hi, hg⟩ := (hf v hv).2.1
      obtain ⟨x, hx, hb⟩ := Transfer.exists_integer E he hi hg
      exact ⟨x, fun _ => hx, fun hn => False.elim (hv hn), hb⟩
  choose x hx hzero hg using vv
  let r : Run (standard ℚ) (h.template E ha hc) := {
    bad := B
    π := π
    val := x
    onto := hπ
    cont := hcont
    cyclo := hχ
    small := fun v hv e => hv (show (standard ℚ).p v ∈ B from e.symm ▸ hB)
    unram := by
      intro v hv g hg' g'
      change u _ = u _
      rw [htr, htr]
      have he : W.ρ (g*g') = W.ρ g' := by
        rw [map_mul, MonoidHom.mem_ker.mp ((hf v hv).1 hg'), one_mul]
      exact congrArg (LinearMap.trace ℂ _) he
    frob := fun v hv => (hx v hv).trans (htr _).symm
    growth := hg
    zero := hzero
  }
  exact ⟨r, rfl, fun v hv => (hx v hv).trans (hf v hv).2.2⟩

end Runs

omit [NumberField K] [Places K] in
private lemma NoWeight.hom {V : Rho (Galois K)}
    (h : NoWeight ℓ V) (n : ℕ) : (Rho.line (cyclo K ℓ ^ n)).homDim V = 0 := by
  rw [Rho.homDim, Module.finrank_zero_iff]
  refine ⟨fun f f' => ?_⟩
  refine DFunLike.ext _ _ (fun x => ?_)
  have hx (f : (Rho.line (cyclo K ℓ ^ n)).ρ.IntertwiningMap V.ρ) : f x = 0 := by
    refine h n _ fun g => ?_
    rw [← f.comm, ← map_smul]
    rfl
  exact (hx f).trans (hx f').symm

omit [Places K] in
private lemma tab_induced (hs : V.Semisimple) (hw : Soft ℓ V)
    (hn : NoWeight ℓ V) :
    Table ℓ (V.induced i).char (cyclo ℚ ℓ) where
  central := (V.induced i).char_mul_comm
  weak := (hw.induced i).char
  rank_finite := (V.induced i).translates_finite
  excludes n := (hs.induced i).excludes (cyclo ℚ ℓ ^ n) (by
    rw [Rho.homDim_induced]; exact hn.hom n)

private lemma away {P : FPlace K → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ S : Finset Nat.Primes, ∀ v : FPlace K, v.p ∉ S → P v := by
  refine ⟨((eventually_cofinite.mp h).image FPlace.p).toFinset, fun v hv => ?_⟩
  exact by_contra fun hn => hv ((Set.Finite.mem_toFinset _).mpr ⟨v, hn, rfl⟩)

private lemma uniform_aux (hs : V.Semisimple) (hw : Soft ℓ V)
    (hm : 0 < m) (S : Finset Nat.Primes)
    (ha : 0 ≤ α) (hc : 0 ≤ C) [NumberField E] (C' : ℝ)
    {ψ : ℝ → ℂ} (h : ContDiff ℝ ∞ ψ) (hp : HasCompactSupport ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in regions,
      ∀ θ : Galois K →* ℂ,
      (∀ g, θ g ^ m = 1) → Weak ℓ θ → NoWeight ℓ (V.twist θ) →
      ∀ a : FPlace K → ℂ, (∀ v, ‖a v‖ ≤ C') →
      (∀ v : FPlace K, v.p ∉ S ∪ z.2 → FitsPrime E α C (V.twist θ) a v) →
      ‖smooth FPlace.q z.1 ψ a‖ ≤ z.1 ^ (-1/2 + ε) := by
  let i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨D, hd, he⟩ := fitting_induced K E α i hc
  obtain ⟨S', hS'⟩ := away he
  let I := {θ : Galois K →* ℂ // (∀ g, θ g ^ m = 1) ∧ Weak ℓ θ ∧ NoWeight ℓ (V.twist θ)}
  suffices ∀ᶠ z in regions, ∀ θ : I, ∀ a : FPlace K → ℂ, (∀ v, ‖a v‖ ≤ C') →
      (∀ v : FPlace K, v.p ∉ S ∪ z.2 → FitsPrime E α C (V.twist θ.val) a v) →
      ‖smooth FPlace.q z.1 ψ a‖ ≤ z.1 ^ (-1/2 + ε) from
    this.mono fun _ hz θ h1 h2 h3 => hz ⟨θ, h1, h2, h3⟩
  refine freeze _ (GalAbs.restrict_injective i) (GalAbs.restrict i).continuous
    hw _ (cyclo_weak ℚ ℓ) hm Subtype.val (fun θ => θ.2.1) (fun θ => θ.2.2.1) ?_
  intro Γ _ _ _ _ _ u χ θ₀ hp₀
  have ht := (tab_induced i (hs.twist _) (hw.twist _ θ₀.2.2.1) θ₀.2.2.2).desc hp₀
  filter_upwards [uniform_compare K (ht.template E ha hd) (insert ℓ (S ∪ S')) C' h hp hε]
    with z hz θ hθ a hb hf
  obtain ⟨r, hr, hv⟩ := run (E := E) ht ha hd (insert ℓ (S ∪ S') ∪ z.2)
    ((V.twist θ.val).induced i) (fun v => aggregate FPlace.q a v.q) (by simp) hθ (by
      intro v hv
      simp only [Finset.mem_union, Finset.mem_insert, not_or] at hv
      refine hS' v hv.1.2.2 _ _ fun w e => hf w ?_
      rw [Finset.mem_union, e]
      exact not_or.mpr ⟨hv.1.2.1, hv.2⟩)
  refine hz r hr a hb fun v hvr => hv v ?_
  rwa [hr] at hvr

theorem twist_bound (hq : Transfer.Quality (standard K) ℓ E α V)
    (hs : V.Semisimple)
    (hc : ∀ᶠ v in cofinite, V.char v.arithFrob =
      (((v.q : ℝ)^α : ℝ) : ℂ) * c v)
    (hm : 0 < m)
    {ψ : ℝ → ℂ} (h : ContDiff ℝ ∞ ψ) (hp : HasCompactSupport ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in regions,
      ∀ θ : Galois K →* ℂ,
      (∀ g, θ g ^ m = 1) → IsOpen (θ.ker : Set (Galois K)) →
      NoWeight ℓ (V.twist θ) →
      (∀ v : FPlace K, v.p ∉ z.2 → v.inertia ≤ θ.ker) →
      ‖smooth FPlace.q z.1 ψ (twistMask (standard K) z.2 θ c)‖ ≤ z.1 ^ (-1/2 + ε) := by
  obtain ⟨E', hq', he⟩ := field hq hm
  obtain ⟨C, hC, hf, C', hp', hb⟩ := ready hq' hc
  obtain ⟨S, hS⟩ := away hf
  have := hq'.finite
  have : NumberField E' := NumberField.of_module_finite ℚ _
  filter_upwards [uniform_aux (E := E') hs (hs.soft hq.weak) hm S hq.nonneg hC.le C' h hp hε]
    with z hz θ hpow ho hn hu
  refine hz θ hpow (.of_isLocallyConstant (Mono.locally_ker θ ho)) hn _ ?_ ?_
  · intro v
    unfold twistMask
    split
    · rwa [norm_zero]
    · rw [norm_mul, norm_root hm (hpow _), mul_one]
      exact hb v
  · intro v hv
    rw [Finset.mem_union, not_or] at hv
    exact (hS v hv.1).twist hm he hpow (hu v hv.2) hv.2

theorem smoothed_eq {X : ℝ} (hx : 0 < X) {ψ : ℝ → ℂ} (hp : HasCompactSupport ψ)
    (R : Finset Nat.Primes) (θ : Galois K →* ℂ) (c : FPlace K → ℂ) :
    smoothed (standard K) X ψ R (fun v => c v * θ (FPlace.arithFrob v)) =
      smooth FPlace.q X ψ (twistMask (standard K) R θ c) := by
  rw [smooth_eq (standard_goodQ K) hx hp, smoothed]
  refine finsum_congr fun v => ?_
  rw [twistMask]
  split
  next h => simp [h]
  next h =>
    simp only [_root_.Set.mem_ofPred_eq, h, not_false_eq_true, finsum_true, atom]
    exact mul_right_comm _ _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
