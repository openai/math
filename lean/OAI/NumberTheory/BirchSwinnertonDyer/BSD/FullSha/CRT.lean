module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.At
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Simultaneous integral approximation

Targets consist of locally integral coordinates in Qbar fixed by the decomposition
groups at absolute places. Equivariance is all that is required. We
identify these coordinates as completion points, then use the Chinese
remainder theorem. No assertion on height here.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 NumberField

section

variable {K : Type} [Field K] [NumberField K] [Places K]


private def ball (v : FPlace K) {ε : ℝ} (hε : 0 < ε) : Ideal (𝓞 K) where
  carrier := {x | ‖v.intMap x‖ < ε}
  zero_mem' := by simpa
  add_mem' := by
    intro x y hx hy
    change ‖_‖ < ε
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hy)
  smul_mem' := by
    intro x y hy
    change ‖_‖ < ε
    rw [smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (v.intMap x).property).trans_lt hy

private lemma ball_le (v : FPlace K) {ε : ℝ} (hε : 0 < ε)
    {P : Ideal (𝓞 K)} (hP : P.IsMaximal) (h : ball v hε ≤ P) : v.asIdeal = P := by
  apply Ideal.IsMaximal.eq_of_le (by infer_instance) hP.ne_top
  intro x hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ((v.abs_lt_one_iff_mem _).mpr hx)
  apply hP.isPrime.mem_of_pow_mem n
  apply h
  change ‖_‖ < ε
  rw [map_pow, norm_pow]
  exact hn

private lemma simultaneous {J : Type} [Finite J] (v : J → FPlace K)
    (hv : Function.Injective v) (z : (j : J) → (v j).Completion) (hz : ∀ j, ‖z j‖ ≤ 1)
    (ε : J → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ x : 𝓞 K, ∀ j, ‖algebraMap K _ x - z j‖ < ε j := by
  choose y hy using fun j => Metric.denseRange_iff.mp (v j).denseRange_intMap ⟨_, hz j⟩ _ (hε j)
  let I (j) := ball (v j) (hε j)
  have hp : Pairwise (Function.onFun IsCoprime I) := by
    intro i j h
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    exact h (hv (FPlace.asIdeal_injective
      ((ball_le _ _ hP (le_sup_left.trans hle)).trans
        (ball_le _ _ hP (le_sup_right.trans hle)).symm)))
  obtain ⟨x,hx⟩ := (Ideal.quotientInfRingEquivPiQuotient I hp).surjective
    (fun j => Ideal.Quotient.mk (I j) (y j))
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨x, fun j => ?_⟩
  have h : ‖(v j).intMap (x - y j)‖ < ε j :=
    (Ideal.Quotient.eq (I := I j)).mp (congrFun hx j)
  rw [map_sub] at h
  rw [← sub_add_sub_cancel _ ((v j).intMap (y j) : (v j).Completion)]
  have he := hy j
  rw [dist_comm, dist_eq_norm] at he
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h he)

end

private lemma finite_fiber {K : Type} [Field K] [NumberField K] [Places K]
    (S : Finset Nat.Primes) : Finite {v : FPlace K // v.p ∈ S} := by
  let f (v : {v : FPlace K // v.p ∈ S}) :
      (p : S) × {w : FPlace K // w.below ℚ = ratPlace p.val} :=
    ⟨⟨_,v.2⟩, v.1, v.1.below_rat⟩
  exact Finite.of_injective f fun _ _ e => Subtype.ext (congrArg (fun x => x.2.val) e)

open scoped LocalNorm

private lemma target {p : Nat.Primes} {E : IntermediateField ℚ Qbar} [NumberField E]
    (w : FPlace E) (u : Above p) (a : Qbar) (hu : u.place E = w) (ha : u.abs a ≤ 1)
    (h : ∀ σ ∈ E.fixingSubgroup, σ ∈ u.decomp → σ a = a) :
    ∃ z : w.Completion, ‖z‖ ≤ 1 ∧ ∀ x : E, ‖algebraMap E _ x - z‖ = u.abs (x-a) := by
  obtain ⟨c,hc⟩ := GChart.exists_chart u hu
  obtain ⟨z,hz⟩ := hc.invariant h
  use z
  constructor
  · rw [← norm_algebraMap' (AlgebraicClosure w.Completion), hz, hc.norm]
    exact ha
  intro x
  rw [← norm_algebraMap' (AlgebraicClosure w.Completion), map_sub, hz,
    ← IsScalarTower.algebraMap_apply, ← (c.embed w).commutes, ← map_sub, hc.norm]
  rfl

lemma crt_integers (E : IntermediateField ℚ Qbar) [NumberField E]
    {ι : Type*} (S : Finset Nat.Primes) (ε : Nat.Primes → ℝ) (hε : ∀ p ∈ S, 0 < ε p)
    (P : ∀ p, Above p → (ι → Qbar) → Prop)
    (hne : ∀ p ∈ S, ∀ u : Above p, ∃ a : ι → Qbar,
      (∀ σ ∈ E.fixingSubgroup, P p (σ • u) (fun i => σ (a i))) ∧
      (∀ i, u.abs (a i) ≤ 1) ∧
      ∀ σ ∈ E.fixingSubgroup, σ ∈ u.decomp → ∀ i, σ (a i) = a i) :
    ∃ x : ι → 𝓞 E,
      ∀ p ∈ S, ∀ u, ∃ a, P p u a ∧ ∀ i, u.abs ((x i : E) - a i) < ε p := by
  let J := {w : FPlace E // w.p ∈ S}
  choose u hu using fun j : J => (GChart.standard E).exists_frames j.1 rfl
  choose a hp hsmall hl using fun j : J => hne _ j.2 (u j)
  choose z hz he using fun i (j : J) => target j.1 (u j) (a j i) (hu j).place (hsmall j i)
    (fun σ hs hd => hl j σ hs hd i)
  have : Finite J := finite_fiber S
  choose x hx using fun i => simultaneous (J := J) _ Subtype.val_injective (z i) (hz i)
    _ (fun j => hε _ j.2)
  refine ⟨x, ?_⟩
  intro p hmem v
  obtain ⟨j,hj,e⟩ : ∃ j : J, v.place E = j.1 ∧ p = j.1.p :=
    ⟨⟨_, (v.place_p E).symm ▸ hmem⟩, rfl, (v.place_p E).symm⟩
  subst p
  obtain ⟨σ,hs,rfl⟩ := (u j).exists_smul_of_place E v ((hu j).place.trans hj.symm)
  refine ⟨_, hp j _ hs, fun i => ?_⟩
  rw [← show σ (x i : E) = _ from hs (x i), ← map_sub, Above.abs_smul_apply, ← he]
  exact hx i j

/-- Approximate good integral targets (any number of coordinates). At
each absolute place we need existence of a locally defined tuple whose
entire simultaneous Galois orbit is acceptable. -/
lemma crt_orbit (E : IntermediateField ℚ Qbar) [FiniteDimensional ℚ E]
    {ι : Type*} (S : Finset Nat.Primes) (ε : Nat.Primes → ℝ) (hε : ∀ p ∈ S, 0 < ε p)
    (P : ∀ p, Above p → (ι → Qbar) → Prop)
    (hne : ∀ p ∈ S, ∀ u : Above p, ∃ a : ι → Qbar,
      (∀ σ ∈ E.fixingSubgroup, P p (σ • u) (fun i => σ (a i))) ∧
      (∀ i, u.abs (a i) ≤ 1) ∧
      ∀ σ ∈ E.fixingSubgroup, σ ∈ u.decomp → ∀ i, σ (a i) = a i) :
    ∃ x : ι → Qbar, (∀ i, x i ∈ E) ∧
      (∀ p (u : Above p) i, u.abs (x i) ≤ 1) ∧
      ∀ p ∈ S, ∀ u, ∃ a, P p u a ∧ ∀ i, u.abs (x i - a i) < ε p := by
  have : NumberField E := NumberField.of_module_finite ℚ _
  obtain ⟨x,hx⟩ := crt_integers E S ε hε P hne
  refine ⟨fun i => (x i : E), fun i => (x i : E).property, ?_, ?_⟩
  · intro p v i
    exact (v.abs_place E (x i)).symm.trans_le ((v.place E).abs_le_one _)
  exact hx

lemma crt_tuple (E : IntermediateField ℚ Qbar) [FiniteDimensional ℚ E]
    {ι : Type*} (S : Finset Nat.Primes) (ε : Nat.Primes → ℝ) (hε : ∀ p ∈ S, 0 < ε p)
    (P : ∀ p, Above p → (ι → Qbar) → Prop)
    (hinv : ∀ p ∈ S, ∀ u a, P p u a →
      ∀ σ ∈ E.fixingSubgroup, P p (σ • u) (fun i => σ (a i)))
    (hne : ∀ p ∈ S, ∀ u, ∃ a, P p u a ∧ (∀ i, u.abs (a i) ≤ 1) ∧
      ∀ σ ∈ E.fixingSubgroup, σ ∈ u.decomp → ∀ i, σ (a i) = a i) :
    ∃ x : ι → Qbar, (∀ i, x i ∈ E) ∧
      (∀ p (u : Above p) i, u.abs (x i) ≤ 1) ∧
      ∀ p ∈ S, ∀ u, ∃ a, P p u a ∧ ∀ i, u.abs (x i - a i) ≤ ε p := by
  obtain ⟨x, hx, hx', hx''⟩ := crt_orbit E S ε hε P fun p hp u =>
    let ⟨_, h, h'⟩ := hne p hp u; ⟨_, hinv p hp _ _ h, h'⟩
  exact ⟨x, hx, hx', fun p hp u => let ⟨_,h,h'⟩ := hx'' p hp u; ⟨_, h, fun i => (h' i).le⟩⟩


lemma Above.abs_prime_cast {p : Nat.Primes} (u : Above p) :
    u.abs p = (p : ℝ)⁻¹ := by
  rw [← Rat.cast_natCast, AbsPlace.abs_base, u.property]
  change ‖algebraMap ℚ ℚ_[p] _‖ = _
  rw [map_natCast, Padic.norm_p]

lemma crt_one_prime (E : IntermediateField ℚ Qbar) [NumberField E]
    {ι : Type*} (p : Nat.Primes) (a : ι → Above p → Qbar)
    (ha : ∀ i (u : Above p), u.abs (a i u) ≤ 1)
    (hg : ∀ i u σ, σ ∈ E.fixingSubgroup → σ (a i u) = a i (σ • u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ι → 𝓞 E, ∀ i (u : Above p), u.abs ((x i : E) - a i u) < ε := by
  let P (q) (u : Above q) (z : ι → Qbar) := ∀ h : q = p, ∀ i, z i = a i (h ▸ u)
  obtain ⟨x, hx⟩ := crt_integers E {p} (fun _ => ε) (fun _ _ => hε) P (by
    intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    intro u
    refine ⟨fun i => a i u, fun σ h _ i => hg i _ σ h, fun i => ha i u,
      fun σ h h' i => (hg i _ σ h).trans (congrArg (a i) h')⟩)
  refine ⟨x, fun i u => ?_⟩
  obtain ⟨z,hz,h⟩ := hx p (by simp) u
  simpa only [hz rfl] using h i

/-- Simultaneous residue values of an equivariant target can be encoded
using the same number of symbols as global integral residues. -/
lemma residue_code (E : IntermediateField ℚ Qbar) [FiniteDimensional ℚ E]
    (p : Nat.Primes) (k : ℕ) {ι : Type*} (a : ι → Above p → Qbar)
    (ha : ∀ i (u : Above p), u.abs (a i u) ≤ 1)
    (hg : ∀ i u σ, σ ∈ E.fixingSubgroup → σ (a i u) = a i (σ • u)) :
    ∃ code : ι → Fin ((p.val ^ k)^Module.finrank ℚ E), ∀ i j, code i = code j →
      ∀ u : Above p, u.abs (a i u - a j u) ≤ ((p : ℝ)^k)⁻¹ := by
  have : NumberField E := NumberField.of_module_finite ℚ _
  obtain ⟨x,hx⟩ := crt_one_prime E p a ha hg
    (show 0 < ((p : ℝ)^k)⁻¹ from inv_pos.mpr (pow_pos (Nat.cast_pos.mpr p.prop.pos) _))
  let I : Ideal (𝓞 E) := Ideal.span {↑(p.val ^ k)}
  have hc : Nat.card (𝓞 E ⧸ I) = (p.val ^ k)^Module.finrank ℚ E := by
    change Ideal.absNorm (Ideal.span _) = _
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank]
    simp
  have := Nat.finite_of_card_ne_zero (α := 𝓞 E ⧸ I) (by
    rw [hc]; exact pow_ne_zero _ (pow_ne_zero _ p.prop.ne_zero))
  let e := Finite.equivFinOfCardEq hc
  refine ⟨fun i => e (Ideal.Quotient.mk _ (x i)), fun i j h u => ?_⟩
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (e.injective h))
  have hi := (hx i u).le
  rw [← sub_add_sub_cancel _ ((x i : E) : Qbar), ← sub_add_sub_cancel _ ((x j : E) : Qbar) (a j u)]
  rw [← neg_sub (a i u), AbsoluteValue.map_neg] at hi
  refine u.add_le hi (u.add_le ?_ (hx j u).le)
  have he : ((x i : E) : Qbar) - ((x j : E) : Qbar) = (p : Qbar)^k * ((z : E) : Qbar) := by
    simpa using congrArg (fun z : 𝓞 E => ((z : E) : Qbar)) hz
  rw [he]
  exact u.mul_le (by rw [map_pow, u.abs_prime_cast, inv_pow])
    ((u.abs_place E z).symm.trans_le ((u.place E).abs_le_one z))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
