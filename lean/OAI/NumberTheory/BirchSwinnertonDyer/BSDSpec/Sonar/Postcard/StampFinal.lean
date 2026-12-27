module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Stamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Residual.Residual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Sonar.Postcard.Zeta.Zeta

/-!
# Stamp proof

Agreement via the bounded-degree residual test, then reconstruction
of good factors.
-/

set_option autoImplicit false
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace

section

variable {K : Type} [Field K] [NumberField K]

section General

variable {F : Frame K} {g h : ℕ} {θ : ℚ} {S T : Finset F.V} {y : T → ℕ} {L : Ext K}

omit [NumberField K] in
private lemma det_conj (r : Probe g h L) (x t : Gal(L/K)) :
    (1 - r (t*x*t⁻¹)).det = (1 - r x).det := by
  rw [map_mul, Matrix.det_one_sub_mul_comm, ← map_mul, inv_mul_cancel_left]

private lemma many (cert : Cert F g S T θ) (hθ : 0 ≤ θ)
    (L' : Ext K) (hL' : Family F S (2^m g) L') (C : Set Gal(L'/K)) (hne : C.Nonempty)
    (hc : ∀ x ∈ C, ∀ y, IsConj x y → y ∈ C) (size : Nat.card Gal(L'/K) ≤ m g * C.ncard) :
    2 * θ * T.card < ({v : T | geo F L' v ∈ C}.ncard : ℚ) := by
  refine lt_of_le_of_lt ?_ (cert.hits L' hL' C hne hc)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc (2 * θ)]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [← mul_div_assoc, one_le_div (by exact_mod_cast Nat.card_pos)]
  exact_mod_cast size

private lemma few {a b : Probe g h L} (ha : Fit F T θ y a) (hb : Fit F T θ y b)
    (U : Set T)
    (hne : ∀ v ∈ U, (1 - a (geo F L v)).det ≠ (1 - b (geo F L v)).det) :
    (U.ncard : ℚ) ≤ 2 * θ * T.card := by
  rw [mul_assoc, two_mul]
  refine le_trans ?_ (add_le_add ha hb)
  norm_cast
  refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_union_le ..)
  intro v hv
  specialize hne v hv
  by_cases h : (1 - a (geo F L v)).det = y v
  · right; exact fun e => hne (h.trans e.symm)
  · left; exact h

open Filter in
private lemma can_precise (F : Frame K) (g : ℕ)
    {α : Type} [Finite α] (v : α → F.V) : ∃ h, Precision F g v h := by
  have e : ∀ᶠ (h : ℕ) in atTop, ∀ i, ∀ j ∈ Set.Iic (2 * 4^g),
      (1 + Real.sqrt (F.q (v i)) ^ j) ^ (2*g) < 2^h := by
    refine eventually_all.mpr fun i => (Set.finite_Iic _).eventually_all.mpr fun j _ => ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually (eventually_gt_atTop _)
  obtain ⟨h,hh,he⟩ := ((eventually_gt_atTop 0).and e).exists
  exact ⟨h,hh,fun i _ _ hi => he i _ hi⟩

open Polynomial
variable {n q : ℕ} {P : Polynomial ℤ}

private lemma card_le (hp : Box n q P) : (toC P).roots.card ≤ n :=
  (Polynomial.card_roots' _).trans (natDegree_map_le.trans hp.degree)

private lemma bounded {s : Multiset ℂ} (hs : ∀ z ∈ s, ‖z‖ = Real.sqrt q)
    (j : ℕ) : ‖(s.map (1 - · ^ j)).prod‖ ≤ (1 + Real.sqrt q ^ j)^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    rw [Multiset.forall_mem_cons] at hs
    refine mul_le_mul ((norm_sub_le ..).trans ?_) (ih hs.2) (norm_nonneg _) (by positivity)
    rw [norm_one, norm_pow, hs.1]

/-- The power-sum/zeta argument gives uniqueness in the reconstruction step. -/
private lemma unique {v : F.V} (hv : 1 < F.q v) {r : Probe g h L} {Q : Polynomial ℤ}
    (hp : Rebuild F r v P) (hq : Rebuild F r v Q) : toC P = toC Q := by
  have hr : (1:ℝ) < Real.sqrt (F.q v) := by rwa [Real.lt_sqrt zero_le_one, one_pow, Nat.one_lt_cast]
  have eq : (toC P).roots = (toC Q).roots := by
    apply BSD.P8.Sonar.Postcard.Zeta.recover (zero_lt_one.trans hr) hr.ne' hp.pure hq.pure (2 * 4^g)
    · rw [two_mul, show (4:ℕ)^g = 2^(2*g) by rw [pow_mul]; norm_num]
      gcongr <;> try decide
      · exact card_le hp.box
      · exact card_le hq.box
    · intro j hj
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
      rw [hp.counts j lo hi, hq.counts j lo hi]
  rw [(IsAlgClosed.splits (toC P)).eq_prod_roots_of_monic (hp.box.monic.map _),
    (IsAlgClosed.splits (toC Q)).eq_prod_roots_of_monic (hq.box.monic.map _), eq]

end General

open BSD BSD.Common

variable [Places K] {g h : ℕ} {θ : ℚ} {S T : Finset (standard K).V} {y : T → ℕ} {L : Ext K}

/-- Higher powers, etc., can be read via *any* fit. -/
private lemma agree (cert : Cert (standard K) g S T θ) (hθ : 0 ≤ θ)
    (hL : Clear (standard K) S L) (hh : 0 < h)
    {a b : Probe g h L} (ha : Fit (standard K) T θ y a) (hb : Fit (standard K) T θ y b) (x) :
    (1 - a x).det = (1 - b x).det := by
  by_contra ne
  obtain ⟨R,hr,fin,q,f,c,size,⟨w,hw⟩,read⟩ := Residual.det_test hh a b ⟨x,ne⟩
  -- Descend the residual test to the small field L'.
  let ρ := q.comp (restr L)
  have lc : IsLocallyConstant ρ := (restr_lc L).comp q
  have sm : Nat.card (Set.range ρ) ≤ 2 ^ m g :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans size
  obtain ⟨L',fam,q',lift⟩ := factor (S := S) ρ lc
    (fun v hv σ hσ => by change q _ = 1; rw [hL v hv σ hσ, map_one]) sm
  have val (σ : Galois K) :
      f (q' (restr L' σ)) = c * ((1 - a (restr L σ)).det - (1 - b (restr L σ)).det) := by
    rw [lift]
    exact read _

  let C := {z | f (q' z) ≠ 0}
  have hne : C.Nonempty := by
    obtain ⟨σ,rfl⟩ := restr_surjective L w
    refine ⟨restr L' σ, ?_⟩
    change f _ ≠ 0
    rw [lift]
    exact hw
  have hc : ∀ z ∈ C, ∀ y, IsConj z y → y ∈ C := by
    intro z hz y e
    obtain ⟨t,rfl⟩ := isConj_iff.mp e
    obtain ⟨σ,rfl⟩ := restr_surjective L' z
    obtain ⟨τ,rfl⟩ := restr_surjective L' t
    change f _ ≠ 0
    rw [← map_mul, ← map_inv, ← map_mul, val, map_mul, map_mul (restr L), map_inv,
      det_conj, det_conj, ← val]
    exact hz

  -- Its support C must have many hits; Fit forbids that.
  have hits := many cert hθ L' fam C hne hc (Residual.support (m g) q' f hne size)
  refine hits.not_ge (few ha hb _ ?_)
  intro v hv e
  unfold geo at e
  exact hv ((val _).trans (by rw [e, sub_self, mul_zero]))

/-- At high precision with a probe reading the true counts mod `2^h`,
the reconstruction test passes on the right polynomial. -/
private lemma rebuild_true (v : FPlace K) {r : Probe g h L}
    (high : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * 4^g → (1 + Real.sqrt v.q ^ j)^(2*g) < 2^h)
    {A : Points K} (ha : A.IsAV) (hd : A.dim = g) (good : A.Good v.toPrime)
    (read : ∀ j : ℕ, 0 < j → (1 - r (geo (standard K) L v) ^ j).det = A.count v.toPrime j) :
    ∃ P, Rebuild (standard K) r v P ∧ RightPoly (standard K) A v P := by
  obtain ⟨P,box,hP,right⟩ := (town K).rightPoly_exists ha hd v
  have eq : toC P = (A.euler v.toPrime).reverse := right
  have pure : ∀ z ∈ (toC P).roots, ‖z‖ = Real.sqrt ((standard K).q v) := by
    rw [eq, (standard K).q_eq]
    exact (((town K).counted ha).shape.pure _ good).2
  refine ⟨P,⟨box,pure,?_⟩,right⟩
  intro j lo hi
  have prod : ((toC P).roots.map (1 - · ^ j)).prod = (A.count v.toPrime j : ℂ) := by
    rw [eq]
    exact (town K).det_point ha v good j lo
  rw [prod, read j lo, ZMod.val_natCast_of_lt]
  have b := bounded pure j
  rw [prod, Complex.norm_natCast] at b
  have lt : (A.count v.toPrime j : ℝ) < 2^h :=
    lt_of_le_of_lt (b.trans (pow_le_pow_right₀ (by simp) (card_le box))) (high j lo hi)
  exact_mod_cast lt

end

open BSD

theorem stampResult (K : Type) [Field K] [NumberField K] [Places K] :
    StampResult (standard K) := by
  intro g S T θ y A hθ above cert ha hd safe err α _ v hv post done
  refine ⟨can_precise .., fun h high => ⟨cover_exists .., fun L cover => ?_⟩⟩
  obtain ⟨b,read⟩ : ∃ b : Probe g h L, ∀ v ∉ S, ∀ j : ℕ, 0 < j →
      (1 - b (geo (standard K) L v)^j).det = A.count ((standard K).index v) j :=
    (town K).exists_good_mod ha hd S safe ⟨2, Nat.prime_two⟩ above h high.1 L cover
  have fit : Fit (standard K) T θ y b := by
    refine le_trans ?_ err
    norm_cast
    refine Set.ncard_le_ncard ?_
    intro v hv e
    apply hv
    rw [e]
    simpa using read v (Finset.disjoint_right.mp cert.disjoint v.property) 1 Nat.one_pos

  refine ⟨⟨b,fit⟩, fun r hr => ?_⟩
  have rebuild (i : α) : ∃ P,
      Rebuild (standard K) r (v i) P ∧ RightPoly (standard K) A (v i) P := by
    apply rebuild_true (v i) (high.2 i) ha hd (safe _ (hv i))
    intro j hj
    rw [← map_pow, agree cert hθ.1 cover.1 high.1 hr fit, map_pow]
    exact read _ (hv i) j hj
  choose P rebuild right using rebuild
  exact ⟨⟨P,rebuild⟩, fun Q hQ => done Q fun i =>
    (unique (FPlace.one_lt_q _) (hQ i) (rebuild i)).trans (right i)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
