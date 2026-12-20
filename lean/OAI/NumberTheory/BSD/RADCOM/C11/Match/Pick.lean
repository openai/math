module
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.Trial
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Selection
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Restrict
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Send
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Site
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Picking the record

Multiple slots make most positions successful. Use the permutation on
all successful positions itself; we can afford to omit few positions
and retain uniform separating-width constants. Charge both the
regrading discrepancy and the failure fraction in record selection.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Choose
open Sheet MRP C10 OAI.NumberTheory.HeckeWeil.AR Filter Finset
open scoped Classical

variable {S I Λ : Type}

/-! ## Success -/

def Live (R : Record (S × I)) (i : I) : Prop :=
  ∃ s, R.l (s,i) = 1

section
variable (P : Λ → Equiv.Perm I) (R : Record (S × I))

private theorem active_of_live [Nonempty S] {o : Λ}
    (ho : R.Fits (stretch S P o)) {r} (e : Fin r ≃ {i // Live R i}) :
    ∃ (a : Active (stretch S P) R r) (L R' : Fin r ↪ I),
      ∀ l, R.Fits (stretch S P l) → ∀ j, P l (L j) = R' (a.τ l j) := by
  -- Pick slot from the label vector alone.
  let pick (x : S → Fin 3) : S := Classical.epsilon fun s => x s = 1
  let lab (i : I) (s : S) := R.l (s,i)
  let L := e.toEmbedding.trans (Function.Embedding.subtype _)
  let R' := L.trans (P o).toEmbedding
  have hτ (l) : ∃ τ : Equiv.Perm (Fin r), R.Fits (stretch S P l) →
      ∀ j, lab (L j) = lab (L (τ j)) ∧ P l (L j) = R' (τ j) := by
    by_cases h : R.Fits (stretch S P l)
    swap
    · exact ⟨Equiv.refl _, fun g => (h g).elim⟩
    let m := (P l).trans (P o).symm
    have hm (i) : P o (m i) = P l i := (P o).apply_symm_apply _
    have hl (i) : lab i = lab (m i) := by
      funext s; unfold lab
      rw [h (s,i), ho (s,m i)]
      change R.r (s, P l i) = R.r (s, P o (m i))
      rw [hm]
    have hm' (i) : Live R i ↔ Live R (m i) := by
      change (∃ s, lab i s = 1) ↔ (∃ s, lab (m i) s = 1)
      rw [hl]
    let b := m.subtypeEquiv hm'
    refine ⟨(e.trans b).trans e.symm, fun _ j => ?_⟩
    change lab (L j) = lab (e (e.symm (b (e j)))) ∧ P l (L j) = P o (e (e.symm (b (e j))))
    rw [e.apply_symm_apply]
    exact ⟨hl (L j), (hm (L j)).symm⟩
  choose τ hτ using hτ
  let A : Fin r ↪ S × I :=
    ⟨fun j => (pick (lab (L j)), L j), fun _ _ h => L.injective (Prod.mk.inj h).2⟩
  let B : Fin r ↪ S × I :=
    ⟨fun j => (pick (lab (L j)), R' j), fun _ _ h => R'.injective (Prod.mk.inj h).2⟩
  refine ⟨⟨A,B,τ, fun l h j => ?_, fun _ _ j => ?_⟩, L, R', fun l h j => (hτ l h j).2⟩
  · exact Prod.ext (congrArg pick (hτ l h j).1) (hτ l h j).2
  · exact Classical.epsilon_spec (p := fun s => lab (L j) s = 1) (e j).property

end

variable [Fintype S] [Fintype I] [Nonempty I]

def miss (R : Record (S × I)) : ℝ :=
  (∑ i, if Live R i then (0 : ℝ) else 1) / Fintype.card I

omit [Fintype S] [Nonempty I] in
private theorem miss_nonneg (R : Record (S × I)) : 0 ≤ miss R := by
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> simp) (Nat.cast_nonneg _)

omit [Fintype S] in
private theorem card_live (R : Record (S × I)) :
    (1 - miss R) * Fintype.card I = Fintype.card {i // Live R i} := by
  rw [sub_mul, one_mul, miss, div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero),
    Fintype.card_subtype, ← sum_boole, sub_eq_iff_eq_add, ← sum_add_distrib]
  simp [ite_add_ite]

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  {B : Backdrop C}

def rate (B : Backdrop C) : ℝ := 1 - (len B.T - len B.K)

section
variable (g : B.Good)
include g

omit [C.ProductLength] in
private theorem test_live (J) : (B.test J).Live := by
  unfold Test.Live
  rw [B.pack]
  exact ⟨fun _ => g.rk.symm ▸ zero_lt_one, fun _ => g.rk.symm ▸ zero_lt_one⟩

private theorem weight_unit {J} (i j : J) : ∑ b, (B.test J).weight i j b = 1 := by
  rw [Test.sum_weight, B.pack]
  change (B.M * B.M).rk = 1
  rw [Ob.rk_mul, g.rk, mul_one]

private theorem rank_Z (J) [Fintype J] : (B.test J).Z.rk = 1 := by
  simpa only [prod_const_one, mul_one, weight_unit g, (g.valid J).sum_mass]
    using (B.test J).sum_mass_prod 1 (fun _ _ => 1)

omit g [C.Rectangle] [C.ProductLength] in
private theorem weight_one {J} (i j : J) :
    (B.test J).weight i j 1 = len B.T - len B.K := by
  rw [Test.weight, Test.hi_one, Test.lo_one]; rfl

private theorem tendsto_failure : Tendsto (fun n : ℕ => rate B ^ n) atTop (nhds 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · rw [rate, ← weight_one () (), sub_nonneg, ← weight_unit g () ()]
    exact single_le_sum (fun b _ => (g.valid _).weight_nonneg () () b) (mem_univ (1 : Fin 3))
  · unfold rate; linarith only [g.lt]

omit [Nonempty I] in
private theorem sum_mass_fail (π : Equiv.Perm (S × I)) (i : I) :
    ∑ R, (B.test (S × I)).mass π R * (if Live R i then (0 : ℝ) else 1) =
      rate B ^ Fintype.card S := by
  let f (j : S × I) (b : Fin 3) : ℝ := if j.2 = i → b ≠ 1 then 1 else 0
  have u (R : Record (S × I)) :
      ∏ j, f j (R.l j) = (if Live R i then (0 : ℝ) else 1) := by
    simp only [f, prod_boole, mem_univ, forall_const, Prod.forall,
      forall_eq]
    simp only [Ne, ← not_exists, Live, ite_not]
    congr
  have v (j : S × I) :
      ∑ b, (B.test _).weight j (π j) b * f j b = if j.2 = i then rate B else 1 := by
    by_cases h : j.2 = i
    · rw [ite_eq_left h, rate, ← weight_one j (π j), ← weight_unit g j (π j)]
      simp [Fin.sum_univ_succ, f, h]; ring
    · simp [f, h, weight_unit g]
  simpa only [u, v, Fintype.prod_prod_type, prod_ite_eq', mem_univ, ↓reduceIte, prod_const,
    card_univ] using (B.test _).sum_mass_prod π f

private theorem sum_mass_miss (π : Equiv.Perm (S × I)) :
    ∑ R, (B.test (S × I)).mass π R * miss R = rate B ^ Fintype.card S := by
  simp only [miss, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  simp only [sum_mass_fail g, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

end

/-! ## Width, regrade accuracy and active coverage on a single record -/

variable [C.Complete] [Fintype Λ] [DecidableEq I]
  {P : PermObj C Λ I}
  {d : Display (B.test (S × I)) P.X (stretch S P.π)}
  {k w K γ κ ε τ η : ℝ} {n : ℕ}

omit [C.ProductLength] [DecidableEq I] [Nonempty I] in
private theorem rank_miss_aux (law : d.Laws) (F : Record (S × I) → ℝ) (m : ℝ)
    (e : ∀ p, ∑ R, (B.test _).mass (stretch S P.π p) R * F R = m) :
    ∑ R, F R * (d.Y R).total.rk = m * P.X.total.rk := by
  simp only [Stack.rk_total, law.rank_part, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← e p, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

variable [C.Ab] [C.Biexact] [LinearOrder Λ]

private theorem pick_record (g : B.Good)
    (sel : Selects k w K γ κ)
    (hn : 0 < n) (he : ε ≤ κ)
    (se : ε ^ 2 ≤ (κ/2) * η ^ 2)
    (he' : 0 < η) (ht : 0 < τ) (sf : rate B ^ Fintype.card S ≤ (κ/2) * τ)
    (pw : P.GoodWidth k w n)
    (valid : d.Valid) (law : d.Laws)
    (ok : d.Accurate P.F (ε * Real.sqrt n)) :
    ∃ R, (d.result R P.π P.F).GoodWidth K γ n ∧
      miss R ≤ τ ∧
      dist ((d.Y R).gradedFlag (d.grade R P.F)) (d.grade R (P.X.gradedFlag P.F)) ^ 2 ≤
        η ^ 2 * n * (d.Y R).total.rk := by
  let f R := miss R * (d.Y R).total.rk / τ
  let b R := dist ((d.Y R).gradedFlag (d.grade R P.F)) (d.grade R (P.X.gradedFlag P.F)) ^ 2 /
    (η ^ 2 * n)
  have hη : 0 < η ^ 2 * n := by positivity
  have pf R : 0 ≤ f R :=
    div_nonneg (mul_nonneg (miss_nonneg _) (Ob.rk_nonneg _)) ht.le
  have pb R : 0 ≤ b R := div_nonneg (sq_nonneg _) hη.le
  have s : ∑ R, (f R + b R) ≤ κ * ((B.test (S × I)).Z.rk * P.X.total.rk) := by
    rw [rank_Z g, one_mul, sum_add_distrib,
      show κ * P.X.total.rk = (κ/2) * P.X.total.rk + (κ/2) * P.X.total.rk by ring]
    apply add_le_add
    · unfold f
      rw [← sum_div, rank_miss_aux law miss (rate B ^ Fintype.card S)
        (fun _ => sum_mass_miss g _), div_le_iff₀ ht]
      exact (mul_le_mul_of_nonneg_right sf pw.pos.le).trans_eq (by ring)
    · unfold b
      rw [← sum_div, div_le_iff₀ hη]
      refine ok.regrade.trans ?_
      rw [rank_Z g, one_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right se (Nat.cast_nonneg _)) pw.pos.le).trans_eq (by ring)
  obtain ⟨R,l,h⟩ := sel hn pw (by rw [rank_Z g]; exact zero_lt_one) valid ok he
    (fun R => add_nonneg (pf R) (pb R)) s
  refine ⟨R,l, le_of_mul_le_mul_right ?_ l.pos,
    (div_le_iff₀' hη).mp ((le_add_of_nonneg_left (pf R)).trans h)⟩
  exact (div_le_iff₀' ht).mp ((le_add_of_nonneg_right (pb R)).trans h)

variable [Nonempty S]

omit [C.ProductLength] [C.Ab] [C.Biexact] [LinearOrder Λ] in
private theorem active_width (law : d.Laws) {R : Record (S × I)}
    (width : (d.result R P.π P.F).GoodWidth K γ n)
    (hK : 0 < K) (hg : 0 ≤ γ)
    (ht : miss R < 1) (ht' : miss R ≤ (γ / (4 * K)) ^ 2) :
    Nonempty Λ ∧ ∃ (r : ℕ) (_ : Nonempty (Fin r)) (a : Active (stretch S P.π) R r),
      (d.result R a.τ P.F).GoodWidth (4 * K) (γ / 2) n := by
  have fit (l) (hl : 0 < ((d.Y R).part l).rk) : R.Fits (stretch S P.π l) := by
    by_contra h
    rw [law.rank_part, Test.mass, ite_eq_right h, zero_mul] at hl
    exact (lt_irrefl _ hl)
  obtain ⟨o,ho⟩ : ∃ l, 0 < ((d.Y R).part l).rk := by
    by_contra! h
    have p : 0 < (d.Y R).total.rk := width.pos
    rw [Stack.rk_total] at p
    exact (sum_nonpos fun i _ => h i).not_gt p
  let r := Fintype.card {i // Live R i}
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have pos : 0 < (r : ℝ) := (card_live R) ▸ mul_pos (sub_pos.mpr ht) hi
  obtain ⟨a,L,R',h⟩ := active_of_live P.π R (fit _ ho) (Fintype.equivFin _).symm
  refine ⟨⟨o⟩, r, ⟨⟨0, by exact_mod_cast pos⟩⟩, a,
    width.restrict a.τ L R' hK hg (fun l hl => h l (fit l hl)) ?_⟩
  rw [Fintype.card_fin, ← card_live R]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left ht' _) hi.le

variable [C.Linear ℚ] [C.Catalytic] [RecordLaws]
  {N : Sheet} [N.Length] [N.Complete]

private theorem draft_aux {m δ}
    (sel : Selects k w K γ κ)
    (hk : k ≤ K) (hK : 0 < K) (hg : 0 ≤ γ)
    (g : B.Good)
    (hn : 0 < n) (he : ε ≤ κ)
    (se : ε ^ 2 ≤ (κ/2) * η ^ 2)
    (he' : 0 < η) (ht : 0 < τ) (t₁ : τ < 1) (t₂ : τ ≤ (γ / (4 * K)) ^ 2)
    (sf : rate B ^ Fintype.card S ≤ (κ/2) * τ)
    (ap : (B.test (S × I)).Approx m δ) (work : Works S k ε δ m n)
    (Φ : N.Map C) [Φ.Total] [Φ.PP] [Φ.LengthPreserving]
    (Q : PermObj N Λ I) (hQ : Q.GoodSep k w n) :
    Draft Φ B (4 * K) (γ / 2) η n := by
  have l := Φ.linkedStack_send Q.X (fun _ => by wt)
  let P : PermObj C Λ I := Q.send (Q.X.send Φ (fun _ => by wt)) (Φ.link Q.X.total)
  have pw : P.GoodSep k w n := hQ.send l Φ.scaleLen_one zero_lt_one
  obtain ⟨d,valid⟩ := RecordLaws.exists_display (g.valid _) P.X (stretch S P.π)
  have law := RecordLaws.laws valid
  obtain ⟨R,width,hc,close⟩ := pick_record g sel hn he se he' ht sf pw.toGoodWidth valid law
    (work pw (test_live g _) ap valid)
  obtain ⟨hl,r,hr,a,width'⟩ := active_width law width hK hg (hc.trans_lt t₁) (hc.trans t₂)
  let T : Trial Φ B (S × I) Λ r :=
    ⟨Q.X, P.X, Φ.link Q.X.total, P.F, stretch S P.π, R, a, d⟩
  have le : k * Real.sqrt n ≤ 4 * K * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (by linarith only [hk, hK]) (Real.sqrt_nonneg _)
  refine ⟨S × I, Λ, inferInstance, inferInstance, inferInstance, hl, inferInstance, r, hr, T,
    ⟨⟨_,l⟩, ?_, valid, pw.bound.mono (neg_le_neg le) le, width', close⟩⟩
  intro t
  exact ⟨_, Q.F.atCut_le t, (l.via Φ.scaleLen_one).cut Q.F t⟩

/-- Uniform constants are fixed first. Slot count, test tolerance,
rectangle count, and position/width scale are subsequently free. -/
public theorem draft (C : Sheet)
    [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.Complete]
    [C.ProductLength] [C.Linear ℚ] [C.Catalytic]
    [RecordEstimate] [RecordSelection] (hp : HasPerm N) :
    ∃ K γ : ℝ, 1 ≤ K ∧ 0 < γ ∧
      ∀ (Φ : N.Map C) [Φ.Total] [Φ.PP] [Φ.LengthPreserving]
        (B : Backdrop C), B.Good → ∀ η : ℝ, 0 < η →
        ∀ n₀ : ℕ, ∃ n ≥ n₀, Draft Φ B K γ η n := by
  obtain ⟨k,hk,w,hw,p⟩ := hp
  obtain ⟨K,hK,γ,hg,κ,hκ,sel⟩ := RecordSelection.selects hk hw
  have Kpos := lt_of_lt_of_le zero_lt_one (hk.trans hK)
  refine ⟨4 * K, γ / 2, by linarith only [hk, hK], by positivity, ?_⟩
  intro Φ _ _ _ B g η hη n₀
  let τ := min (1/2) ((γ / (4 * K)) ^ 2)
  let ε := min κ (Real.sqrt ((κ/2) * η ^ 2))
  have ht : 0 < τ := by unfold τ; positivity
  have t₁ : τ < 1 := (min_le_left ..).trans_lt (by norm_num)
  have he : 0 < ε := by unfold ε; positivity
  have se : ε ^ 2 ≤ (κ/2) * η ^ 2 := (Real.le_sqrt he.le (by positivity)).mp (min_le_right ..)
  obtain ⟨s, sf, hs⟩ := (((tendsto_failure g).eventually
    (ge_mem_nhds (show 0 < (κ/2) * τ from by positivity))).and (eventually_gt_atTop 0)).exists
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  obtain ⟨δ,hδ,est⟩ := RecordEstimate.estimate (Fin s) hk he
  obtain ⟨m,ap⟩ := g.approx δ hδ
  obtain ⟨n, work, pn, hn⟩ := ((est m).and (p.and (eventually_gt_atTop n₀))).exists
  obtain ⟨r,hr,Λ,f,Q,hQ,_⟩ := pn
  let : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  let : LinearOrder Λ := LinearOrder.lift' _ (Fintype.equivFin Λ).injective
  exact ⟨n, hn.le, draft_aux sel hK Kpos hg.le g (by omega) (min_le_left ..) se hη ht t₁
    (min_le_right ..) (by rw [Fintype.card_fin]; exact sf) (ap _) work Φ Q hQ⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Choose
