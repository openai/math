module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template.Failure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim

/-!
# Applying the graph contradiction

If NoKick fails, the fixed table and digit allocation from a Failure give
palette data satisfying all constraints, as well as tests (with responses
scaled as the table was). This contradicts the prime graph result.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology NumberField
open Function Set

namespace BSDSpec.Trace.Template

open BSD BSD.P7
open scoped Abelian

variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]

private lemma scale_kicks {u : ℕ} {real : Prop} {w s : Fin u → ℝ} {X R C D : ℝ}
    (hX : 0 < X) (hR : 0 ≤ R)
    {v : Nat.Primes → ℂ} (h : Kicks real w s X R C (primeTest v X))
    {t : ℂ} (ht : t ≠ 0) (hi : real → t.im = 0)
    (c : C ≤ D) (c₁ : ‖t‖ * C ≤ D) (c₂ : ‖t⁻¹‖ * C ≤ D)
    {v' : Nat.Primes → ℂ} (hv : ∀ q, v' q = t * v q) :
    Kicks real w s X R D (primeTest v' X) := by
  rcases h with ⟨P,Q,ψ,h⟩
  refine ⟨t • P, t⁻¹ • Q, ψ, ?_⟩
  have L (φ) : primeTest v' X φ = t * primeTest v X φ := by
    unfold primeTest
    rw [mul_finsum]
    refine finsum_congr fun q => ?_
    rw [hv]; ring
  exact {
    mul := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ ht, one_smul, h.mul]
    inv := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ ht, one_smul, h.inv]
    norm_P i j := by
      rw [Matrix.smul_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_left (h.norm_P i j) (norm_nonneg _)).trans c₁
    norm_Q i j := by
      rw [Matrix.smul_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_left (h.norm_Q i j) (norm_nonneg _)).trans c₂
    real_P a i j := by simp [hi a, h.real_P a]
    real_Q a i j := by simp [hi a, h.real_Q a]
    real_ψ := h.real_ψ
    support i := (h.support i).trans (Icc_subset_Icc (neg_le_neg c) c)
    sup i x := (h.sup i x).trans (by gcongr)
    integral i := (h.integral i).trans c
    lip i x y := (h.lip i x y).trans (by gcongr)
    response i hw x hx := by
      rw [L, ← mul_smul_comm]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [← mul_sub, norm_mul]
      apply (mul_le_mul_of_nonneg_left (h.response i hw x hx) (norm_nonneg _)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right c₁ (Real.rpow_pos_of_pos hX _).le
  }

namespace Failure.Batch

variable {T : Template ℓ Γ E} {f : Failure T} {v : FPlace E} (b : f.Batch v) (d : T.Native v)

private lemma cost_B (n) : (b.r n).cost ≤ b.B n := le_add_of_nonneg_left (b.score_pos n).le

private lemma bad_card {C : ℝ} (hc : (Real.log 2)⁻¹ ≤ C) (n) :
    (b.r n).bad.card ≤ C * b.B n := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by linarith [b.B_ge n]))
  rw [le_inv_mul_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), mul_comm]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (b.cost_B n)
  refine Finset.sum_le_sum fun (p : Nat.Primes) _ => Real.log_le_log (by norm_num) ?_
  change 2 ≤ (p:ℝ)
  exact_mod_cast p.property.two_le

private lemma disc_small :
    ∀ᶠ C : ℝ in atTop, ∀ n, ∀ L : d.FieldData ((b.plan d).M n) (b.r n),
      L.F.logRootDisc ≤ C * b.B n := by
  let t := ((b.plan d).σ + deg E * (b.plan d).K)
  have tn : 0 ≤ t := add_nonneg (b.plan d).σ_pos.le
    (mul_nonneg (Nat.cast_nonneg _) (by linarith [(b.plan d).K_ge]))
  filter_upwards [eventually_ge_atTop (1 + ((T.rank+1 : ℕ):ℝ) * (t * Real.log v.rad.q))]
    with C hc n L
  apply le_trans (L.F.logRootDisc_le (b.r n).bad L.unram)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by linarith [b.B_ge n]))
  rw [add_mul, one_mul]
  apply add_le_add (b.cost_B n)
  apply (Real.log_le_log (Nat.cast_pos.mpr Module.finrank_pos)
    (Nat.cast_le.mpr L.degree)).trans
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, mul_assoc _ (t*_),
    mul_right_comm t _ (b.B n)]
  have hm : ((b.plan d).M n : ℝ) ≤ t * b.B n :=
    ((b.plan d).M_bound n).trans (mul_le_mul_of_nonneg_left (b.score_le n) tn)
  have := v.rad.log_pos
  gcongr

private lemma word_parity {I : Type} [DecidableEq I] (a : I → LocalInt v.Completion) (i j : I)
    (h : v.base ∣ a j - (Pi.single i 1 : I → LocalInt v.Completion) j) (m : ℕ) :
    v.rad.t m ∣ v.locWord m (a j) - (if j=i then 1 else 0) := by
  have t := map_dvd (v.locWord m) h
  rw [v.locWord_base, map_sub] at t
  by_cases e : j=i <;> simpa [e] using t

variable [IsTopologicalGroup Γ]

private lemma palettes :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∃ pal : Palette (b.plan d) n C,
      pal.val = d.val (b.r n) := by
  let k := d.loss f.u + 1
  let p := b.plan d
  have mt : Tendsto p.M atTop atTop :=
    tendsto_atTop_mono p.b_le_M p.b_tendsto
  filter_upwards [eventually_ge_atTop ((Real.log 2)⁻¹), eventually_ge_atTop d.bound,
    eventually_ge_atTop (((v.rad.q : ℝ) ^ k) ^ (T.rank+1)),
    b.disc_small d] with C hc cb ck disc
  filter_upwards [p.b_tendsto.eventually (eventually_ge_atTop k),
    mt.eventually v.eventually_locWord_two] with n hk hm
  have trim : p.trim n = d.loss f.u := min_eq_left ((Nat.le_succ _).trans hk)
  obtain ⟨L⟩ := d.exists_fieldData (r:=b.r n) (hm:=hm)
  obtain ⟨c,ec⟩ := L.exists_character
  obtain ⟨src,hsrc⟩ := L.sets (hk.trans (p.b_le_M n)) ck (d.source f.u).pivot
  obtain ⟨snk,hsnk⟩ := L.sets (hk.trans (p.b_le_M n)) ck d.sink.pivot
  let lift (y : Fin p.N × src.idx) := L.atHue (src.color y.1 y.2)
  choose pick epick using d.col_pick
  refine ⟨{
    bad := (b.r n).bad
    bad_card := b.bad_card hc n
    val := d.val (b.r n)
    zero := d.val_zero _
    bound := fun q j => d.val_bound _ q j cb
    F := L.F
    disc := disc n L
    unram := L.unram
    chi := c
    cyclo := ?_
    col := fun g => v.locWord _ ∘ d.col (L.atHue g)
    pick := fun g => v.locWord _ ∘ pick (L.atHue g)
    pick_dot := fun g =>
      let w := v.locWord (p.M n)
      (w.map_dotProduct _ _).symm.trans ((congrArg w (epick (L.atHue g))).trans w.map_one)
    row := fun g => v.locWord _ ∘ d.row (L.atHue g)
    dot := fun q hq _ _ => L.dot_conj q hq
    src := src
    snk := snk
    parity := ?_
    spread := {
      aug := fun y => v.locWord _ ∘ d.aug f.u (lift y)
      D := d.D _ _
      D_surj := ?_
      k := fun y => v.locWord _ ∘ (d.source f.u).coord (lift y)
      D_aug := ?_
      parity := ?_
    }
    aug := ?_
  }, rfl⟩
  · intro q hq
    erw [← L.hue_apply, ec, d.cyclo _ q hq, map_natCast]
  · intro i z j
    apply word_parity (d.row _)
    have g := v.locWord_eq.mp (d.row_congr (hsnk i z) j)
    rw [d.row_pivot] at g
    exact (dvd_pow_self _ (Nat.succ_ne_zero _)).trans g
  · rw [trim]
    exact d.D_surj _ _
  · intro y
    have e :
        p.red (p.b_le_M n) ∘ (v.locWord _ ∘ d.col (lift y)) =
        v.locWord _ ∘ d.col (lift y) :=
      funext fun i => v.red_locWord _ _
    rw [e, trim]
    exact d.D_aug _ _ _
  · intro y j
    apply word_parity ((d.source f.u).coord _)
    have g := d.coord_congr _ (hsrc y.1 y.2) j
    rwa [Grid.coord_pivot] at g
  · intro y i
    have g : ((c (src.color y.1 y.2))⁻¹).val = v.locWord _ (d.χ (lift y)⁻¹) := by
      rw [← ec, map_inv, L.at_hue, map_inv]
    change v.locWord _ ((d.χ (lift y)⁻¹)^_) = _
    erw [g, map_pow]
    exact congrArg (· ^ i.val) (v.red_locWord (p.b_le_M n) _).symm

end Failure.Batch

omit [Places E]

/-- The graph theorem contradicts a Failure. At sufficiently large n
we have both palette data and the tests (accounting for the local
normalization by rescaling the polynomial response matrix). -/
lemma Failure.impossible [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    {T : Template ℓ Γ E} (f : Failure T) : False := by
  let := choices E
  obtain ⟨v,⟨d⟩⟩ := T.exists_native f.runs.some f.hc
  obtain ⟨b⟩ := f.batch_nonempty v
  let t := T.ι d.t
  obtain ⟨C,hC,c₁,c₂,palettes⟩ := ((eventually_ge_atTop f.C).and
    ((eventually_ge_atTop (‖t‖ * f.C)).and
      ((eventually_ge_atTop (‖t⁻¹‖ * f.C)).and (b.palettes d)))).exists
  obtain ⟨n,hn,p,hp⟩ := ((no_test (b.plan d) T.ι rfl f.w f.s f.strong (b.alloc d)
    (f.hC.trans hC)).and palettes).exists
  apply hn p
  apply scale_kicks ((b.plan d).X_pos n) ((b.plan d).R_pos n).le (b.tests n)
    ((map_ne_zero T.ι).mpr d.ne) (fun h => T.im h _) hC c₁ c₂
  intro q
  rw [hp, d.val_eq, map_mul]
  rfl

end BSDSpec.Trace.Template

end OAI.NumberTheory.BirchSwinnertonDyer
