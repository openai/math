module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open scoped ENNReal

namespace BSD.P3.Vol

section Cost

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {X Y : C}

/-- Triangle inequality with individual allowances. -/
theorem ocost_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) (w : J → ℝ) {v : ℝ}
    (h : ∑ j ∈ s, Real.exp (w j) ≤ Real.exp v) :
    ocost (∑ j ∈ s, f j) v ≤ ∑ j ∈ s, ocost (f j) (w j) := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at h
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.sum_empty, add_zero, Real.exp_le_exp] at h ⊢
      exact ocost_mono _ h
    have he := Real.exp_log (Finset.sum_pos (fun j _ => Real.exp_pos (w j)) hs)
    exact (ocost_add _ _ (he.symm ▸ h)).trans (add_le_add le_rfl (ih he.ge))

theorem ocost_sum_const {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) (w : ℝ) :
    ocost (∑ j ∈ s, f j) (w + ell s.card) ≤ ∑ j ∈ s, ocost (f j) w := by
  refine ocost_sum _ _ _ ?_
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, exp_ell, mul_comm]
  gcongr
  simp

theorem ocost_chain {n : ℕ} {Z : Fin (n+1) → C}
    (f : ∀ j : Fin n, Z (src j) ⟶ Z (tgt j)) (w : Fin n → ℝ) :
    ocost (chain f) (∑ j, w j) ≤ ∑ j, ocost (f j) (w j) := by
  induction n with
  | zero => simp [ocost_id _ le_rfl]
  | succ n ih =>
    rw [chain_cons, sum_tgt, sum_tgt (fun j => ocost _ _)]
    exact (ocost_comp ..).trans (add_le_add le_rfl (ih _ _))

theorem ocost_pow (f : End X) (n : ℕ) (w : ℝ) :
    ocost (X := X) (Y := X) (f ^ n) (n * w) ≤ n * ocost f w := by
  simpa [chain_pow] using ocost_chain (Z := fun _ => X)
    (fun _ : Fin n => f) (fun _ => w)

end Cost

namespace ScaledWeight

theorem sum_allowance {J : Type*} (s : Finset J) {f : J → ℝ≥0∞}
    (T h : ℝ)
    (hf : ∀ j ∈ s, f j ≤ ENNReal.ofReal
      (Real.exp (-(scale T * (h + ell s.card / scale T))))) :
    ∑ j ∈ s, f j ≤ ENNReal.ofReal (Real.exp (-(scale T * h))) := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ ≤ Real.exp (ell s.card) * _ := by gcongr; simp
    _ = _ := by rw [← Real.exp_add, mul_add, mul_div_cancel₀ _ (scale_pos _).ne']; ring_nf

variable {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)]
    [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
    {X Y : ∀ i, C i}
    {u T w : ι → ℝ}

section Sum

variable {J : ι → Type*} {F : ∀ i, J i → (X i ⟶ Y i)}

theorem finset_sum_scaled (s : ∀ i, Finset (J i))
    (hs : ScaledModerate u T (fun i => (s i).card))
    (hf : ScaledWeight (fun x : Σ i, (s i : Type _) => u x.1)
      (fun x => T x.1) (fun x => w x.1) (fun x => F x.1 x.2)) :
    ScaledWeight u T w (fun i => ∑ j ∈ s i, F i j) := by
  obtain ⟨P,hP⟩ := hf
  refine of_test ?_
  intro κ v r hr h hh h1
  let b i := ell (s (r i)).card / scale (T (r i))
  have hb : Poly v b := hr.trans (Poly.comp hs r)
  refine ⟨fun i => P (|u (r i)| + (h i + b i)) + b i, by growth_bound, fun i => ?_⟩
  dsimp [b]
  rw [mul_add, ← add_assoc, mul_div_cancel₀ _ (scale_pos _).ne']
  exact (ocost_sum_const ..).trans (sum_allowance _ _ _ fun j hj =>
    hP ⟨r i, j, hj⟩ _ ((h1 i).trans (le_add_of_nonneg_right (by positivity))))

private theorem toScaledModerate {a : ι → ℝ}
    (ha : Moderate u a) : ScaledModerate u T a := by
  refine ha.ell.of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity)]
  exact div_le_self (by positivity) (one_le_scale _)

theorem finset_sum (s : ∀ i, Finset (J i))
    (hs : Moderate u (fun i => (s i).card))
    (hf : ScaledWeight (fun x : Σ i, (s i : Type _) => u x.1)
      (fun x => T x.1) (fun x => w x.1) (fun x => F x.1 x.2)) :
    ScaledWeight u T w (fun i => ∑ j ∈ s i, F i j) :=
  finset_sum_scaled _ (toScaledModerate hs) hf

variable [∀ i, Fintype (J i)]

theorem sum_scaled (hs : ScaledModerate u T (fun i => Fintype.card (J i)))
    (hf : ScaledWeight (fun x : Sigma J => u x.1)
      (fun x => T x.1) (fun x => w x.1) (fun x => F x.1 x.2)) :
    ScaledWeight u T w (fun i => ∑ j, F i j) :=
  finset_sum_scaled _ hs (hf.reindex
    (fun x : Σ i, ↥(Finset.univ : Finset (J i)) => ⟨x.1,x.2⟩))

theorem sum (hs : Moderate u (fun i => Fintype.card (J i)))
    (hf : ScaledWeight (fun x : Sigma J => u x.1)
      (fun x => T x.1) (fun x => w x.1) (fun x => F x.1 x.2)) :
    ScaledWeight u T w (fun i => ∑ j, F i j) :=
  sum_scaled (toScaledModerate hs) hf

end Sum

section Chain

variable {n : ι → ℕ} {b : ∀ i, Fin (n i) → ℝ}

theorem chain {Z : ∀ i, Fin (n i + 1) → C i}
    {F : ∀ i (j : Fin (n i)), Z i (src j) ⟶ Z i (tgt j)}
    (hn : Poly u (fun i => n i))
    (hf : ScaledWeight (fun x : Σ i, Fin (n i) => u x.1)
      (fun x => T x.1) (fun x => b x.1 x.2) (fun x => F x.1 x.2)) :
    ScaledWeight u T (fun i => ∑ j, b i j) (fun i => BSD.chain (F i)) := by
  obtain ⟨P,hP⟩ := hf
  refine of_test ?_
  intro κ v r hr h hh h1
  let a i := ell (n (r i)) / scale (T (r i))
  have ha : Poly v a := hr.trans (Poly.comp (toScaledModerate hn.moderate) r)
  refine ⟨fun i => n (r i) * P (|u (r i)| + (h i + a i)), by growth_bound, fun i => ?_⟩
  let w := scale (T (r i)) * P (|u (r i)| + (h i + a i))
  have e : scale (T (r i)) * (n (r i) * P (|u (r i)| + (h i + a i))) =
      ∑ _ : Fin (n (r i)), w := by
    rw [mul_left_comm]
    simp [w]
  rw [e, ← Finset.sum_add_distrib]
  refine (ocost_chain ..).trans (sum_allowance _ _ _ fun j _ => ?_)
  rw [Finset.card_univ, Fintype.card_fin]
  exact hP ⟨r i, j⟩ _ ((h1 i).trans (le_add_of_nonneg_right (by positivity)))

theorem pow {F : ∀ i, End (X i)}
    (hf : ScaledWeight u T w (fun i => (F i : X i ⟶ X i))) (hn : Poly u (fun i => n i)) :
    ScaledWeight u T (fun i => n i * w i)
      (fun i => ((F i ^ n i : End (X i)) : X i ⟶ X i)) := by
  simpa [chain_pow] using chain (Z := fun i _ => X i) (F := fun i _ => F i)
    (b := fun i _ => w i) hn (hf.reindex (fun x : Σ i, Fin (n i) => x.1))

end Chain

section Absorb

open Filter Topology

/-- Any fixed multiple of the exponential eventually dominates the growth allowance. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth.eventually_le_mul_exp (P : Growth)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, P x ≤ ε * Real.exp x := by
  obtain ⟨n, hn⟩ := P.power
  have h : Tendsto (fun x : ℝ => (2*x)^n / Real.exp x) atTop (𝓝 0) := by
    simpa only [mul_pow, mul_div_assoc, div_eq_mul_inv, ← Real.exp_neg, mul_zero, mul_assoc]
      using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (2^n)
  filter_upwards [eventually_ge_atTop 2, h.eventually (ge_mem_nhds hε)] with x hx hx'
  refine le_trans (hn x (by linarith)) (le_trans ?_ ((div_le_iff₀ (Real.exp_pos x)).mp hx'))
  gcongr; linarith

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth.ell_absorb (P : Growth)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ d, P (ell d) ≤ c + ε * |d| := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (P.eventually_le_mul_exp hε)
  refine ⟨max (P a) ε, by positivity, fun d => ?_⟩
  rcases le_total (ell d) a with h|h
  · exact (P.mono h).trans ((le_max_left ..).trans (le_add_of_nonneg_right (by positivity)))
  · refine (ha _ h).trans ?_
    rw [exp_ell, mul_add, mul_one]
    exact add_le_add (le_max_right ..) le_rfl

/-- Absorb polynomial-in-log errors at any scale. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth.ell_absorb_scaled (P Q : Growth)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Growth, ∀ {x s d a : ℝ}, 1 ≤ s → a ≤ Q (x + ell d) →
      s * P (x + a / s) + a ≤ s * B x + ε * |d| := by
  let M := Q.comp (Growth.id + Growth.id) + 1
  have hM (x : ℝ) : Q (x+x) ≤ M x ∧ 1 ≤ M x := by
    simp only [M, Growth.add_apply, Growth.comp_apply, Growth.id_apply, Growth.one_apply]
    refine ⟨le_trans ?_ (le_add_of_nonneg_right zero_le_one),
      le_add_of_nonneg_left (by positivity)⟩
    gcongr <;> exact le_max_right ..
  let P' := P.comp (Growth.id + M)
  obtain ⟨c,hc,h⟩ := (M * P' + M).ell_absorb hε
  refine ⟨P' + M + Growth.const c, fun {x s d a} hs ha => ?_⟩
  simp only [Growth.add_apply, Growth.const_apply, abs_of_nonneg hc]
  have hs' := zero_lt_one.trans_le hs
  have hg (y : ℝ) (hy : x ≤ y) (hmy : a ≤ s * M y) :
      P (x + a / s) ≤ P' y := by
    refine P.mono (add_le_add (hy.trans (le_max_right ..)) ?_)
    exact (div_le_iff₀' hs').mpr hmy
  rcases le_or_gt a (s * M x) with hax | hax
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc) hs'.le)
    rw [mul_add]; gcongr; exact hg _ le_rfl hax
  · have hdx : x ≤ ell d := by
      by_contra! hd
      exact hax.not_ge (ha.trans ((Q.mono (add_le_add le_rfl hd.le)).trans
        ((hM _).1.trans (le_mul_of_one_le_left (by positivity) hs))))
    have ham := ha.trans ((Q.mono (add_le_add hdx le_rfl)).trans (hM _).1)
    have hsm : s ≤ M (ell d) :=
      (le_mul_of_one_le_right hs'.le (hM x).2).trans (hax.le.trans ham)
    calc
      _ ≤ M (ell d) * P' (ell d) + M (ell d) := by
        gcongr
        exact hg _ hdx (ham.trans (le_mul_of_one_le_left (by positivity) hs))
      _ ≤ _ := (h d).trans (add_le_add ((le_add_of_nonneg_left (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) hs)) le_rfl)

theorem absorb {F : ∀ i, X i ⟶ Y i} {d : ι → ℝ}
    (hf : ScaledWeight (fun i => |u i| + ell (d i) / scale (T i)) T w F)
    {ε : ℝ} (hε : 0 < ε) :
    ScaledWeight u T (fun i => w i + ε * |d i|) F := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨B,hB⟩ := P.ell_absorb_scaled Growth.id hε
  refine ⟨B, fun i h hh => (ocost_mono _ ?_).trans (hP i h hh)⟩
  rw [abs_of_nonneg (by positivity), add_right_comm _ _ h, add_right_comm (w i), add_assoc (w i)]
  refine add_le_add le_rfl ((le_add_of_nonneg_right (by positivity)).trans
    (hB (one_le_scale _) ?_))
  have := zero_le_one.trans hh
  exact le_max_of_le_right (le_add_of_nonneg_left (by positivity))

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Weight.absorb {F : ∀ i, X i ⟶ Y i} {d : ι → ℝ}
    (hf : Weight (fun i => |u i| + ell (d i)) w F)
    {ε : ℝ} (hε : 0 < ε) :
    Weight u (fun i => w i + ε * |d i|) F := by
  refine ScaledWeight.absorb ?_ hε
  simpa using hf

end Absorb

end ScaledWeight

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
