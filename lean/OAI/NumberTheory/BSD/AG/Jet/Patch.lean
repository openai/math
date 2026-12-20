module

public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.RankCircuits.Place.Complete
import OAI.NumberTheory.BSD.C04.Pivot

/-!
# Adelic patching of a row adapted to a flag

Given a full flag and a bound on each graded-piece height,
build a row integral everywhere, primitive at one requested rational
prime, and archimedean size bounded using the running maximum of
the graded-piece bounds.

We first scale the desired graded piece and then correct the row by
earlier functionals, using adelic approximation each time. In order
not to pick up multiplying distortion at infinity, the inductive
hypothesis will not just bound values on the current step of the
flag: it asserts local extendibility with bounded entries.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Jet.Patch
open RankCircuits Filter Real

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Local target predicates for adelic approximation -/

private theorem approx_pred (d : Divisor K) (hd : adelicCost K ≤ d.deg)
    (P : Place K → K → Prop)
    (hp : ∀ {v w : Place K}, v.abs = w.abs → P v = P w)
    (hloc : ∀ v : Place K, ∃ t, ∀ x, v.abs (x-t) ≤ exp (d v) → P v x)
    (hae : ∀ᶠ v : Place K in cofinite, ∀ x, v.abs x ≤ 1 → P v x) :
    ∃ x ≠ 0, ∀ v, P v x := by
  classical
  let Q (v : Place K) (t : K) := ∀ x, v.abs (x-t) ≤ exp (d v) → P v x
  let choose0 (q : K → Prop) : K := if q 0 then 0 else Classical.epsilon q
  let b v := choose0 (Q v)
  have hb (v) : Q v (b v) := by
    dsimp only [b, choose0]
    split
    · assumption
    · exact Classical.epsilon_spec (hloc v)
  have hb0 : ∀ᶠ v in cofinite, b v = 0 := by
    filter_upwards [hae, d.cofinite] with v hv hzero
    apply ite_eq_left
    simpa [Q, hzero]
  have hb' {v w : Place K} (h : v.abs = w.abs) : b v = b w := by
    dsimp only [b, Q]
    rw [h, d.consistent h, hp h]
  have := placeAPI
  obtain ⟨x, hx, h⟩ := PlaceAPI.approx d hd b hb0 hb'
  exact ⟨x, hx, fun v => hb v x (h v)⟩

/-! ## Choosing local norms and witnesses -/

omit [NumberField K] in
public theorem row_sum (g : (ι → K) →ₗ[K] K) (x : ι → K) :
    g x = ∑ i, g (Pi.single i 1) * x i := by
  calc
    _ = g (∑ i, x i • Pi.single i 1) := by
      congr 1
      ext
      simp [Pi.single_apply]
    _ = _ := by simp [mul_comm]

omit [NumberField K] in
private theorem fin_nonarch (v : FinPlace K) :
    IsNonarchimedean (Place.fin v).abs := by
  intro x y
  simp only [Place.fin_abs, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

variable [Nonempty ι]

omit [NumberField K] in
private theorem row_bound (g : (ι → K) →ₗ[K] K)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (x : ι → K) (hx : ∀ i, v (x i) ≤ 1)
    {b : ℝ} (hg : ∀ i, v (g (Pi.single i 1)) ≤ b) :
    v (g x) ≤ b := by
  rw [row_sum]
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans ?_
  refine Finset.sup'_le _ _ fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) (hx i)).trans (hg i)

/-- Charge hypothesis on a nonzero graded piece.
It bounds adelic averages over independently varying inputs `x`
to the linear functional. -/
@[expose] public def Charge (W : Submodule K (ι → K))
    (l : (ι → K) →ₗ[K] K) (C : ℝ) : Prop :=
  (∃ x ∈ W, l x ≠ 0) ∧
  ∀ b : Divisor K, (∀ v : Place K, ∃ x ∈ W,
    (∀ i, v.abs (x i) ≤ 1) ∧ v.abs (l x) = exp (b v)) → b.deg ≤ C

private structure Peak (W : Submodule K (ι → K))
    (l : (ι → K) →ₗ[K] K) (v : AbsoluteValue K ℝ) where
  x : ι → K
  mem : x ∈ W
  bound : ∀ i, v (x i) ≤ 1
  row : (ι → K) →ₗ[K] K
  agree : ∀ y ∈ W, row y = l y
  entries : ∀ i, v (row (Pi.single i 1)) ≤ v (l x)

variable {W : Submodule K (ι → K)} {l : (ι → K) →ₗ[K] K} {C : ℝ}

omit [NumberField K] in
private theorem peak (v : AbsoluteValue K ℝ) : Nonempty (Peak W l v) := by
  obtain ⟨T, hT, hmem, heq⟩ := exists_retraction W v
  let L := l.comp T.toLin'
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : ι => v (L (Pi.single i 1))) Finset.univ_nonempty
  exact ⟨{
    x := T.mulVec (Pi.single i 1)
    mem := hmem _
    bound := fun j => by simpa using hT j i
    row := L
    agree := fun y hy => congrArg l (heq y hy)
    entries := fun j => hi j (Finset.mem_univ j)
  }⟩

omit [NumberField K] [Nonempty ι] in
private theorem Peak.pos {v : AbsoluteValue K ℝ} (a : Peak W l v)
    (hl : ∃ y ∈ W, l y ≠ 0) :
    0 < v (l a.x) := by
  by_contra! h
  have hz i : a.row (Pi.single i 1) = 0 := by
    by_contra he
    exact (v.pos he).not_ge ((a.entries i).trans h)
  obtain ⟨y, hy, hne⟩ := hl
  exact hne (by rw [← a.agree y hy, row_sum]; simp [hz])

private theorem peak_cofinite (hl : ∃ y ∈ W, l y ≠ 0) :
    ∀ᶠ v : Place K in cofinite, ∀ a : Peak W l v.abs, v.abs (l a.x) = 1 := by
  obtain ⟨y, hy, hne⟩ := hl
  have hna : ∀ᶠ v : Place K in cofinite, IsNonarchimedean v.abs :=
    (cofinite_place _).mpr (Eventually.of_forall fin_nonarch)
  filter_upwards [hna, cofinite_abs_eq_one hne,
    eventually_all.mpr (fun i => cofinite_abs_le_one (y i)),
    eventually_all.mpr (fun i => cofinite_abs_le_one (l (Pi.single i 1)))]
    with v hv hy' hy'' hl
  intro a
  apply le_antisymm (row_bound l _ hv _ a.bound hl)
  rw [← hy', ← a.agree y hy]
  exact row_bound a.row _ hv y hy'' a.entries

private theorem Charge.divisor (h : Charge W l C) :
    ∃ b : Divisor K, b.deg ≤ C ∧
    ∀ v : Place K, ∃ a : Peak W l v.abs, v.abs (l a.x) = exp (b v) := by
  let a (v : AbsoluteValue K ℝ) : Peak W l v := Classical.choice (peak v)
  let b : Divisor K := {
    val := fun v => log (v.abs (l (a v.abs).x))
    consistent := by intro _ _ e; rw [e]
    cofinite := by
      filter_upwards [peak_cofinite h.1] with v hv
      rw [hv, log_one]
    realized := fun v =>
      ⟨_, (exp_log ((a (Place.fin v).abs).pos h.1)).symm⟩
  }
  have hb v : v.abs (l (a v.abs).x) = exp (b v) :=
    (exp_log ((a v.abs).pos h.1)).symm
  exact ⟨b,
    h.2 b (fun v => ⟨_, (a v.abs).mem, (a v.abs).bound, hb v⟩),
    fun v => ⟨a v.abs, hb v⟩⟩

/-! ## Scaling a piece -/

private def cap : Place K → ℝ → ℝ
  | .arch _, B => B
  | .fin _, _ => 1

omit [NumberField K] in
private theorem cap_consistent {v w : Place K} (h : v.abs = w.abs) : cap v = cap w := by
  cases v <;> cases w
  · rfl
  · exact (Divisor.arch_fin_ne _ _ h).elim
  · exact (Divisor.arch_fin_ne _ _ h.symm).elim
  · rfl

private theorem exp_arch (v : Place K) (b : ℝ) :
    exp (Divisor.arch b v) = cap v (exp b) := by
  cases v <;> simp [cap]

private def Fit (g : (ι → K) →ₗ[K] K) (W : Submodule K (ι → K))
    (B : ℝ) (v : Place K) : Prop :=
  ∃ h : (ι → K) →ₗ[K] K, (∀ y ∈ W, h y = g y) ∧
    ∀ i, v.abs (h (Pi.single i 1)) ≤ cap v B

omit [Fintype ι] [Nonempty ι] in
private theorem scale_fits (v : Place K) (a : Peak W l v.abs) {b c : ℝ}
    (hb : v.abs (l a.x) = exp b) {r : K}
    (hr : v.abs r ≤ exp (Divisor.arch c v - b)) :
    Fit (r • l) W (exp c) v := by
  refine ⟨r • a.row, fun y hy => ?_, fun i => ?_⟩
  · simp [a.agree y hy]
  · rw [LinearMap.smul_apply, smul_eq_mul, map_mul]
    apply (mul_le_mul hr (a.entries i) (v.abs.nonneg _) (exp_pos _).le).trans
    rw [hb, ← exp_add, sub_add_cancel, exp_arch]

private theorem exact_place (d : Divisor K) (p : Nat.Primes)
    (hd : adelicCost K + log p.val ≤ d.deg) :
    ∃ r ≠ 0, d.Cost r ∧
      ∀ v : Place K, v.abs p.val < 1 → v.abs r = exp (d v) := by
  have hp0 : (p.val : K) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  let a := d + Divisor.prin (p.val : K) - Divisor.arch (log p.val)
  have ha : a ≤ d := by
    dsimp only [a]
    rw [← Divisor.bill_natCast, sub_le_iff_le_add]
    exact add_le_add le_rfl le_sup_left
  let P (v : Place K) (x : K) :=
    v.abs x ≤ exp (d v) ∧ (v.abs p.val < 1 → v.abs x = exp (d v))
  have hloc (v : Place K) : ∃ t, ∀ x, v.abs (x-t) ≤ exp (a v) → P v x := by
    by_cases hv : v.abs p.val < 1
    · have hlt : a v < d v := by
        dsimp only [a]
        rw [Divisor.sub_apply, Divisor.add_apply, Divisor.prin_apply,
          ← Divisor.bill_natCast]
        exact (sub_le_self _ (Divisor.bill_nonneg (p.val : K) v)).trans_lt
          (add_lt_of_neg_right _ (log_neg (v.abs.pos hp0) hv))
      have hf : ∃ q, v = Place.fin q := by
        cases v with
        | arch σ =>
          simp at hv
          exact (p.prop.ne_zero hv).elim
        | fin q => exact ⟨q, rfl⟩
      obtain ⟨q, hq⟩ := hf
      obtain ⟨t, ht⟩ : ∃ t, v.abs t = exp (d v) := by rw [hq]; exact d.realized q
      have hn : IsNonarchimedean v.abs := by rw [hq]; exact fin_nonarch q
      refine ⟨t, fun x hx => ?_⟩
      have hs : v.abs (x-t) < v.abs t := ht.symm ▸ hx.trans_lt (exp_lt_exp.mpr hlt)
      have h : v.abs x = exp (d v) := by
        rw [← sub_add_cancel x t, hn.add_eq_max_of_ne (by simp) hs.ne, max_eq_right hs.le, ht]
      exact ⟨h.le, fun _ => h⟩
    · refine ⟨0, fun x hx => ?_⟩
      rw [sub_zero] at hx
      exact ⟨hx.trans (exp_le_exp.mpr (ha v)), fun h => (hv h).elim⟩
  suffices ∃ x ≠ 0, ∀ v, P v x by
    obtain ⟨x, hx, h⟩ := this
    exact ⟨x, hx, fun v => (h v).1, fun v => (h v).2⟩
  refine approx_pred a ?_ P ?_ hloc ?_
  · simpa [a, le_sub_iff_add_le] using hd
  · intro v w e
    funext x
    dsimp only [P]
    rw [e, d.consistent e]
  · filter_upwards [d.cofinite, cofinite_abs_eq_one hp0] with v hd hp
    simp [P, hd, hp]

private theorem Charge.scale (h : Charge W l C) (p : Nat.Primes)
    {A : ℝ} (hA : adelicCost K + log p.val + C ≤ A) :
    ∃ c : K, c ≠ 0 ∧
      (∀ v, Fit (c • l) W (exp A) v) ∧
      ∀ v : FinEmb K p, ∃ x ∈ W, (∀ i, ‖v (x i)‖ ≤ 1) ∧ ‖v (c * l x)‖ = 1 := by
  obtain ⟨b, hb, hpeak⟩ := h.divisor
  let d := Divisor.arch A - b
  have hd : adelicCost K + log p.val ≤ d.deg := by
    dsimp only [d]
    rw [Divisor.deg_sub, Divisor.deg_arch, le_sub_iff_add_le]
    exact (add_le_add le_rfl hb).trans hA
  obtain ⟨c, hc, hcost, hexact⟩ := exact_place d p hd
  refine ⟨c, hc, fun v => ?_, fun e => ?_⟩
  · obtain ⟨a, ha⟩ := hpeak v
    exact scale_fits v a ha (by simpa only [d, Divisor.sub_apply] using hcost v)
  · let v := Place.fin (K := K) ⟨p, e⟩
    obtain ⟨a, ha⟩ := hpeak v
    refine ⟨a.x, a.mem, a.bound, ?_⟩
    change v.abs (c * l a.x) = 1
    rw [map_mul, hexact v, ha, ← exp_add]
    · simp [d, v]
    · dsimp only [v]
      rw [Place.fin_abs, map_natCast, cp_norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)

/-! ## One correction step -/

omit [Fintype ι] [Nonempty ι] [NumberField K] in
private theorem Fit.add {g g' : (ι → K) →ₗ[K] K} {B B' : ℝ} {v : Place K}
    (hg : Fit g W B v) (hg' : Fit g' W B' v) : Fit (g+g') W (B+B') v := by
  obtain ⟨h, he, hb⟩ := hg
  obtain ⟨h', he', hb'⟩ := hg'
  refine ⟨h+h', fun y hy => by simp [he y hy, he' y hy], fun i => ?_⟩
  rw [LinearMap.add_apply]
  cases v with
  | arch σ => exact (map_add_le_add _ _ _).trans (add_le_add (hb i) (hb' i))
  | fin v => exact (fin_nonarch v _ _).trans (max_le (hb i) (hb' i))

omit [Fintype ι] [Nonempty ι] [NumberField K] in
private theorem exists_center (hl : ∃ y ∈ W, l y ≠ 0)
    {g : (ι → K) →ₗ[K] K} {B : ℝ} {v : Place K}
    (hg : Fit g (W ⊓ l.ker) B v) :
    ∃ t : K, Fit (g+t • l) W B v := by
  obtain ⟨y, hy, hl⟩ := hl
  let z := (l y)⁻¹ • y
  have hz : l z = 1 := by simp [z, hl]
  obtain ⟨h, he, hb⟩ := hg
  refine ⟨h z - g z, h, fun x hx => ?_, hb⟩
  have hx' : x - l x • z ∈ W ⊓ l.ker :=
    ⟨W.sub_mem hx (W.smul_mem _ (W.smul_mem _ hy)), by simp [hz]⟩
  specialize he _ hx'
  simp only [map_sub, map_smul, smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply] at he ⊢
  linear_combination he

private theorem Charge.correct (h : Charge W l C)
    {A : ℝ} (hA : adelicCost K + C ≤ A)
    {g : (ι → K) →ₗ[K] K} {B : ℝ}
    (hg : ∀ v, Fit g (W ⊓ l.ker) B v) :
    ∃ c : K, ∀ v, Fit (g+c • l) W (B+exp A) v := by
  obtain ⟨b, hb, hpeak⟩ := h.divisor
  let d := Divisor.arch A - b
  have hd : adelicCost K ≤ d.deg := by
    dsimp only [d]
    rw [Divisor.deg_sub, Divisor.deg_arch, le_sub_iff_add_le]
    exact (add_le_add le_rfl hb).trans hA
  let P v (c : K) := Fit (g+c • l) W (B+exp A) v
  suffices ∃ c ≠ 0, ∀ v, P v c by
    obtain ⟨c, _, hc⟩ := this
    exact ⟨c, hc⟩
  refine approx_pred d hd P ?_ ?_ ?_
  · intro v w e
    dsimp only [P, Fit]
    rw [e, cap_consistent e]
  · intro v
    obtain ⟨a, ha⟩ := hpeak v
    obtain ⟨t, ht⟩ := exists_center h.1 (hg v)
    refine ⟨t, fun c hc => ?_⟩
    have hr : Fit ((c-t) • l) W (exp A) v :=
      scale_fits v a ha (by simpa only [d, Divisor.sub_apply] using hc)
    have hadd := ht.add hr
    rw [add_assoc, ← add_smul, add_sub_cancel] at hadd
    exact hadd
  · have hfin : ∀ᶠ v : Place K in cofinite, ∃ w, v = Place.fin w :=
      (cofinite_place _).mpr (Eventually.of_forall fun v => ⟨v, rfl⟩)
    filter_upwards [hfin,
      eventually_all.mpr (fun i => cofinite_abs_le_one (g (Pi.single i 1))),
      eventually_all.mpr (fun i => cofinite_abs_le_one (l (Pi.single i 1)))]
      with v hfin hg0 hl0
    obtain ⟨w, rfl⟩ := hfin
    intro c hc
    refine ⟨_, fun _ _ => rfl, fun i => ?_⟩
    rw [LinearMap.add_apply]
    refine (fin_nonarch w _ _).trans (max_le (hg0 i) ?_)
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left ((Place.fin w).abs.nonneg _) hc).trans (hl0 i)

/-! ## Row theorem -/

private theorem correct_many {n : ℕ}
    (F : ℕ → Submodule K (ι → K)) (l : Fin n → (ι → K) →ₗ[K] K)
    (c : Fin n → ℝ) (A : ℝ)
    (hF : ∀ i : Fin n, F (i.val + 1) = F i.val ⊓ (l i).ker)
    (h : ∀ i, Charge (F i.val) (l i) (c i))
    (j : ℕ) (hj : j ≤ n)
    (hA : ∀ i, i.val < j → adelicCost K + c i ≤ A)
    (g : (ι → K) →ₗ[K] K) (B : ℝ) (hg : ∀ v, Fit g (F j) B v) :
    ∃ f : (ι → K) →ₗ[K] K,
      (∀ y ∈ F j, f y = g y) ∧
      ∀ v, Fit f (F 0) (B + j * exp A) v := by
  induction j generalizing g B with
  | zero => exact ⟨g, fun _ _ => rfl, by simpa⟩
  | succ j ih =>
    let i : Fin n := ⟨j, hj⟩
    have hstep : F (j+1) = F j ⊓ (l i).ker := hF i
    rw [hstep] at hg
    obtain ⟨z, hz⟩ := (h i).correct (hA i (Nat.lt_succ_self j)) hg
    obtain ⟨f, he, hf⟩ := ih (by omega)
      (fun _ hk => hA _ (Nat.lt_succ_of_lt hk)) _ _ hz
    refine ⟨f, ?_, ?_⟩
    · intro y hy
      rw [hstep] at hy
      have hy' : l i y = 0 := hy.2
      rw [he y hy.1, LinearMap.add_apply, LinearMap.smul_apply,
        hy', smul_zero, add_zero]
    · rw [show B + (j+1:ℕ)*exp A = B + exp A + j*exp A by push_cast; ring]
      exact hf

private theorem one_row {n : ℕ}
    (F : ℕ → Submodule K (ι → K)) (l : Fin n → (ι → K) →ₗ[K] K)
    (c : Fin n → ℝ)
    (hF : ∀ i : Fin n, F (i.val + 1) = F i.val ⊓ (l i).ker)
    (h0 : F 0 = ⊤)
    (h : ∀ i, Charge (F i.val) (l i) (c i))
    (p : Nat.Primes) (j : Fin n) (A : ℝ)
    (hA : ∀ i ≤ j, adelicCost K + log p.val + c i ≤ A) :
    ∃ g : (ι → K) →ₗ[K] K,
      (∀ v, ∀ i, v.abs (g (Pi.single i 1)) ≤ cap v ((j.val+1 : ℝ) * exp A)) ∧
      (∀ x ∈ F j.val, g x = 0 ↔ l j x = 0) ∧
      ∀ v : FinEmb K p, ∃ x ∈ F j.val, (∀ i, ‖v (x i)‖ ≤ 1) ∧ ‖v (g x)‖ = 1 := by
  obtain ⟨z, hz, hfit, hprim⟩ := (h j).scale p (hA j le_rfl)
  have hA' (i) (hi : i.val < j.val) : adelicCost K + c i ≤ A := by
    have hp : 0 ≤ log p.val := log_nonneg (by exact_mod_cast p.prop.one_lt.le)
    exact (add_le_add (le_add_of_nonneg_right hp) le_rfl).trans
      (hA i (Fin.le_iff_val_le_val.mpr hi.le))
  obtain ⟨g, he, hfit⟩ := correct_many F l c A hF h j.val j.isLt.le hA' _ _ hfit
  refine ⟨g, ?_, ?_, ?_⟩
  · intro v i
    rw [h0] at hfit
    obtain ⟨g', he', hb⟩ := hfit v
    rw [← he' _ Submodule.mem_top,
      show ((j.val+1 : ℝ) * exp A) = exp A + j.val * exp A by ring]
    exact hb i
  · intro x hx
    simp [he x hx, hz]
  · intro v
    obtain ⟨x, hx, hb, hx'⟩ := hprim v
    exact ⟨x, hx, hb, by rw [he x hx]; exact hx'⟩

omit [NumberField K] [Nonempty ι] in
private theorem det_le {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {M : Matrix ι ι K} (hM : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans ?_
  refine Finset.sup'_le _ _ fun σ _ => ?_
  rw [map_mul, map_prod]
  have h : v (↑(σ.sign : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]
  rw [h, one_mul]
  exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun _ _ => hM _ _

omit [NumberField K] in
private theorem det_unit {n : ℕ} {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {M : Matrix (Fin n) (Fin n) K}
    (hM : ∀ i j, v (M i j) ≤ 1)
    (hp : ∀ j, ∃ x, (∀ i, v (x i) ≤ 1) ∧ v (M.mulVec x j) = 1 ∧
      ∀ i < j, M.mulVec x i = 0) :
    v M.det = 1 := by
  choose x hx he hz using hp
  let N : Matrix (Fin n) (Fin n) K := .of fun i j => x j i
  have htri : (M*N).BlockTriangular OrderDual.toDual := fun i j => hz j i
  have h : v (M*N).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri, map_prod]
    exact Finset.prod_eq_one fun i _ => he i
  refine le_antisymm (det_le hv hM) ?_
  rw [← h, Matrix.det_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (det_le hv fun i j => hx j i)

/-- Adelic flag patching.

The charge bounds `c i` are for individual graded pieces.
Roughly a running maximum plus a constant suffices for `A i`,
the entry bound (apart from a linear factor) at row i.

The output matrix is integral, invertible integrally over p,
and adapted to the whole flag. -/
public theorem matrix {n : ℕ} [NeZero n] (p : Nat.Primes)
    (F : ℕ → Submodule K (Fin n → K))
    (l : Fin n → (Fin n → K) →ₗ[K] K) (c A : Fin n → ℝ)
    (hF : ∀ i : Fin n, F (i.val + 1) = F i.val ⊓ (l i).ker)
    (h0 : F 0 = ⊤)
    (h : ∀ i, Charge (F i.val) (l i) (c i))
    (hA : ∀ j, ∀ i ≤ j, adelicCost K + log p.val + c i ≤ A j) :
    ∃ M : Matrix (Fin n) (Fin n) K,
      (∀ (q : Nat.Primes) (v : FinEmb K q) i j, ‖v (M i j)‖ ≤ 1) ∧
      (∀ (v : Arch K) i j, ‖v (M i j)‖ ≤ (i.val+1 : ℝ) * exp (A i)) ∧
      (∀ v : FinEmb K p, ‖v M.det‖ = 1) ∧
      ∀ k ≤ n, ∀ x, x ∈ F k ↔ ∀ i : Fin n, i.val < k → M.mulVec x i = 0 := by
  choose g hb he hp using fun j => one_row F l c hF h0 h p j (A j) (hA j)
  let M : Matrix (Fin n) (Fin n) K := .of fun i j => g i (Pi.single j 1)
  have mv x i : M.mulVec x i = g i x := (row_sum (g i) x).symm
  have flag (k) (hk : k ≤ n) (x) :
      x ∈ F k ↔ ∀ i : Fin n, i.val < k → M.mulVec x i = 0 := by
    simp only [mv]
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      let i : Fin n := ⟨k, hk⟩
      specialize ih (by omega)
      rw [show F (k+1) = _ from hF i]
      constructor
      · rintro ⟨hx, hxi⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt|heq
        · exact ih.mp hx j hlt
        · have : j = i := Fin.ext heq
          exact this.symm ▸ (he i x hx).mpr hxi
      · intro hx
        have hx' : x ∈ F k := ih.mpr fun j hj => hx j (Nat.lt_succ_of_lt hj)
        exact ⟨hx', (he i x hx').mp (hx i (Nat.lt_succ_self _))⟩
  refine ⟨M, fun q v i j => hb i (.fin ⟨q, v⟩) j,
    fun v i j => hb i (.arch v) j, ?_, flag⟩
  intro v
  refine det_unit (M := M) (fin_nonarch ⟨p, v⟩) (fun i j => hb i _ j) ?_
  intro j
  obtain ⟨x, hx, hb, he⟩ := hp j v
  exact ⟨x, hb, by rw [mv]; exact he,
    fun i hi => (flag j.val j.isLt.le x).mp hx i hi⟩

end OAI.NumberTheory.BSD.AG.Jet.Patch
