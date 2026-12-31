module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.Expand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Exact calculus on translated lattices

Supporting lemmas for the algebra, plus the crude Schur bound with order loss
used in its proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance

open Torus Gauge
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

/-! ## Raw identities -/

lemma hat_smul (c : ℂ) (a : Symb d) (ξ : X d) (k : Z d) :
    hat (c • a) ξ k = c * hat a ξ k :=
  congrFun (fc_const_mul c (fun x => a (x, ξ))) k

lemma hat_star (a : Symb d) (ξ : X d) (k : Z d) :
    hat (fun z => conj (a z)) ξ k = conj (hat a ξ (-k)) :=
  congrFun (fc_conj (fun x => a (x, ξ))) k

lemma hat_freq (f : X d → ℂ) (ξ : X d) (k : Z d) :
    hat (fun z => f z.2) ξ k = if k = 0 then f ξ else 0 := by
  simp only [hat, fc_const, Pi.single_apply]

lemma comp_freq_left (τ : ℝ) (a : Symb d) (f : X d → ℂ) (z : X d × X d) :
    comp τ (fun z => f z.2) a z = ∑' k, f (z.2 + (1 - τ) • lat k) * mode k a z := by
  have hi : Function.Injective (fun k : Z d => ((0 : Z d), k)) :=
    fun _ _ h => congrArg Prod.snd h
  rw [comp, ← hi.tsum_eq]
  · refine tsum_congr fun k => ?_
    simp [hat_freq, lat_zero, mode, mul_left_comm]
  · rintro ⟨k, l⟩ h
    by_cases hk : k = 0
    · exact ⟨l, by simp [hk]⟩
    · simp [hat_freq, hk] at h

lemma comp_freq_right (τ : ℝ) (a : Symb d) (f : X d → ℂ) (z : X d × X d) :
    comp τ a (fun z => f z.2) z = ∑' k, f (z.2 + -τ • lat k) * mode k a z := by
  have hi : Function.Injective (fun k : Z d => (k, (0 : Z d))) :=
    fun _ _ h => congrArg Prod.fst h
  rw [comp, ← hi.tsum_eq]
  · refine tsum_congr fun k => ?_
    simp [hat_freq, lat_zero, mode, mul_assoc, mul_comm, mul_left_comm]
  · rintro ⟨k, l⟩ h
    by_cases hl : l = 0
    · exact ⟨k, by simp [hl]⟩
    · simp [hat_freq, hl] at h

lemma mode_zero (a : Symb d) (ξ : X d) (k : Z d) :
    mode k a (0, ξ) = hat a ξ k := by simp [mode, wave_zero]

variable {P : Plan d} {m n : ℝ} {s t : ℋ ℝ} {a b : ℋ (Symb d)}

/-! ## Partial Fourier transform of the products -/

open Shift Plan

lemma sum_rebase (ha : P.S m s a) (τ : ℝ) :
    Ev (∀ z, HasSum (fun k => wave (lat k) z.1 * hat a (z.2 + τ • lat k) k)
      (rebase τ a z)) := by
  evt [((diag τ).regular ha S.one (Ev.all Shift.one_mem)).1] with h
  have hi : Function.Injective (fun k : Z d => (k, (0 : Z d))) :=
    fun _ _ h => congrArg Prod.fst h
  intro z
  apply Summable.hasSum
  exact ((h.summable (Set.mem_univ z)).comp_injective hi).congr (diag_term τ a z)

lemma fc_eq_sum {u : D d} {f : X d → ℂ}
    (h : ∀ x, HasSum (fun k => wave (lat k) x * u k) (f x)) :
    fc f = u := by
  rw [show f = syn u from funext fun x => (h x).tsum_eq.symm]
  exact fc_syn (by simpa only [wave_zero, one_mul] using (h 0).summable)

lemma hat_eq_sum {a : Symb d} {ξ : X d} {u : D d}
    (h : ∀ x, HasSum (fun k => wave (lat k) x * u k) (a (x, ξ))) (k : Z d) :
    hat a ξ k = u k :=
  congrFun (fc_eq_sum h) k

lemma hat_rebase (ha : P.S m s a) (τ : ℝ) :
    Ev (∀ ξ k, hat (rebase τ a) ξ k = hat a (ξ + τ • lat k) k) := by
  evt [sum_rebase ha τ] with h
  exact fun ξ k => hat_eq_sum (u := fun k => hat a (ξ + τ • lat k) k)
    (fun x => h (x, ξ)) k

lemma sum_comp (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) :
    Ev (∀ z, HasSum (fun p : Z d × Z d =>
      wave (lat (p.1 + p.2)) z.1 *
      (hat a (z.2 + (1 - τ) • lat p.2) p.1 * hat b (z.2 + -τ • lat p.1) p.2))
      (comp τ a b z)) := by
  evt [((cross τ).regular ha hb (Ev.all Shift.one_mem)).1] with h
  intro z
  exact ((h.summable (Set.mem_univ z)).congr (cross_term τ a b z)).hasSum

/-- Rearrange double series by total mode, then identify the Fourier coefficients. -/
private lemma hat_pair_sum {u : Z d → Z d → ℂ} {a : Symb d} {ξ : X d}
    (h : ∀ x, HasSum (fun p : Z d × Z d => wave (lat (p.1 + p.2)) x * u p.1 p.2) (a (x, ξ)))
    (k : Z d) :
    HasSum (fun l => u (k - l) l) (hat a ξ k) := by
  let e : (Z d × Z d) ≃ (Z d × Z d) :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := by intro; simp
      right_inv := by intro; simp }
  have hp (x) : HasSum (fun p : Z d × Z d => wave (lat p.1) x * u (p.1 - p.2) p.2)
      (a (x, ξ)) := by
    simpa [e, Function.comp_def] using e.hasSum_iff.mpr (h x)
  have hs (k : Z d) : Summable (fun l => u (k - l) l) := by
    simpa [wave_zero] using (hp 0).summable.prod_factor k
  have hf (x) : HasSum (fun k => wave (lat k) x * ∑' l, u (k - l) l) (a (x, ξ)) :=
    (hp x).prod_fiberwise (fun k => (hs k).hasSum.mul_left (wave (lat k) x))
  rw [hat_eq_sum hf]
  exact (hs k).hasSum

lemma hat_comp (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) :
    Ev (∀ ξ k, HasSum (fun l =>
      hat a (ξ + (1 - τ) • lat l) (k - l) * hat b (ξ - τ • lat (k - l)) l)
        (hat (comp τ a b) ξ k)) := by
  evt [sum_comp ha hb τ] with h
  simp only [neg_smul, ← sub_eq_add_neg] at h
  exact fun ξ k => hat_pair_sum
    (u := fun j l => hat a (ξ + (1 - τ) • lat l) j * hat b (ξ - τ • lat j) l)
    (fun x => h (x, ξ)) k

/-! ## Lattice representation -/

open HScale

/-- Like the kernel, but both input and output frequency shifted by the same
vector `ξ`. -/
def latK (τ : ℝ) (a : Symb d) (ξ : X d) (k l : Z d) : ℂ :=
  hat a (ξ + lat l + τ • lat (k - l)) (k - l)

lemma lat_zero_eq (τ : ℝ) (a : Symb d) : latK τ a 0 = kernel τ a := by
  funext k l
  rw [latK, kernel, zero_add]

lemma lat_rebase (ha : P.S m s a) (τ σ : ℝ) :
    Ev (latK σ (rebase (τ - σ) a) = latK τ a) := by
  evt [hat_rebase ha (τ - σ)] with h
  funext ξ k l
  rw [latK, latK, h, add_assoc, ← add_smul, add_sub_cancel]

lemma lat_comp (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) :
    Ev (∀ ξ k l, HasSum (fun j => latK τ a ξ k j * latK τ b ξ j l)
      (latK τ (comp τ a b) ξ k l)) := by
  evt [hat_comp ha hb τ] with h
  intro ξ k l
  refine ((Equiv.subRight l).hasSum_iff.mpr (h _ _)).congr_fun (fun j => ?_)
  simp only [latK, Function.comp_apply, Equiv.subRight_apply, sub_sub_sub_cancel_right]
  rw [show ξ + lat l + τ • lat (k - l) + (1 - τ) • lat (j - l) =
      ξ + lat j + τ • lat (k - j) by
        simp only [lat_sub, sub_smul, one_smul, smul_sub]; abel,
    show ξ + lat l + τ • lat (k - l) - τ • lat (k - j) =
      ξ + lat l + τ • lat (j - l) by
        simp only [lat_sub, smul_sub]; abel]

lemma lat_mm (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) :
    Ev (∀ ξ, latK τ (comp τ a b) ξ = mm (latK τ a ξ) (latK τ b ξ)) :=
  (lat_comp ha hb τ).mono fun h ξ => funext fun k => funext fun l => (h ξ k l).tsum_eq.symm

/-- All spatial Fourier coefficients at all frequencies are determined by the
shifted kernels, hence also the symbol. -/
lemma lat_ext (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ)
    (h : Ev (latK τ a = latK τ b)) : Ev (a = b) := by
  evt [hasSum_mode ha, hasSum_mode hb, h] with ha hb h
  funext z
  refine (ha z).unique ((hb z).congr_fun (fun k => ?_))
  have e := congrArg (fun f => f (z.2 - τ • lat k) k 0) h
  rw [mode, mode]
  congr 1
  simpa [latK, lat_zero] using e

/-! ## Crude operator bound on the shifted lattice -/

/-- Loss for the Schur argument. -/
def toll (d : ℕ) : ℝ := d + 1

lemma toll_pos (d : ℕ) : 0 < toll d := by unfold toll; positivity

/-- Summable off-diagonal decay used to estimate the matrix between Sobolev
levels `p` and `q`. -/
lemma lat_bound {ξ : ℋ (X d)} {k l : ℋ (Z d)} {τ p q : ℝ}
    (ha : Fiber P m s a (ξ + lat l + τ • lat (k - l)))
    (hp : p = q + m + toll d) :
    P.g.Dom (latK τ a ξ k l)
      (s * P.L (ξ + lat l) ^ p * P.L (ξ + lat k) ^ (-q) * wt (k - l) ^ (-toll d)) := by
  have h (c : ℝ) : P.g.Dom (c • lat (k - l)) (wt (k - l)) := by
    have g : P.g.Dom (lat (k - l)) (wt (k - l)) :=
      Dom.of_le (Ev.all ((norm_le_brR _ _).trans (le_abs_self _)))
    simpa using (Dom.const c).smul g
  refine ha.hat_shift ((h (-τ)).congr ?_) ((h (1 - τ)).congr ?_) (toll_pos d).le (by linarith)
  · exact Ev.all (by intro; rw [neg_smul]; abel)
  · exact Ev.all (by intro; rw [sub_smul, one_smul, lat_sub]; abel)

lemma conv_bound {G : Gauge} {w : ℋ (Z d → ℝ)} (hw : Ev (∀ i, 1 ≤ w i))
    {p q : ℝ} {A : ℋ (Z d → Z d → ℂ)}
    (h : ∀ k l : ℋ (Z d), G.Dom (A k l)
      (s * w l ^ p * w k ^ (-q) * wt (k - l) ^ (-toll d))) :
    ∃ C : ℋ ℝ, G.Dom C s ∧ Ev (MatOp w p w q A C) := by
  let g (i : Z d) := wt i ^ (-toll d)
  have hg (i) : 0 ≤ g i := Real.rpow_nonneg (wt_pos i).le _
  have hs : Summable g := summable_wt (by unfold toll; linarith)
  have hd (k l : ℋ (Z d)) : G.Dom (w k ^ q * ‖A k l‖) (s * g (k - l) * w l ^ p) := by
    refine (Dom.refl.mul_real (h k l).norm).trans ?_
    unfold g
    dominance only [hw.mono fun h => h k]
  obtain ⟨c, hc, hb⟩ := Dom.uniform (x := fun t : Z d × Z d => w t.1 ^ q * ‖A t.1 t.2‖)
    (a := fun t => s * g (t.1 - t.2) * w t.2 ^ p)
    (p := fun _ => True) (fun t _ => hd t.1 t.2)
  refine ⟨c * |s| * ∑' i, g i, ?_, ?_⟩
  · have h : G.Dom (|s|) s := Dom.of_le (Ev.all (by intro; simp))
    simpa using (hc.mul_real h).mul_real (Dom.const (∑' i, g i))
  evt [hb, hw]
  have hc := zero_le_one.trans hb.1
  refine matOp_conv hw hw (fun i => c * |s| * g i) (fun k l => ?_) (fun R => ?_)
  · have hl := zero_lt_one.trans_le (hw l)
    refine (le_abs_self _).trans ((hb.2 (k, l) trivial).trans_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hg _), abs_of_pos (Real.rpow_pos_of_pos hl _)]
    simp only [mul_assoc]
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum R (fun i _ => hg i)) (by positivity)

def latWt (P : Plan d) [Cur] (ξ : X d) (k : Z d) : ℝ :=
  P.L (ξ + lat k)

lemma lat_mat (ha : P.S m s a) (τ : ℝ) (ξ : ℋ (X d)) (q : ℝ) :
    ∃ C : ℋ ℝ, P.g.Dom C s ∧ Ev (MatOp (latWt P ξ) (q + m + toll d)
      (latWt P ξ) q (latK τ a ξ) C) :=
  conv_bound (Ev.forall_iff.mpr fun _ => P.one_le_L _)
    (fun _ _ => lat_bound (fiber ha _) rfl)

/-- Associativity via the shifted kernels, where the weighted matrix bounds justify
associativity of matrix product (`mm_assoc`). -/
lemma assoc_comp (ha : P.S m s a) (hb : P.S n t b)
    {p : ℝ} {u : ℋ ℝ} {c : ℋ (Symb d)} (hc : P.S p u c) (τ : ℝ) :
    Ev (comp τ (comp τ a b) c = comp τ a (comp τ b c)) := by
  refine lat_ext ((ha.comp hb τ).comp hc τ) (ha.comp (hb.comp hc τ) τ) τ ?_
  simp_rw [funext_iff (α := X d)]
  refine Ev.forall_iff.mpr fun ξ => ?_
  obtain ⟨_, _, h₁⟩ := lat_mat ha τ ξ 0
  obtain ⟨_, _, h₂⟩ := lat_mat hb τ ξ (0 + m + toll d)
  obtain ⟨_, _, h₃⟩ := lat_mat hc τ ξ (0 + m + toll d + n + toll d)
  evt [lat_mm (ha.comp hb τ) hc τ, lat_mm ha (hb.comp hc τ) τ, lat_mm ha hb τ,
    lat_mm hb hc τ, h₁, h₂, h₃] with e f g h h₁ h₂ h₃
  rw [e, f, g, h]
  exact h₁.mm_assoc h₂ h₃

/-! ## Linearity helpers -/

lemma fiber_int (ha : P.S m s a) :
    Ev (∀ ξ, MeasureTheory.Integrable (fun x => a (x, ξ)) (μ d)) := by
  evt [ha.diff le_top] with h
  exact fun ξ => integrable_μ (h.continuous.comp (continuous_id.prodMk continuous_const))

lemma hat_add (ha : P.S m s a) (hb : P.S n t b) :
    Ev (∀ ξ k, hat (a + b) ξ k = hat a ξ k + hat b ξ k) := by
  evt [fiber_int ha, fiber_int hb] with ha hb
  exact fun ξ k => congrFun (fc_add (ha ξ) (hb ξ)) k

lemma linear_sum {F : Type} [AddCommGroup F] (L : ℋ (Symb d → F))
    (h : ∀ {a b : ℋ (Symb d)}, P.S m s a → P.S m s b →
      Ev (L (a + b) = L a + L b))
    {ι : Type} [Fintype ι] {a : ℋ (ι → Symb d)} (ha : ∀ i, P.S m s (a i)) :
    Ev (L (∑ i, a i) = ∑ i, L (a i)) := by
  classical
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty =>
    evt [h S.zero S.zero] with h
    simpa using h.symm
  | @insert i u hi ih =>
    evt [h (ha i) (S.sum (u := u) (fun j _ => ha j)), ih] with h ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h, ih]

/-! ## Matrix identities -/

variable {ι κ ν : Type}

lemma entry_comp [Fintype κ] (τ : ℝ) (a : MS d ι κ) (b : MS d κ ν) (i k) :
    entry (compM τ a b) i k = ∑ j, comp τ (entry a i j) (entry b j k) := by
  funext z
  rw [Finset.sum_apply]
  rfl

lemma entry_rebase (τ : ℝ) (a : MS d ι κ) (i j) :
    entry (rebaseM τ a) i j = rebase τ (entry a i j) := rfl

lemma diag_eq [DecidableEq ι] (g : X d → ℂ) (i j : ι) :
    entry (fun z => g z.2 • (1 : Matrix ι ι ℂ)) i j =
      fun z => if i = j then g z.2 else 0 := by
  funext z
  simp [entry, Matrix.one_apply]

lemma diag_comp [Fintype ι] [DecidableEq ι] (τ : ℝ) (g : X d → ℂ)
    (a : MS d ι κ) (i j) :
    entry (compM τ (fun z => g z.2 • 1) a) i j =
      comp τ (fun z => g z.2) (entry a i j) := by
  rw [entry_comp, Finset.sum_eq_single i]
  · simp [diag_eq]
  · intro k _ hk
    rw [diag_eq]
    simp only [ite_eq_right (Ne.symm hk)]
    funext z
    simp [comp_freq_left τ _ (fun _ => 0)]
  · simp

lemma comp_diag [Fintype κ] [DecidableEq κ] (τ : ℝ) (g : X d → ℂ)
    (a : MS d ι κ) (i j) :
    entry (compM τ a (fun z => g z.2 • 1)) i j =
      comp τ (entry a i j) (fun z => g z.2) := by
  rw [entry_comp, Finset.sum_eq_single j]
  · simp [diag_eq]
  · intro k _ hk
    rw [diag_eq]
    simp only [ite_eq_right hk]
    funext z
    simp [comp_freq_right τ _ (fun _ => 0)]
  · simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl
