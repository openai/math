module

public import OAI.NumberTheory.BSD.C04.Ambient.Basic
public import OAI.NumberTheory.BSD.C05.Flags.Scut
import OAI.NumberTheory.BSD.C14.Cost.Spread
import OAI.NumberTheory.BSD.C04.Additivity.Regular
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrated flag cost on bounded tests

Subadditivity by Lipschitz regularization.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Set Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C04.Ambient

variable {V : Type*} (A : Ambient V)

lemma ht_inf_le (x y : A.L) : A.ht (x ⊓ y) ≤ A.ht x + A.ht y :=
  le_trans (le_add_of_nonneg_right (A.ht_nonneg _)) (A.ht_submod x y)

lemma ht_sup_le (x y : A.L) : A.ht (x ⊔ y) ≤ A.ht x + A.ht y :=
  le_trans (le_add_of_nonneg_left (A.ht_nonneg _)) (A.ht_submod x y)

lemma ht_iSup_le_coe {ι : Type*} [Fintype ι] {f : ι → A.L} {c : ι → ℝ}
    (h : ∀ i, A.ht (f i) ≤ ↑(c i)) :
    A.ht (⨆ i, f i) ≤ ↑(∑ i, c i) := by
  classical
  suffices ∀ s : Finset ι, A.ht (s.sup f) ≤ ↑(∑ i ∈ s, c i) from
    (by simpa [Finset.sup_eq_iSup] using this Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty => simp [A.ht_bot]
  | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi, WithTop.coe_add]
      exact (A.ht_sup_le ..).trans (add_le_add (h i) ih)

/-- Real evaluation; zero at infinity. -/
def charge (x : A.L) : ℝ := (A.ht x).untopD 0

lemma charge_bot : A.charge ⊥ = 0 := by simp [charge, A.ht_bot]
lemma charge_top : A.charge ⊤ = 0 := by simp [charge, A.ht_top]

lemma charge_nonneg (x : A.L) : 0 ≤ A.charge x := by
  have h := A.ht_nonneg x
  revert h
  unfold charge
  cases A.ht x with
  | top => intro; exact le_rfl
  | coe r => simp

lemma charge_coe {x : A.L} (h : A.ht x < ⊤) : ↑(A.charge x) = A.ht x := by
  unfold charge
  revert h
  cases A.ht x <;> simp

/-- Integrated flag cost. Used only on `BoundedFlag`. -/
def fee (x : F A.L) : ℝ :=
  ∫ t, A.charge (scut x t)

/-- Capped scores, levels of uniformly bounded cost. -/
structure BoundedFlag (x : F A.L) : Prop where
  capped : Capped x
  bound : ∃ r : ℝ, ∀ t, A.ht (scut x t) ≤ ↑r

lemma boundedFlag_anchor (ε : ℝ) : A.BoundedFlag (anchor ε) where
  capped := capped_anchor _
  bound := by
    refine ⟨0, fun t ↦ ?_⟩
    rw [scut_anchor]
    split <;> simp [A.ht_bot, A.ht_top]

lemma fee_anchor (ε : ℝ) : A.fee (anchor ε) = 0 := by
  have q (t : ℝ) : A.charge (scut (anchor ε : F A.L) t) = 0 := by
    rw [scut_anchor]
    split
    · exact A.charge_top
    · exact A.charge_bot
  simp [fee, q]

lemma fee_shift (x : F A.L) (s : ℝ) : A.fee (shift x s) = A.fee x := by
  simp_rw [fee, scut_shift]
  exact integral_sub_right_eq_self (fun t ↦ A.charge (scut x t)) s

variable {x : F A.L} {a b t : ℝ}

private lemma below (hx : anchor a ≤ x) (ht : t < a) :
    A.charge (scut x t) = 0 := by
  have h := scut_mono hx t
  rw [scut_anchor, ite_eq_left ht] at h
  rw [top_unique h]
  exact A.charge_top

private lemma outside (hx : InCap a b x) (ht : t ∉ Icc a b) :
    A.charge (scut x t) = 0 := by
  rcases lt_or_ge t a with h | h
  · exact below _ hx.1 h
  have g := scut_mono hx.2 t
  rw [scut_anchor, ite_eq_right (fun h' ↦ ht ⟨h, h'.le⟩)] at g
  rw [bot_unique g]
  exact A.charge_bot

lemma fee_eq_Ioi (hx : 0 ≤ x) :
    A.fee x = ∫ t in Ioi (0:ℝ), A.charge (scut x t) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun _ ht ↦ below _ (a := 0) (by simpa using hx) (not_le.mp ht)

lemma fee_eq_Icc (hx : InCap a b x) :
    A.fee x = ∫ t in Icc a b, A.charge (scut x t) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ ht ↦ outside _ hx ht)).symm

namespace BoundedFlag

variable {A} {y : F A.L}

lemma finite (hx : A.BoundedFlag x) (t) : A.ht (scut x t) < ⊤ := by
  obtain ⟨r, hr⟩ := hx.bound
  exact (hr t).trans_lt (WithTop.coe_lt_top _)

lemma coe (hx : A.BoundedFlag x) (t) : ↑(A.charge (scut x t)) = A.ht (scut x t) :=
  A.charge_coe (hx.finite t)

lemma inf (hx : A.BoundedFlag x) (hy : A.BoundedFlag y) : A.BoundedFlag (x ⊓ y) where
  capped := hx.capped.inf hy.capped
  bound := by
    obtain ⟨r, hr⟩ := hx.bound
    obtain ⟨s, hs⟩ := hy.bound
    refine ⟨r+s, fun t ↦ ?_⟩
    rw [scut_inf, WithTop.coe_add]
    exact (A.ht_inf_le ..).trans (add_le_add (hr t) (hs t))

lemma sup (hx : A.BoundedFlag x) (hy : A.BoundedFlag y) : A.BoundedFlag (x ⊔ y) where
  capped := hx.capped.sup hy.capped
  bound := by
    obtain ⟨r, hr⟩ := hx.bound
    obtain ⟨s, hs⟩ := hy.bound
    refine ⟨r+s, fun t ↦ ?_⟩
    rw [scut_sup, WithTop.coe_add]
    exact (A.ht_sup_le ..).trans (add_le_add (hr t) (hs t))

private lemma integrable_aux (hx : A.BoundedFlag x)
    (h : AEStronglyMeasurable (fun t ↦ A.charge (scut x t)) volume) :
    Integrable (fun t ↦ A.charge (scut x t)) := by
  obtain ⟨a, b, hcap⟩ := hx.capped.cap
  obtain ⟨r, hr⟩ := hx.bound
  have hi : Integrable ((Icc a b).indicator (fun _ ↦ r)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  apply hi.mono' h (Eventually.of_forall ?_)
  intro t
  rw [Real.norm_of_nonneg (A.charge_nonneg _)]
  by_cases ht : t ∈ Icc a b
  · rw [indicator_of_mem ht]
    apply WithTop.coe_le_coe.mp
    rw [hx.coe]
    exact hr t
  · rw [indicator_of_notMem ht, outside _ hcap ht]

private lemma basic (A : Ambient V) : BasicCost A.ht := ⟨A.ht_nonneg, A.ht_bot⟩

private lemma regLip (A : Ambient V) (n : ℕ) : ChargeLip (regCost A.ht n) n where
  bot := (basic A).reg_bot n
  lip x y := by simpa [Real.dist_eq] using ((basic A).reg_lip n).dist_le_mul x y

private lemma integral_limit (hx : A.BoundedFlag x) :
    Integrable (fun t ↦ A.charge (scut x t)) ∧
      Tendsto (fun n ↦ spread (regCost A.ht n) x) atTop (𝓝 (A.fee x)) := by
  have hm (n) : AEStronglyMeasurable (fun t ↦ regCost A.ht n (cut x t)) volume :=
    ((regLip A n).integrable_cuts ((basic A).reg_zero n A.ht_top) x).aestronglyMeasurable
  have ht : ∀ᵐ t ∂volume, Tendsto (fun n ↦ regCost A.ht n (cut x t)) atTop
      (𝓝 (A.charge (scut x t))) := by
    filter_upwards [scut_ae x] with t et
    rw [← et]
    exact (basic A).tendsto_reg_real A.ht_lsc (hx.finite t).ne
  have hi := hx.integrable_aux (aestronglyMeasurable_of_tendsto_ae _ hm ht)
  refine ⟨hi, ?_⟩
  simp_rw [fun n ↦ spread_eq_integral ((basic A).reg_zero n A.ht_top) x]
  exact tendsto_integral_of_dominated_convergence _ hm hi (fun n ↦ by
    filter_upwards [scut_ae x] with t et
    rw [← et, Real.norm_of_nonneg ((basic A).reg_nonneg ..)]
    apply WithTop.coe_le_coe.mp
    rw [hx.coe]
    exact (basic A).reg_le_self _ _) ht

lemma integrable (hx : A.BoundedFlag x) :
    Integrable (fun t ↦ A.charge (scut x t)) :=
  hx.integral_limit.1

lemma subadd (hx : A.BoundedFlag x) (hy : A.BoundedFlag y)
    (hz : A.BoundedFlag (cadd x y)) :
    A.fee (cadd x y) ≤ A.fee x + A.fee y := by
  apply le_of_tendsto_of_tendsto' hz.integral_limit.2 (hx.integral_limit.2.add hy.integral_limit.2)
  intro n
  exact (regLip A n).spread_cadd_le isBasisLattice_univ
    (fun _ _ _ _ ↦ (basic A).reg_submod A.ht_submod n ..) (by simp) (by simp)

lemma submod (hx : A.BoundedFlag x) (hy : A.BoundedFlag y) :
    A.fee (x ⊓ y) + A.fee (x ⊔ y) ≤ A.fee x + A.fee y := by
  have hi := hx.inf hy
  have hs := hx.sup hy
  unfold fee
  rw [← integral_add hi.integrable hs.integrable, ← integral_add hx.integrable hy.integrable]
  refine integral_mono (hi.integrable.add hs.integrable) (hx.integrable.add hy.integrable) ?_
  intro t
  simp only
  apply WithTop.coe_le_coe.mp
  rw [WithTop.coe_add, WithTop.coe_add, hi.coe, hs.coe, hx.coe, hy.coe, scut_inf, scut_sup]
  exact A.ht_submod ..

end BoundedFlag

end OAI.NumberTheory.BSD.C04.Ambient
