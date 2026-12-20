module

public import OAI.NumberTheory.HeckeWeil.AR.Gap
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.ST.Coset
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {L : Type*} [ValLat L]

lemma many_inf (D : L) (c : ℝ) (n : ℕ) (X : Fin n → L)
    (h : ∀ i, gap D (X i) ≤ c) :
    ∃ Y, (∀ i, Y ≤ X i) ∧ gap D Y ≤ n * c := by
  induction n with
  | zero => exact ⟨D, fun i => Fin.elim0 i, by simp⟩
  | succ n ih =>
    obtain ⟨Y, hY, hgap⟩ := ih (fun i => X i.succ) (fun i => h i.succ)
    refine ⟨Y ⊓ X 0, Fin.cases inf_le_right (fun i => inf_le_of_left_le (hY i)), ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    exact le_trans (by simpa using gap_inf_le D D Y (X 0)) (add_le_add hgap (h 0))

lemma triple_gap (A B C X Y : L) :
    gap ((A ⊔ B) ⊓ C) (X ⊓ Y) ≤ gap A X + gap B X + gap C Y :=
  (gap_inf_le ..).trans (add_le_add_left (by simpa using gap_sup_le A B X X) _)

variable [OrderBot L] [Strict L]

/--
Suppose thin-box kernels `X r t` (thickness `r`, offset `t`) separate
when placed sufficiently far apart and totaling a fixed thickness.
Then a cut `D` approximately lying in many thin-box kernels vanishes.
-/
lemma thin_exhaust
    (D : L) (X : ℝ → ℝ → L)
    {ℓ W : ℝ} (hℓ : 0 < ℓ) (hW : 0 < W)
    (hsep : ∀ (n : ℕ) (r : ℝ), 0 < r → n * r = W →
      ∀ t : Fin n → ℝ, (∀ i j, i < j → t i + ℓ ≤ t j) →
      ∀ Y, (∀ i, Y ≤ X r (t i)) → Y ≤ ⊥)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ᶠ t in atTop, gap D (X r t) ≤ ε * r) :
    D = ⊥ := by
  refine le_bot_iff.mp <| le_of_gap (le_of_forall_pos_le_add fun δ hδ => ?_)
  have lim : Tendsto (fun n : ℕ => W / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat W, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hW (by positivity)
  obtain ⟨n, hn, happ⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (h (δ/W) (div_pos hδ hW)))).exists
  let r := W / n
  have hr : 0 < r := by unfold r; positivity
  have hrw : (n:ℝ) * r = W := by unfold r; field_simp
  choose f hf hfℓ using fun s => (happ.and_eventually (eventually_ge_atTop (s+ℓ))).exists
  let t : ℕ → ℝ := Nat.rec (f 0) (fun _ x => f x)
  have hm : Monotone t := monotone_nat_of_le_succ fun i =>
    le_trans (le_add_of_nonneg_right hℓ.le) (hfℓ (t i))
  have ht (i : ℕ) : gap D (X r (t i)) ≤ δ/W * r := by
    cases i <;> exact hf _
  obtain ⟨Y, hY, hgap⟩ := many_inf D _ n (fun i => X r (t i)) (fun i => ht i)
  have ybot := le_bot_iff.mp (hsep n r hr hrw (fun i => t i)
    (fun i _ hij => (hfℓ (t i)).trans (hm (Nat.succ_le_of_lt hij))) Y hY)
  rw [← ybot, zero_add]
  refine hgap.trans_eq ?_
  rw [mul_left_comm, hrw, div_mul_cancel₀ _ hW.ne']

lemma triple_limit (A B C : L)
    (h : ∀ ε : ℝ, 0 < ε → ∃ A' B' C' : L,
      gap A A' ≤ ε ∧ gap B B' ≤ ε ∧ gap C C' ≤ ε ∧ (A' ⊔ B') ⊓ C' = ⊥) :
    (A ⊔ B) ⊓ C = ⊥ := by
  refine le_bot_iff.mp <| le_of_gap (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨A', B', C', hA, hB, hC, he⟩ := h (ε/3) (by positivity)
  rw [← he]
  exact (gap_inf_le ..).trans ((add_le_add ((gap_sup_le ..).trans (add_le_add hA hB)) hC).trans
    (by linarith))

lemma le_of_triple {A B C T : L}
    (hA : A ≤ T) (hB : B ≤ T) (hC : C ≤ T)
    (full : len T + len (⊥ : L) ≤ len A + len C)
    (transverse : (A ⊔ B) ⊓ C = ⊥) : B ≤ A := by
  apply le_of_gap
  rw [gap_eq_sup, sup_comm]
  have hv := len_val (A ⊔ B) C
  rw [transverse] at hv
  linarith [len_mono (sup_le (sup_le hA hB) hC)]


end OAI.NumberTheory.BSD.RADCOM.ST.Coset
