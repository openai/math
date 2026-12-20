module

import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.BSD.C09.Energy.Spec
import OAI.NumberTheory.BSD.C09.Energy.Angular
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

open MeasureTheory Filter Set Real
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped Topology Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C09.Energy

variable {G : PhaseGroup}

private def Before (P Q : Profile G) : Prop :=
  ∀ x y, P x ≠ 0 → Q y ≠ 0 → x.t < y.t

private def Narrow (P : Profile G) : Prop :=
  ∃ I : Band, ∀ x, P x ≠ 0 → x.t ∈ I.Ioo

private def tab (C : Cost G) (P : Profile G) : ℝ :=
  C.price P + (P * P).comass

private def Step (L : Law G) (C : Cost G) : Prop :=
  ∀ P Q, C.Regular P → C.Regular Q → (∀ z, P z * Q z = 0) → Narrow Q →
    ∀ w, (P ⊔ Q).mass < w → ∀ s : Finset Nat.Primes, ↑s ⊆ L.S →
      C.h (P⊔Q) w + R L s P Q ≤ C.h P w + w * Q.comass + C.price Q + (Q * Q).comass

private def band (i : ℤ) : Band :=
  ⟨i/64, ((i:ℝ)+1)/64, by linarith, by linarith⟩

open Profile (cell)

private structure Budget (C : Cost G) (K : ℝ) : Prop where
  regular (P : WaveSum) : C.Regular (P.profile G)
  cells (P : WaveSum) (i : ℤ) : C.Regular (cell (P.profile G) i)
  sum (P : WaveSum) (t : Finset ℤ) :
    ∑ i ∈ t, tab C (cell (P.profile G) i) ≤ K * P.err^2

/-! ## Adding waves from the right -/

private def f (C : Cost G) (w : ℝ) (P : Profile G) : ℝ :=
  C.h P w - w * P.comass

private def F (C : Cost G) (L : Law G) (s : Finset Nat.Primes) (w : ℝ) (P : Profile G) : ℝ :=
  f C w P + R L s P P

variable {C : Cost G} {L : Law G} {s : Finset Nat.Primes} {K w : ℝ}


private theorem step_F (hC : C.Good) (h : Step L C) (hs : ↑s ⊆ L.S)
    {P Q : Profile G} (hp : C.Regular P) (hq : C.Regular Q)
    (hb : Before P Q) (hn : Narrow Q) (hw : (P+Q).mass < w) :
    C.Regular (P+Q) ∧ F C L s w (P+Q) ≤ F C L s w P + tab C Q := by
  have dis (x) : P x * Q x = 0 := by
    by_contra! hf
    exact lt_irrefl _ (hb x x (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf))
  have e : P ⊔ Q = P+Q := by
    ext x
    rw [Profile.sup_apply, Profile.add_apply]
    rcases mul_eq_zero.mp (dis x) with h|h <;> simp [h]
  refine ⟨e ▸ hC.regular_sup hp hq, ?_⟩
  have qp : R L s Q P = 0 :=
    R_early _ _ _ _ fun x y hx hy =>
      (hb y x hy hx).trans (lt_add_of_pos_right _ (by positivity))
  have qq : R L s Q Q = 0 := by
    obtain ⟨I,hI⟩ := hn
    exact R_early _ _ _ _ fun x y hx hy => by
      cash only [(hI x hx).1,(hI y hy).2,I.short,Real.log_two_gt_d9]
  have col := h P Q hp hq dis hn w (by rwa [e]) s hs
  rw [e] at col
  unfold F f tab
  simp only [Profile.comass_add,R_add_left,R_add_right,qp,qq]
  linear_combination col

private theorem cell_mem (Q : Profile G) (i : ℤ) (x) (hx : cell Q i x ≠ 0) :
    x.t ∈ (band i).Ioo :=
  Q.cell_on i hx

private theorem sum_before {P Q : Profile G} (hb : Before P Q) {t : Finset ℤ} {i : ℤ}
    (hi : ∀ j ∈ t, j < i) :
    Before (P + ∑ j ∈ t, cell Q j) (cell Q i) := by
  intro x y hx hy
  by_cases hp : P x = 0
  · rw [Profile.add_apply, Q.sum_cell_apply, hp, zero_add] at hx
    split at hx
    · next h =>
      obtain ⟨j,hj,hx⟩ := h
      exact Profile.cellI_left (hi j hj) hx (Q.cell_on i hy)
    · contradiction
  · exact hb x y hp (((cell Q i).mem_support y |>.mp hy).trans_le (Q.cell_le _ y)).ne'

private theorem cells_F (hC : C.Good) (h : Step L C) (hs : ↑s ⊆ L.S)
    {P Q : Profile G} (hp : C.Regular P) (hq : ∀ i, C.Regular (cell Q i))
    (hb : Before P Q) (t : Finset ℤ)
    (hw : (P + ∑ i ∈ t, cell Q i).mass < w) :
    C.Regular (P + ∑ i ∈ t, cell Q i) ∧
    F C L s w (P + ∑ i ∈ t, cell Q i) ≤ F C L s w P + ∑ i ∈ t, tab C (cell Q i) := by
  induction t using Finset.induction_on_max with
  | empty => simpa
  | insert i t hi ih =>
    have hnot : i ∉ t := fun he => lt_irrefl _ (hi i he)
    rw [Finset.sum_insert hnot, add_comm (cell Q i), ← add_assoc] at hw ⊢
    have hw' : (P + ∑ j ∈ t, cell Q j).mass < w := by
      rw [Profile.mass_add] at hw
      cash only [hw, (cell Q i).mass_nonneg]
    obtain ⟨hr,hle⟩ := ih hw'
    obtain ⟨hr',hle'⟩ := step_F hC h hs hr (hq i) (sum_before hb hi)
      ⟨band i,cell_mem Q i⟩ hw
    refine ⟨hr',hle'.trans ?_⟩
    rw [Finset.sum_insert hnot]
    cash only [hle]

private def Sep (P Q : WaveSum) : Prop := ∀ x ∈ P.support, ∀ y ∈ Q.support, x < y

open WaveSum

private theorem wave_F (hG : G.Standard) (hC : C.Good) (h : Step L C)
    (b : Budget C K) (hs : ↑s ⊆ L.S)
    {P Q : WaveSum} (hb : Sep P Q) (hw : (P+Q).mass < w) :
    F C L s w ((P+Q).profile G) ≤ F C L s w (P.profile G) + K * Q.err^2 := by
  have hb' : Before (P.profile G) (Q.profile G) := fun x y hx hy =>
    hb _ ((P.profile_ne_zero x).mp hx) _ ((Q.profile_ne_zero y).mp hy)
  obtain ⟨t,e⟩ := (Q.profile G).exists_ae_eq_sum_cell
  let U := (P+Q).profile G
  let V := P.profile G + ∑ i ∈ t, cell (Q.profile G) i
  have he : U =ᵐ[κ G] V := by
    filter_upwards [e] with x hx
    unfold U V
    rw [profile_add, Profile.add_apply, Profile.add_apply, hx]
  have hv : V.mass < w := calc
    V.mass = U.mass := integral_congr_ae he.symm
    _ < w := (mass_profile _ hG).trans_lt hw
  obtain ⟨reg,le⟩ := cells_F hC h hs (b.regular P) (b.cells Q) hb' t hv
  have eq : F C L s w U = F C L s w V := by
    have ec : U.comass = V.comass := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
    rw [F, F, R_congr_ae _ _ _ _ _ _ he he, f, f, ec,
      hC.h_congr_ae (b.regular _).lsc reg.lsc he]
  exact eq.trans_le (le.trans (add_le_add le_rfl (b.sum Q t)))

private def Favg (hG : G.Standard) (C : Cost G) (L : Law G) (s : Finset Nat.Primes) (w : ℝ)
    (P : WaveSum) : ℝ :=
  f C w (P.profile G) + Ravg hG L s P P

private theorem sum_F (hG : G.Standard) (hC : C.Good) (b : Budget C K)
    (L : Law G) (s : Finset Nat.Primes) (w : ℝ) (P : WaveSum) :
    ∑ i, F C L s w ((P.tr (rot hG i)).profile G) = 4 * Favg hG C L s w P := by
  have hf (i) : f C w ((P.profile G).tr (rot hG i)) = f C w (P.profile G) := by
    rw [f,f,hC.h_tr (b.regular P), Profile.comass_tr]
    simp [rot]
  unfold F Favg Ravg
  simp only [profile_tr, hf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,Nat.cast_ofNat]
  ring

private theorem wave_avg (hG : G.Standard) (hC : C.Good) (h : Step L C)
    (b : Budget C K) (hs : ↑s ⊆ L.S)
    {P Q : WaveSum} (hb : Sep P Q) (hw : (P+Q).mass < w) :
    Favg hG C L s w (P+Q) ≤ Favg hG C L s w P + K * Q.err^2 := by
  have hh (i) : F C L s w (((P+Q).tr (rot hG i)).profile G) ≤
      F C L s w ((P.tr (rot hG i)).profile G) + K * Q.err^2 := by
    have hb' : Sep (P.tr (rot hG i)) (Q.tr (rot hG i)) := by simpa [Sep,rot] using hb
    have ee : Q.err = (Q.tr (rot hG i)).err := by simp [rot]
    rw [tr_add, ee]
    exact wave_F hG hC h b hs hb' (by rwa [← tr_add,mass_tr])
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  rw [Finset.sum_add_distrib, sum_F hG hC b, sum_F hG hC b] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  cash only [hsum]

/-! ## Corrected energy increment -/

private def D (C : Cost G) (A : ℕ) (w : ℝ) (P : WaveSum) : ℝ :=
  C.energy (P.profile G) (w - P.mass) - A * ‖P.q‖^2

variable {A : ℕ}

private theorem D_eq (hG : G.Standard) (C : Cost G) (A : ℕ) {P : WaveSum} (hw : P.mass < w) :
    D C A w P = f C w (P.profile G) + P.mass * P.comass - A * ‖P.q‖^2 := by
  rw [D,Cost.energy,f,mass_profile _ hG,comass_profile _ hG,sub_add_cancel,
    max_eq_left (sub_nonneg.mpr hw.le)]
  ring

private def Inc (C : Cost G) (A : ℕ) (K M : ℝ) : Prop :=
  ∀ (w : ℝ) (P Q : WaveSum), Sep P Q → (P+Q).mass < w →
    D C A w (P+Q) ≤ D C A w P + M * P.err * Q.err + K * Q.err^2

private theorem increment (hG : G.Standard) (hC : C.Good) (h : Step L C)
    (b : Budget C K) {E : Geo} (ha : AnalyticInput E A) (ht : L.Trace E) :
    ∃ M, 0 ≤ M ∧ Inc C A (K + M/2) M := by
  obtain ⟨M,hM,hm⟩ := pay hG ha ht
  refine ⟨M,hM,?_⟩
  intro w P Q hb hw
  have hp : P.mass < w := by
    rw [mass_add] at hw
    cash only [hw,Q.mass_nonneg]
  obtain ⟨s,hs,hpq,hqq⟩ := hm P Q
  have hle := wave_avg hG hC h b hs hb hw
  simp only [Favg, Ravg_add_left, Ravg_add_right] at hle
  unfold Pays at hpq hqq
  rw [real_inner_self_eq_norm_sq] at hqq
  rw [D_eq hG _ _ hw, D_eq hG _ _ hp, mass_add, comass_add, q_add, norm_add_sq_real]
  linear_combination hle + hpq + hqq/2

/-! ## Append an opposite degree, and conclude -/

private theorem D_nonneg (hC : C.Good) (hr : ∀ R : WaveSum, C.Regular (R.profile G))
    {M} (inc : Inc C A K M)
    (P : WaveSum) (hw : P.mass < w) :
    0 ≤ D C A w P := by
  obtain ⟨a,ha⟩ := P.isBounded_support.bddAbove
  let Q (u : ℝ) := single (-P.q) a u
  have sep (u) : Sep P (Q u) := fun _ hx _ hy =>
    lt_of_le_of_lt (ha hx) (support_single_subset _ _ _ hy).1
  have herr : Tendsto (fun u => (Q u).err) atTop (𝓝 0) :=
    tendsto_err_single _ _
  have hlim : Tendsto (fun u =>
        D C A w P + M * P.err * (Q u).err + K * (Q u).err^2)
        atTop (𝓝 (D C A w P)) := by
    simpa using ((herr.const_mul (M*P.err)).const_add (D C A w P)).add
      ((herr.pow 2).const_mul K)
  apply ge_of_tendsto hlim
  have hm : Tendsto (fun u => (Q u).mass) atTop (𝓝 0) :=
    tendsto_mass_single _ _
  filter_upwards [eventually_gt_atTop (a+1),
    hm.eventually_lt_const (sub_pos.mpr hw)] with u hu hm
  apply le_trans _ (inc w P (Q u) (sep u) (by rwa [mass_add, add_comm, ← lt_sub_iff_add_lt]))
  have eq : (P+Q u).q = 0 := by
    rw [q_add, q_single _ (by linarith : 1 < u-a), add_neg_cancel]
  simpa [D,eq] using hC.energy_nonneg (hr (P+Q u)) (w - (P+Q u).mass)

private theorem bound (hG : G.Standard) (hC : C.Good) (h : Step L C)
    (hK : 0 < K) (b : Budget C K) {E : Geo} (ha : AnalyticInput E A) (ht : L.Trace E) :
    ∃ K > 0, C.WaveBound A K := by
  obtain ⟨M,hM,inc⟩ := increment hG hC h b ha ht
  refine ⟨K+M/2, by positivity, ?_⟩
  intro P t hpos
  let w := t + P.mass
  have hw : P.mass < w := lt_add_of_pos_left _ hpos
  have eq : D C A w P = C.energy (P.profile G) t - A * ‖P.q‖^2 := by simp [D,w]
  constructor
  · rw [← sub_nonneg, ← eq]
    exact D_nonneg hC b.regular inc P hw
  · rw [← sub_le_iff_le_add', ← eq]
    have h0 : D C A w 0 = 0 := by simp [D,hC.energy_zero]
    simpa [h0] using inc w 0 P (by simp [Sep]) (by simpa)

public theorem result [WaveBudgetRule] : Theorem := by
  constructor
  intro E A G C ha hG hC hb hc
  obtain ⟨S,hS,μ,hμ,ht,h⟩ := hc
  let L : Law G := ⟨S,hS,μ,hμ⟩
  have hstep : Step L C := h
  obtain ⟨K,hK,hs⟩ := WaveBudgetRule.budget hC hb
  have b : Budget C K :=
    ⟨WaveBudgetRule.regular_profile hC hb,
     WaveBudgetRule.regular_cell_profile hC hb, hs⟩
  exact bound hG hC hstep hK b ha ht

end OAI.NumberTheory.BSD.C09.Energy
