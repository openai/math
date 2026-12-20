module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.CenterLaw
import OAI.NumberTheory.BSD.RADCOM.C09.Center.SolveBase
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Loss
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Attain

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

open Filter
open scoped Topology

variable {ι α : Type} {G : QGroup} {a : ℕ}
variable (S : Sky G a)

public theorem solveLoss [S.MiddleLaw] : S.LossLaw where
  tendsto_center_add B _ _ _ _ _ _ h hf := by simpa using S.iterCenter B h hf
  loss_nonneg B D x := S.loss_nonneg' B D x
  loss_mono_width B D x _ _ _ h := S.loss_monotone B D x h
  rate_nonneg B D x :=
    (S.loss_nonneg' B D x le_rfl).trans (S.loss_le' B D x le_rfl)
  loss_le_rate B D x := S.loss_le' B D x
  tendsto_loss B D x := S.loss_limit B D x
  rate_le_loss_add b _ hη := S.attainment b hη hη

public lemma aug_add (D D' : HMat ι) (x y : QCol ι) (s t : ℝ) :
    (D+D').aug (x+y) (s+t) = D.aug x s + D'.aug y t := by
  apply HMat.ext_apply
  rintro (i|⟨⟩) (j|⟨⟩) <;> simp [HMat.aug]

lemma aug_add_base (D D' : HMat ι) (x : QCol ι) (t : ℝ) :
    (D+D').aug x t = D'.aug x t + D.aug 0 0 := by
  rw [← aug_add, add_zero, add_zero, add_comm D D']

variable [Finite ι] [S.LossLaw]

section
variable (B : Edges ι Packet) {l : Filter α} {r A k} {D : HMat ι}
    (h : Centering a l r A k D) (x : QCol ι)
include h

lemma iterLoss (E : HMat ι) (t : ℝ) :
    Tendsto (fun n => S.loss (B + A n) (wdiag a (k n) + E) x t) l
      (𝓝 (S.loss B (D+E) x t)) := by
  unfold loss
  refine (Tendsto.const_mul _ ?_).sub ?_
  · simpa only [add_comm E] using S.iterCenter B h (tendsto_const_nhds (x := E))
  · have hp : ProbeLines l r 0 (fun _ => 0) 0 := fun _ => ProbeLine.zero
    simpa only [wdiag_vaug, zero_div, ← aug_add_base, ← Edges.aug_add, add_zero] using
      S.iterCenter (B.aug 0) (h.probe hp 0) (tendsto_const_nhds (x := E.aug x (t/a)))

/-- Upper estimate for centered losses. -/
lemma center_upper {δ c : ℝ} (hδ : 0 < δ)
    (hc : S.rate B (D + δ • HMat.diag (fun i => ‖x i ()‖)) x < c) :
    ∀ᶠ n in l, S.rate (B + A n) (wdiag a (k n)) x < c := by
  let := Fintype.ofFinite ι
  let E := δ • HMat.diag (fun i => ‖x i ()‖)
  obtain ⟨η,hη,hc'⟩ : ∃ η > 0,
      S.rate B (D+E) x + η * budget (widths a D) < c := by
    obtain ⟨η, hη, h⟩ := exists_between (div_pos (sub_pos.mpr hc) (budget_pos (widths a D)))
    exact ⟨η,hη,lt_sub_iff_add_lt'.mp ((lt_div_iff₀ (budget_pos _)).mp h)⟩
  obtain ⟨t,ht,hb⟩ := S.attainment (∑ i, ‖x i ()‖) hδ hη
  have hv := ((continuous_budget.tendsto _).comp (h.tendsto_widths S.pos)).const_mul η
  filter_upwards [((S.iterLoss B h x E t).add hv).eventually_lt_const
    (lt_of_le_of_lt (add_le_add_left (S.loss_le_rate B (D+E) x ht.le) _) hc')] with n hn
  refine lt_of_le_of_lt (hb _ _ x le_rfl) ?_
  rw [widths_wdiag S.pos]
  exact hn

public lemma moving_upper {p : α → ι → Packet}
    (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
    (he : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
    {δ c : ℝ} (hδ : 0 < δ)
    (hc : S.rate B (D + δ • HMat.diag (fun i => ‖x i ()‖)) x < c) :
    ∀ᶠ n in l, ∀ t, 0 ≤ t → S.probeLoss (B + A n) (k n) (p n) t < c := by
  let := Fintype.ofFinite ι
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  have hb0 := (S.rate_nonneg ..).trans hb.le
  have he' : Tendsto (fun n => S.charge x (p n)) l (𝓝 0) := by
    simpa using S.tendsto_charge_add hq he x 0
  have hv := (continuous_budget.tendsto _).comp (h.tendsto_widths S.pos)
  have hu := ((((hv.mul_const (Real.exp 1)).sqrt).mul he').const_add (√b))
  rw [mul_zero, add_zero] at hu
  filter_upwards [S.center_upper B h x hδ hb,
    hu.eventually_lt_const (Real.sqrt_lt_sqrt hb0 hbc)] with n hn hu'
  intro t ht
  apply lt_of_not_ge; intro hge
  refine (Real.sqrt_le_sqrt hge).not_gt ?_
  refine lt_of_le_of_lt (S.raw_le_loss _ x _ _ ht) ?_
  exact lt_of_le_of_lt (add_le_add_left (Real.sqrt_le_sqrt
    ((S.loss_le_rate _ _ _ ht).trans hn.le)) _) hu'

lemma moving_lower {s p} (hp : ProbeLines l r s p x) {t : α → ℝ} (ht : Tendsto t l atTop)
    {c : ℝ} (hc : c < S.rate B D x) :
    ∀ᶠ n in l, c < S.probeLoss (B + A n) (k n) (p n) (t n) := by
  obtain ⟨u,hu⟩ := ((S.tendsto_loss B D x).eventually_const_lt hc).exists
  filter_upwards [(S.tendsto_probeLoss B h hp u).eventually_const_lt hu,
    ht.eventually (eventually_ge_atTop u)] with n hn hnu
  exact lt_of_lt_of_le hn (S.probeLoss_mono _ _ _ hnu)

end

public section

/-- Signed outer-square direction, with target secant lower bound `c`. -/
@[expose] def Signed (B : Edges ι Packet) (D : HMat ι) (x : QCol ι) (σ c : ℝ) : Prop :=
  (σ = 1 ∧ c = S.rate B D x) ∨
  (σ = -1 ∧ ∃ δ > (0:ℝ), c = -S.rate B (D + δ • HMat.diag (fun i => ‖x i ()‖)) x)

variable {S} {B : Edges ι Packet} {D : HMat ι} {x : QCol ι} {σ c : ℝ}

/-- Conditions on probe loss giving a lower estimate in the specified sign. -/
@[expose] def FloorAt (S : Sky G a) (B : Edges ι Packet) (r : ι → ℕ)
    (D : HMat ι) (x : QCol ι) (σ b α : ℝ) : Prop :=
  ∀ (A : Edges ι Packet) (k : ι → ℝ) (p : ι → Packet) (t : ℝ),
    dist (A.coeff a k) D < α → A.err r < α →
    (∀ i, star (p i).q = x i ()) → (∀ i, (p i).δ < α) → (∀ i, (p i).comass < α) →
    α⁻¹ < t → b ≤ σ * S.probeLoss (B + A) k p t

lemma Signed.floorAt (h : S.Signed B D x σ c) (r : ι → ℕ) {b : ℝ} (hb : b < c) :
    ∃ α > 0, S.FloorAt B r D x σ b α := by
  by_contra! hf
  unfold FloorAt at hf
  push Not at hf
  let ε (n : ℕ) := 1/(n+1:ℝ)
  have hp n : 0 < ε n := by unfold ε; positivity
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A k p t hd ha hq hδ hm ht hb' using fun n => hf _ (hp n)
  have hc : Centering a atTop r A k D :=
    ⟨squeeze_zero (fun _ => Edges.err_nonneg ..) (fun n => (ha n).le) he,
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) he)⟩
  obtain ⟨s,hs⟩ := exists_higher_rank r
  have hl : ProbeLines atTop r s p x := by
    intro i
    exact ⟨by simp [hq],
      squeeze_zero (fun _ => Packet.δ_nonneg _) (fun n => (hδ n i).le) he,
      fun _ => squeeze_zero (fun _ => Packet.comass_nonneg _) (fun n => (hm n i).le) he,
      fun h' => ((hs i).not_ge h').elim⟩
  have ht' : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => (ht n).le)
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he,.of_forall hp⟩))
  rcases h with ⟨rfl,rfl⟩|⟨rfl,δ,hδ,rfl⟩
  · obtain ⟨n,hn⟩ := (S.moving_lower B hc x hl ht' hb).exists
    exact (hb' n).not_ge (by simpa using hn.le)
  · obtain ⟨n,hn⟩ := (S.moving_upper B hc x (fun i => (hl i).entry)
      (fun i => (hl i).error) hδ (c := -b) (by linarith only [hb])).exists
    exact (hb' n).not_ge (by
      rw [neg_one_mul]
      linarith only [hn _ ((inv_pos.mpr (hp n)).trans (ht n)).le])

end
end OAI.NumberTheory.BSD.RADCOM.C09.Sky
