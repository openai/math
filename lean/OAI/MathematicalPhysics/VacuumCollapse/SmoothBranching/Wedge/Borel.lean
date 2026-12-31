module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.LocalAPI
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeCalculus

/-!
# Summing a formal series by cutoff

Proof of the Borel lemma of `LocalAPI`.
For the nth increment we search for the **first** integer scale ≥ n+1
at which cutting the increment off to ρ near 0 yields through n derivatives
a geometrically small norm one weight-step below its own weight. If none
exists we omit the increment. This ensures the tail estimates automatically,
without requiring an internal "good sequence".

For standard n, we show some budget-controlled such scale exists; thus
that increment is kept with a cutoff at a controlled scale. Hence also
the errors from cutting off have every weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option genInjectivity false
set_option genSizeOf false
set_option autoImplicit false

noncomputable section
section
open Ultra Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Budget}
namespace Borel

/-! ## Radius and cutoffs -/

def cut (N : ℕ) (d : ℝ) : ℝ :=
  if 0 < d then Real.smoothTransition (2 - N*d) else 0

lemma cut_zero {N : ℕ} {d : ℝ} (h : 2 < N*d) : cut N d = 0 := by
  unfold cut
  split
  · exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)
  · rfl

lemma nearρ {S : Sector} (hs : S.Valid) (x : V 4) :
    Tendsto (fun y => S.ρ (sp (S.zoom x y))) (𝓝 0) (𝓝 (S.ρ (sp x))) :=
  hs.continuous_ρ.continuousAt.tendsto.comp
    ((spCLM 3).continuous.continuousAt.tendsto.comp (S.tendsto_zoom x))

lemma off {S : Sector} (hs : S.Valid) {x : V 4} {N : ℕ} (hx : 2 < N*S.ρ (sp x)) :
    ∀ᶠ y in 𝓝 0, cut N (S.ρ (sp (S.zoom x y))) = 0 :=
  (((nearρ hs x).const_mul _).eventually (lt_mem_nhds hx)).mono fun _ => cut_zero

lemma on_tip {S : Sector} (hs : S.Valid) {x : V 4} (hx : x ∈ S.band)
    {N : ℕ} (h : N*S.ρ (sp x) < 1) :
    ∀ᶠ y in 𝓝 0, cut N (S.ρ (sp (S.zoom x y))) = 1 := by
  filter_upwards [(nearρ hs x).eventually (lt_mem_nhds (hs.ρ_pos hx)),
    ((nearρ hs x).const_mul _).eventually (gt_mem_nhds h)] with y hp hy
  rw [cut, ite_eq_left hp]
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma band_cut {S : Hy Sector} (hs : WValid S) (N : Hy ℕ) :
    WBand B S 1 0 (fun x => cut N (S.ρ (sp x))) := by
  intro x hx
  let F := fun d => Real.smoothTransition (2-d)
  have hc : ContDiff ℝ ∞ F := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub contDiff_id)
  have h0 : ∀ d, 2 < d → F d = 0 :=
    fun _ hd => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hd.le)
  refine (WBand.rho_cut hs hc h0 (.of_forall (Nat.cast_nonneg N)) x hx).congr ?_
  filter_upwards [hs.valid, hx] with _ h hx
  filter_upwards [(nearρ h x).eventually (lt_mem_nhds (h.ρ_pos hx))] with y hy
  exact ite_eq_left hy

/-! ## Construction -/

structure Data (E : Type) where
  S : Sector
  A : ℝ → ℝ
  b : ℝ
  δ : ℝ
  u : ℕ → V 4 → E

namespace Data

variable (p : Data E) (i : ℕ)

def wt : ℝ := p.b + i*p.δ

def inc : V 4 → E := p.u (i+1) - p.u i

def raw (N : ℕ) (x : V 4) : E :=
  cut N (p.S.ρ (sp x)) • p.inc i x

def Good (g : V 4 → E) : Prop :=
  EqOn g 0 p.S.lower ∧ ∀ x ∈ p.S.band,
    ContDiffAt ℝ i (g ∘ p.S.zoom x) 0 ∧
    jnorm i (g ∘ p.S.zoom x) 0 ≤
      (1/2 : ℝ)^i * |p.A (x 0) * p.S.ρ (sp x) ^ (p.wt i - p.δ)|

def Test (N : ℕ) : Prop := i < N ∧ p.Good i (p.raw i N)

def scale : ℕ :=
  open Classical in
  if h : ∃ N, p.Test i N then Nat.find h else 0

def coeff (d : ℝ) : ℝ :=
  open Classical in
  if p.Test i (p.scale i) then cut (p.scale i) d else 0

def term (x : V 4) : E :=
  p.coeff i (p.S.ρ (sp x)) • p.inc i x

def tail (x : V 4) : E :=
  ∑' n, p.term (i+n) x

def sum : V 4 → E := p.u 0 + p.tail 0

lemma scale_le {N : ℕ} (h : p.Test i N) :
    p.scale i ≤ N ∧ p.Test i (p.scale i) := by
  classical
  rw [scale, dite_eq_left (show ∃ N, p.Test i N from ⟨N, h⟩)]
  exact ⟨Nat.find_min' _ h, Nat.find_spec _⟩

lemma term_eq (h : p.Test i (p.scale i)) : p.term i = p.raw i (p.scale i) := by
  funext; rw [term, coeff, ite_eq_left h]; rfl

lemma good : p.Good i (p.term i) := by
  by_cases h : p.Test i (p.scale i)
  · rw [p.term_eq i h]; exact h.2
  have h0 : p.term i = 0 := by funext; rw [term, coeff, ite_eq_right h, zero_smul]; rfl
  rw [h0]
  refine ⟨fun _ _ => rfl, fun x hx => ⟨contDiffAt_const, ?_⟩⟩
  change jnorm i (0 : V 4 → E) 0 ≤ _
  rw [jnorm_zero_fun]; positivity

private def Enough (d : ℝ) (m : ℕ) : Prop := d ≤ 0 ∨ 2 < m*d

private lemma exists_enough (d : ℝ) : ∃ m, Enough d m := by
  rcases le_or_gt d 0 with h | h
  · exact ⟨0, Or.inl h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2/d)
  exact ⟨m, Or.inr ((div_lt_iff₀ h).mp hm)⟩

private lemma tail_has {x : V 4} {m} (hm : Enough (p.S.ρ (sp x)) m) :
    HasSum (fun n => p.term (i+n) x) (∑ n ∈ Finset.range m, p.term (i+n) x) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [term, coeff]
  suffices p.Test (i+n) (p.scale (i+n)) → cut (p.scale (i+n)) (p.S.ρ (sp x)) = 0 from by
    split
    · rw [this (by assumption), zero_smul]
    · exact zero_smul ..
  intro ht
  rcases le_or_gt (p.S.ρ (sp x)) 0 with h | h
  · exact ite_eq_right h.not_gt
  apply cut_zero
  apply (hm.resolve_left h.not_ge).trans_le
  rw [Finset.mem_range, not_lt] at hn
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hn.trans ((Nat.le_add_left ..).trans ht.1.le))) h.le

lemma tail_split : p.tail i = p.term i + p.tail (i+1) := by
  funext x
  obtain ⟨_, hm⟩ := exists_enough (p.S.ρ (sp x))
  simpa only [Nat.add_zero, ← Nat.add_assoc, Nat.add_right_comm i _ 1] using!
    (p.tail_has i hm).summable.tsum_eq_zero_add

lemma slice (y : V 3) : ∃ n, ∃ c : ℕ → ℝ, ∀ t : ℝ,
    p.sum (tx t y) = p.u 0 (tx t y) +
      ∑ i ∈ Finset.range n, c i • (p.u (i+1) (tx t y) - p.u i (tx t y)) := by
  obtain ⟨n, hn⟩ := exists_enough (p.S.ρ y)
  refine ⟨n, fun i => p.coeff i (p.S.ρ y), fun t => ?_⟩
  rw [sum, Pi.add_apply, tail,
    (p.tail_has 0 (x := tx t y) (m := n) (by simpa using hn)).tsum_eq]
  simp only [Nat.zero_add, term, sp_tx, inc, Pi.sub_apply]

lemma tail_lower : EqOn (p.tail i) 0 p.S.lower := by
  intro x hx
  have he n : p.term n x = 0 := (p.good n).1 hx
  simp [tail, he]

lemma tail_jet (hs : p.S.Valid) (hd : 0 < p.δ) {k} (hk : k ≤ i)
    {x : V 4} (hx : x ∈ p.S.band) :
    ContDiffAt ℝ k (p.tail i ∘ p.S.zoom x) 0 ∧
    jnorm k (p.tail i ∘ p.S.zoom x) 0 ≤
      2 * |p.A (x 0) * p.S.ρ (sp x) ^ (p.wt i - p.δ)| := by
  let g n := p.term (i+n) ∘ p.S.zoom x
  have hp := hs.ρ_pos hx
  obtain ⟨m, hm⟩ := exists_enough (p.S.ρ (sp x))
  have he : p.tail i ∘ p.S.zoom x =ᶠ[𝓝 0] fun z => ∑ n ∈ Finset.range m, g n z := by
    filter_upwards [((nearρ hs x).const_mul _).eventually
      (lt_mem_nhds (hm.resolve_left hp.not_ge))] with z hz
    exact (p.tail_has i (.inr hz)).tsum_eq
  have hk' n : k ≤ i + n := hk.trans (Nat.le_add_right ..)
  have hc : ∀ n ∈ Finset.range m, ContDiffAt ℝ k (g n) 0 :=
    fun n _ => ((p.good _).2 _ hx).1.of_le (by exact_mod_cast hk' n)
  refine ⟨(ContDiffAt.sum hc).congr_of_eventuallyEq he, ?_⟩
  rw [jnorm_congr he]
  have hh : ∑ n ∈ Finset.range m, (1/2 : ℝ)^n ≤ 2 := by
    have h := sum_le_hasSum (Finset.range m) (by intros; positivity)
      (hasSum_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num))
    norm_num at h ⊢
    exact h
  refine (jnorm_fun_sum hc).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hh (abs_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ =>
    (jnorm_mono (hk' n)).trans (((p.good (i+n)).2 _ hx).2.trans ?_)
  refine mul_le_mul
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left ..))
    ?_ (abs_nonneg _) (by positivity)
  simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp (hs.ρ_lt_one_band hx).le
    (sub_le_sub_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..)) hd.le)) _))
    (abs_nonneg _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma wt_succ : p.wt (i+1) - p.δ = p.wt i := by
  simp [wt, add_mul, ← add_assoc]

end Data

structure Regular (B : Budget) (p : Hy (Data E)) : Prop where
  valid : WValid p.S
  gap : p.δ ≐ 1
  pos : Ev (0 < p.δ)
  pure (i : ℕ) : WPure B p.S p.A (p.wt i) (p.inc i)

variable {p : Hy (Data E)}

namespace Regular

variable (h : Regular B p)
include h

lemma raw (i : ℕ) (N : Hy ℕ) :
    WPure B p.S p.A (p.wt i) (p.raw i N) :=
  (band_cut h.valid N).smul_pure' (h.pure i) h.valid

lemma shrink (i : ℕ) {C : Hy ℝ} (hc : C ≲[B] 1) (hp : Ev (0 < C)) :
    ∃ N : Hy ℕ, ↑N ≲[B] 1 ∧ Ev (i < N ∧
      ∀ d ∈ Ioc (0 : ℝ) 1, N*d ≤ 2 → C * d ^ p.δ ≤ 1) := by
  obtain ⟨M, hm, hM⟩ := h.gap.2
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hk' : k ≠ 0 := by exact_mod_cast (hm.trans hk).ne'
  let L : Hy ℝ := 2*C^k + (i+1 : ℝ)
  have hl : L ≲[B] 1 :=
    ((Budget.Bound.const _).mul_left (by simpa using hc.pow k)).add (.const _)
  refine ⟨⌈L⌉₊, .trans (.of_le (.of_forall (Nat.cast_nonneg _)) ?_) (hl.add (.const 1)), ?_⟩
  · filter_upwards [hp] with _ hp
    exact (Nat.ceil_lt_add_one (by unfold L; positivity)).le
  · filter_upwards [hp, hM, h.pos] with _ hp hM hδ
    have lo := Nat.le_ceil L
    refine ⟨?_, fun d hd hNd => ?_⟩
    · exact Nat.cast_lt.mp ((lt_add_of_pos_right _ zero_lt_one).trans_le
        ((le_add_of_nonneg_left (by positivity)).trans lo))
    apply le_of_pow_le_pow_left₀ hk' zero_le_one
    rw [mul_pow, ← Real.rpow_mul_natCast hd.1.le, one_pow]
    rw [abs_one, abs_of_pos hδ] at hM
    have hm : 1 ≤ p.δ * k := by
      rw [mul_comm]; exact hM.trans (mul_le_mul_of_nonneg_right hk.le hδ.le)
    have hle := Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hm
    rw [Real.rpow_one] at hle
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans
      ((mul_le_mul_iff_right₀ zero_lt_two).mp ?_)
    rw [← mul_assoc, mul_one]
    exact (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans lo)
      hd.1.le).trans hNd

lemma scale (i : ℕ) : ↑(p.scale i) ≲[B] 1 ∧ Ev (p.Test i (p.scale i)) := by
  obtain ⟨C, hc, hp, hu⟩ := jetAt_uniform B (fun y : ℕ × V 4 => y.2 ∈ p.S.band)
    (fun _ => i) (fun y => p.A (y.2 0) * p.S.ρ (sp y.2) ^ p.wt i)
    (fun y => p.raw i y.1 ∘ p.S.zoom y.2) (fun _ => 0)
    (fun y hy => (h.raw i y.1).band y.2 hy i)
  obtain ⟨N, hn, hv⟩ := h.shrink i ((Budget.Bound.const (2^i)).mul_left hc)
    (hp.mono fun _ => by positivity)
  suffices ht : Ev (p.Test i N) from
    ⟨.trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (ht.mono fun h => Nat.cast_le.mpr (p.scale_le i h).1)) hn,
      ht.mono fun h => (p.scale_le i h).2⟩
  filter_upwards [hv, hu, (h.raw i N).lower, h.valid.valid] with _ hv hu hlo hs
  refine ⟨hv.1, hlo, fun x hx => ⟨(hu (N,x) hx).1, ?_⟩⟩
  let d := p.S.ρ (sp x)
  rcases lt_or_ge 2 (N*d) with hNd | hNd
  · have h0 : p.raw i N ∘ p.S.zoom x =ᶠ[𝓝 0] 0 := by
      filter_upwards [off hs hNd] with y hy
      rw [Function.comp_apply, Data.raw, hy, zero_smul]; rfl
    rw [jnorm_congr h0, jnorm_zero_fun]; positivity
  · apply (hu (N,x) hx).2.trans
    have hd := hs.ρ_pos hx
    rw [Real.rpow_sub hd, ← mul_div_assoc, abs_div, abs_of_pos (Real.rpow_pos_of_pos hd _),
      ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hd _), mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_pow, one_pow, le_div_iff₀' (by positivity), ← mul_assoc]
    exact hv.2 _ ⟨hd, (hs.ρ_lt_one_band hx).le⟩ hNd

lemma term (i : ℕ) : WPure B p.S p.A (p.wt i) (p.term i) :=
  (h.raw i (p.scale i)).congr h.valid ((h.scale i).2.mono fun ht _ _ =>
    congrFun (p.term_eq _ ht) _)

lemma wt_bound (i j : ℕ) : p.wt j - p.wt i ≲ 1 := by
  simpa only [Data.wt, add_sub_add_left_eq_sub, one_mul] using
    ((Bound.const j).mul h.gap.1).sub ((Bound.const i).mul h.gap.1)

lemma error (i j : ℕ) : WPure B p.S p.A (p.wt j) (p.term i - p.inc i) := by
  have hp := (h.term i).sub (h.pure i)
  obtain ⟨hc, ht⟩ := h.scale i
  refine ⟨fun x hx => ?_, hp.lower⟩
  by_cases hd : Ev ((p.scale i) * p.S.ρ (sp x) < 1)
  · refine .congr .zero ?_
    filter_upwards [h.valid.valid, ht, hd, hx] with _ hs ht hd hx
    filter_upwards [on_tip hs hx hd] with y hy
    rw [Function.comp_apply, Pi.sub_apply, p.term_eq i ht, Data.raw, hy, one_smul, sub_self]
  refine (hp.band x hx).mono (.mul .rfl ?_)
  obtain ⟨M, _, hw⟩ := h.wt_bound i j
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hc' := hc.pow k
  simp only [one_pow] at hc'
  refine .trans (.of_le ?_ ?_) (hc'.mul_left .rfl)
  · filter_upwards [h.valid.valid] with _ h using Real.rpow_nonneg (h.ρ_nonneg _) _
  filter_upwards [hw, ev_not.mpr hd, h.valid.valid, hx] with _ hw hd hs hx
  rw [abs_one, mul_one] at hw
  have hp := hs.ρ_pos hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) ?_ k) (Real.rpow_nonneg hp.le _))
  · rw [inv_pow, ← Real.rpow_natCast, ← div_eq_inv_mul, ← Real.rpow_sub hp]
    refine Real.rpow_le_rpow_of_exponent_ge hp (hs.ρ_lt_one_band hx).le ?_
    exact sub_le_comm.mp ((le_abs_self _).trans (hw.trans hk.le))
  · exact (inv_le_iff_one_le_mul₀ hp).mpr (not_lt.mp hd)

lemma tail_jet (i k : ℕ) (x : Hy (V 4)) (hx : Ev (x ∈ p.S.band)) :
    JetAt B k (p.A (x 0) * p.S.ρ (sp x) ^ (p.wt i - p.δ))
      (p.tail i ∘ p.S.zoom x) 0 := by
  by_cases hk : k ≤ i
  · refine JetAt.of_bound ((Budget.Bound.const 2).mul_left (.abs .rfl)) ?_
    filter_upwards [h.valid.valid, h.pos, hx] with _ hs hd hx using
      p.tail_jet i hs hd hk hx
  · have hi := tail_jet (i+1) k x hx
    simp only [Data.wt_succ] at hi
    simp only [Data.tail_split _ i]
    refine (((h.term i).band x hx k).add hi).mono (.mul .rfl (.of_le ?_ ?_))
    · filter_upwards [h.valid.valid] with _ hs using Real.rpow_nonneg (hs.ρ_nonneg _) _
    · filter_upwards [h.valid.valid, h.pos, hx] with _ hs hd hx using
        Real.rpow_le_rpow_of_exponent_ge (hs.ρ_pos hx) (hs.ρ_lt_one_band hx).le
          (sub_le_self _ hd.le)
termination_by k - i

lemma tail (i : ℕ) : WPure B p.S p.A (p.wt i) (p.tail i) := by
  simp only [Data.tail_split _ i]
  refine (h.term i).add ⟨fun x hx k => ?_, .of_forall fun h => p.tail_lower _ h⟩
  simpa only [Data.wt_succ] using h.tail_jet (i+1) k x hx

lemma partial_error (i j : ℕ) :
    WPure B p.S p.A (p.wt j) (p.sum - p.u i - p.tail i) := by
  induction i with
  | zero =>
    simp only [Data.sum, add_sub_cancel_left, sub_self]
    exact .zero
  | succ i hi =>
    refine (hi.add (h.error i j)).congr h.valid (.of_forall ?_)
    intro _ x _
    rw [p.tail_split i, Data.inc]
    simp only [Pi.sub_apply, Pi.add_apply]; abel

lemma result (i : ℕ) : WPure B p.S p.A (p.wt i) (p.sum - p.u i) := by
  simpa only [sub_add_cancel] using (h.partial_error i i).add (h.tail i)

end Regular

lemma exists_op : ∃ op : BorelOp E, op.Good := by
  refine ⟨⟨fun S A b δ u => Data.sum ⟨S, A, b, δ, u⟩⟩,
    fun S A b δ u y => Data.slice ⟨S, A, b, δ, u⟩ y, ?_⟩
  intro B S A b δ u hs _ hd hp hu i
  exact Regular.result (B := B) (p := ⟨S, A, b, δ, u⟩) ⟨hs, hd, hp, hu⟩ i

end Borel

public theorem makeBorelAPI : BorelAPI :=
  ⟨fun _ _ _ => Borel.exists_op⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Wedge.makeBorelAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge
