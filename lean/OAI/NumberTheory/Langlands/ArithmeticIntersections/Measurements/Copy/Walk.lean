module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Buy

/-!
# Walking to the destination
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]

lemma telescope_id {a b : ℝ≥0∞} (h : a ≤ b) (c) :
    (a-c) + (b - max a c) = b - c := by
  rcases le_total a c with hac|hac
  · rw [tsub_eq_zero_of_le hac,max_eq_right hac,zero_add]
  rw [max_eq_left hac]
  -- if a=c=∞, tsub∞∞=0. ENNReal explicit.
  by_cases hc : c = ∞
  · subst c; obtain rfl := top_unique hac; simp
  apply (ENNReal.add_left_inj hc).mp
  rw [add_right_comm,tsub_add_cancel_of_le hac,tsub_add_cancel_of_le (hac.trans h),
    add_tsub_cancel_of_le h]

omit [Fact p.Prime] in
lemma telescope (o : Octave p) {u v} (h : target u ≤ target v)
    {g} (mg : Measurable g) :
    loss o u g + loss o v (target u ⊔ g) = loss o v g := by
  unfold loss
  rw [← lintegral_add_left (by fun_prop)]
  simp only [Pi.sup_apply,telescope_id (h _)]

lemma target_nat (v : Plane) (k : ℕ) (q) :
    target (k • v) q = k * target v q := by
  unfold target
  rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

lemma target_succ (v : Plane) (k : ℕ) (q) :
    target ((k+1) • v) q = target (k • v) q + target v q := by
  rw [target_nat,target_nat,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

namespace Plan

variable {X : Type} [Finite X]
variable {N : Type}
variable {w : Window p N} {L : Type} [Finite L] [Nonempty L] {s : w.State L} {x : L → X}
variable {a : Apt N} {t : ℝ} {v : Plane}
local notation "R" => AinfC p
variable {I : Type} [Finite I]
variable (P : Plan p I X)
variable [Nontrivial N] [VerticalSystem]
variable [TestAPI] [DigitLaws]

variable (o : Octave p)

lemma walk (hx : w.Held s (0,t) x)
    {g j} (mg : Measurable g) (mj : Measurable j)
    (hg : ∀ q ∈ o.band, g q ≤ P.floor s a t x q)
    (hj : ∀ q ∈ o.band, j q ≤ P.credit s a t x q) (h : g ≤ j)
    (hs : ∀ q, target v q ≤ ENNReal.ofReal (Real.log p) ∨ j q = g q) (k : ℕ) :
    w.gap s (w.record (a.atTime t (k • v)) (P.letter ∘ x)) ≤
      P.fee * loss o (k • v) g + P.n * loss o (k • v) j := by
  induction k with
  | zero =>
    have h0 := w.held_iff.mp (show w.Held s (0,t) (P.letter ∘ x) from hx.comp P.letter)
    rw [show a.atTime t ((0:ℕ) • v) = (0,t) by simp [Apt.atTime]]
    exact (show w.gap s _ = 0 from h0).le.trans zero_le
  | succ k ih =>
    let s' := s ⊔ w.record (a.atTime t (k • v)) (P.letter ∘ x)
    have ext : w.Free s' s := .of_le le_sup_left
    have hx' := hx.mono ext
    have site q : target (k • v) q ≤ P.floor s' a t x q :=
      P.site hx' (w.held_iff.mpr (.of_le le_sup_right)) q
    have mono : target (k • v) ≤ target ((k+1) • v) := by
      intro q; rw [target_succ]; exact le_self_add
    rw [← telescope o mono mg,← telescope o mono mj,mul_add,mul_add,add_add_add_comm]
    refine (w.gap_triangle s s' _).trans
      (add_le_add ((State.gapLim_sup ..).le.trans ih)
        (P.buy o hx' ((measurable_target _).sup mg) ?_ ?_ (sup_le_sup le_rfl h) ?_))
    · intro q hq
      exact sup_le (site q) ((hg q hq).trans (P.floor_mono hx ext a (o.ne hq)))
    · intro q hq
      exact sup_le ((site q).trans (P.floor_credit ..))
        ((hj q hq).trans (P.credit_mono hx ext a (o.ne hq)))
    · intro q
      simp only [Pi.sup_apply,target_succ]
      exact (hs q).imp
        (fun h => tsub_le_iff_left.mpr (add_le_add le_sup_left h)) (congrArg _)

theorem finish (hx : w.Held s (0,t) x) (a v) :
    w.gap s (w.record (a.atTime t v) (P.letter ∘ x)) ≤
      P.fee * loss o v (P.floor s a t x) + P.n * loss o v (P.credit s a t x) := by
  let g := P.floor s a t x
  let j := P.credit s a t x
  have mg : Measurable g := P.measurable_floor ..
  have mj : Measurable j := P.measurable_credit ..
  have h : g ≤ j := P.floor_credit s a t x
  let u (n : ℕ) := (n : ℝ)⁻¹ • v
  let r n q := if target (u n) q ≤ ENNReal.ofReal (Real.log p) then j q else g q
  have mr n : Measurable (r n) :=
    mj.ite (measurableSet_le (measurable_target _) measurable_const) mg
  have lim : Tendsto (fun n => loss o v (r n)) atTop (𝓝 (loss o v j)) := by
    refine tendsto_lintegral_of_dominated_convergence (target v)
      (fun n => (measurable_target _).sub (mr n))
      (fun _ => .of_forall fun _ => tsub_le_self) (o.target_finite v) (.of_forall fun q => ?_)
    have l : Tendsto (fun n => ⟪u n,q⟫) atTop (𝓝 0) := by
      simp_rw [u,real_inner_smul_left]
      simpa using (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.mul_const ⟪v,q⟫)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l.eventually_le_const (log_pos p)] with n hn
    simp only [r, ite_eq_left (show target (u n) q ≤ _ from ENNReal.ofReal_le_ofReal hn)]
  rw [← nsmul_eq_mul]
  refine ge_of_tendsto ((lim.const_smul P.n).const_add _) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have b := P.walk (a:=a) (v:=u n) o hx mg (mr n) (fun _ _ => le_rfl)
    (fun q _ => by unfold r; split; exact le_rfl; exact h q)
    (fun q => by unfold r; split; exact h q; exact le_rfl)
    (fun q => by unfold r; split; left; assumption; exact .inr rfl) n
  have e : n • u n = v := by
    unfold u
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  rwa [e,← nsmul_eq_mul] at b

theorem save (hx : w.Held s (0,t) x) (a v)
    {Y : Type} [Finite Y] (z : L → Y)
    (hz : ∀ b c, (∀ i, P.y i (x b) = P.y i (x c)) → z b = z c) :
    w.gap s (w.record (a.atTime t v) z) ≤
      ∫⁻ q, P.fee * (target v q - P.floor s a t x q)
        + P.n * (target v q - P.credit s a t x q) ∂o.μ := by
  rw [lintegral_add_left
      (by exact measurable_const.mul ((measurable_target _).sub (P.measurable_floor ..))),
    ← mul_loss _ P.fee_finite, ← mul_loss _ (by simp)]
  refine le_trans (State.gapLim_mono le_rfl ?_) (P.finish o hx a v)
  intro n
  exact Scene.record_le _ _ (fun b c e => hz b c (fun i => congrArg Subtype.val (congrFun e i)))

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
