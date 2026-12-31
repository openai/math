module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Shard

/-!
# Closing the scored wire law

Quantize endpoint scores simultaneously. The corresponding swatch price
is exactly the log-mass formula with the quantized scores; convergence
of normalized counts on each color follows from space bounds. Both
the formula using the actual scores, and the actual reading, are
squeezed within twice the bin size of this swatch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

open scoped Topology
open Tensor (soft wexp wlog)

lemma logmass_mono {h x y : ℝ} (p : 0 < h) (hx : 0 ≤ x) (q : x ≤ y) :
    logmass h x ≤ logmass h y := by
  obtain rfl | h' := hx.eq_or_lt
  · simp [logmass]
  · rw [logmass,logmass,ite_eq_right h'.ne',ite_eq_right (h'.trans_le q).ne',WithBot.coe_le_coe]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log h' q) p.le

lemma logmass_exp {h x : ℝ} (p : 0 < h) (d : ℝ) :
    logmass h (x * Real.exp (d/h)) = logmass h x + ↑d := by
  by_cases hx : x = 0
  · simp [hx,logmass]
  · rw [logmass,logmass,ite_eq_right hx,ite_eq_right (mul_ne_zero hx (Real.exp_ne_zero _)),
      Real.log_mul hx (Real.exp_ne_zero _),Real.log_exp,← WithBot.coe_add]
    congr 1
    field_simp

lemma soft_logmass {h : ℝ} (p : 0 < h) {J : Type}
    (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) :
    soft h (fun j => logmass h (x j)) = logmass h (∑ᶠ j, x j) := by
  have q j : wexp (↑(h⁻¹) * logmass h (x j)) = x j := by
    unfold logmass
    split
    · rw [WithBot.mul_bot (by simp [p.ne']), ‹x j = 0›]; rfl
    · rw [← WithBot.coe_mul, inv_mul_cancel_left₀ p.ne']
      rename_i n
      exact Real.exp_log (lt_of_le_of_ne (hx j) (Ne.symm n))
  rw [soft,ite_eq_left p,finsum_congr q]
  rw [wlog,logmass]
  obtain e|e := (finsum_nonneg hx).eq_or_lt
  · rw [ite_eq_right (not_lt_of_ge e.ge),ite_eq_left e.symm,WithBot.mul_bot (by simp [p.ne'])]
  · rw [ite_eq_left e,ite_eq_right e.ne',WithBot.coe_mul]

variable {s : Scale} (X : Space s)

lemma trapped {f : s.ι → ℝ} {b : ℝ}
    (h : ∀ᶠ n in s.U, f n ∈ Set.Icc 0 b) :
    Tendsto f s.U (𝓝 (s.lim f)) := by
  obtain ⟨x,-,t⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b)).ultrafilter_le_nhds
    (s.U.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨x,t⟩

abbrev ratio (n) := Fintype.card (X.basis n) / (s.K n : ℝ) ^ X.grade

lemma tendsto_ratio : Tendsto (ratio X) s.U (𝓝 X.rank) := by
  obtain ⟨b,h⟩ := X.bound
  refine trapped (b := b) ?_
  filter_upwards [h] with n hn
  unfold ratio
  have := s.K_pos n
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  exact_mod_cast hn

lemma rank_nonneg : 0 ≤ X.rank :=
  ge_of_tendsto' (tendsto_ratio X) (by intro n; unfold ratio; positivity)

abbrev weightSum (h : ℝ) (f : ∀ n, X.basis n → ℝ) (n) :=
  (∑ᶠ x, Real.exp (f n x / h)) / (s.K n : ℝ) ^ X.grade

lemma groups {J : Type} [Finite J] (c : ∀ n, X.basis n → J) (h : ℝ) (v : J → ℝ) :
    Tendsto (weightSum X h (fun n x => v (c n x))) s.U
      (𝓝 (∑ᶠ j, (shard X c j).rank * Real.exp (v j/h))) := by
  classical
  cases nonempty_fintype J
  rw [finsum_eq_sum_of_fintype]
  refine (tendsto_finsetSum _ (fun j _ => (tendsto_ratio (shard X c j)).mul_const _)).congr ?_
  intro n
  rw [weightSum, finsum_eq_sum_of_fintype,
    ← Fintype.sum_fiberwise' (c n) (fun j => Real.exp (v j/h)), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ratio,div_mul_eq_mul_div]

lemma approximate {h : ℝ} (p : 0 < h) (f lo : ∀ n, X.basis n → ℝ)
    {x} (t : Tendsto (weightSum X h lo) s.U (𝓝 x))
    (δ : ℝ) (ok : ∀ᶠ n in s.U, ∀ a, f n a ∈ Set.Icc (lo n a) (lo n a + δ)) :
    logmass h (s.lim (weightSum X h f)) ∈ Set.Icc (logmass h x) (logmass h x + ↑δ) := by
  let A := weightSum X h lo
  let B := weightSum X h f
  let c := Real.exp (δ/h)
  have pos n : 0 ≤ A n :=
    div_nonneg (finsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
  have w : ∀ᶠ n in s.U, A n ≤ B n ∧ B n ≤ A n * c := by
    filter_upwards [ok] with n hn
    unfold A B weightSum
    simp only [div_mul_eq_mul_div,finsum_eq_sum_of_fintype,Finset.sum_mul]
    constructor
    · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (by positivity)
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hn a).1 p.le)
    · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (by positivity)
      unfold c
      rw [ ← Real.exp_add, ← add_div]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hn a).2 p.le)
  have tc := t.mul_const c

  have u : Tendsto B s.U (𝓝 (s.lim B)) := by
    obtain ⟨b,hb⟩ := exists_gt (x*c)
    refine trapped (b := b) ?_
    filter_upwards [w,tc.eventually (gt_mem_nhds hb)] with n hn hz
    exact ⟨(pos n).trans hn.1, hn.2.trans hz.le⟩
  have low := le_of_tendsto_of_tendsto t u (w.mono fun _ h => h.1)
  have nn := ge_of_tendsto' t pos
  refine ⟨logmass_mono p nn low, ?_⟩
  rw [← logmass_exp p]
  exact logmass_mono p (nn.trans low) (le_of_tendsto_of_tendsto u tc (w.mono fun _ h => h.2))

namespace Env

open Analysis.Langlands
open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)

variable {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable (e : Env s F N R g)

lemma fine (X : Space s) (t : ℝ) (v : Scores X) {J : Type} [Finite J]
    (c : ∀ n, X.basis n → J) (l : J → ℝ) {δ}
    (ok : ∀ᶠ n in s.U, ∀ a, v.val n a ∈ Set.Icc (l (c n a)) (l (c n a)+δ)) :
    (varnish X t c v N l).Fine e δ := by
  refine ⟨Ink.slot_permit .., ok.mono fun n hn a => ?_, ok.mono fun n hn a => ?_⟩
  · rw [Bundle.score_leaf]; exact (hn a).1
  · rw [Bundle.score_leaf]; exact (hn a).2

lemma tight {x y : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : EReal, x ∈ Set.Icc z (z+ε) ∧ y ∈ Set.Icc z (z+ε)) : x = y := by
  apply le_antisymm <;> refine Probe.le_add_eps fun ε p => ?_ <;> obtain ⟨z,a,b⟩ := h ε p
  · exact a.2.trans (by gcongr; exact b.1)
  · exact b.2.trans (by gcongr; exact a.1)

theorem wire (X : Space s) (t u : ℝ) (h : t < u) (v w : Scores X) :
    e.reader.wire X t u v w =
      let m := s.lim (weightSum X (u-t) (fun n a => v.val n a + w.val n a))
      if m = 0 then ⊥ else ↑((u-t) * Real.log m) := by
  dsimp only
  set m := s.lim _
  have val : (if m = 0 then ⊥ else (↑((u-t) * Real.log m) : EReal)) =
      wExtend (logmass (u-t) m) := by unfold logmass; split <;> rfl
  rw [val]
  refine tight fun ε p => ?_
  obtain ⟨b⟩ := exists_bins (fun i : Bool => if i then w else v) (half_pos p)
  let l := b.lo false
  let r := b.lo true
  have L := e.fine X t v b.color l (b.good false)
  have R := e.fine X u w b.color r (b.good true)
  refine ⟨_, ⟨Probe.price_mono (e.lower (T := .one) (f := delta X t u v w F N) L R), ?_⟩, ?_⟩
  · have hi := Probe.price_mono (e.upper (e.delta_ok X t u v w h) L R)
    rw [Probe.price_shift,add_halves] at hi
    exact hi
  rw [e.glaze X t u b.color v w h]
  have pos := sub_pos.mpr h
  simp only [← logmass_exp pos]
  rw [soft_logmass pos _ (fun _ => mul_nonneg (rank_nonneg _) (Real.exp_pos _).le)]
  let d j := l j + r j
  have ok : ∀ᶠ n in s.U, ∀ a, v.val n a + w.val n a ∈
      Set.Icc (d (b.color n a)) (d (b.color n a) + ε) := by
    filter_upwards [b.good false,b.good true] with n hl hr a
    refine ⟨add_le_add (hl a).1 (hr a).1,(add_le_add (hl a).2 (hr a).2).trans ?_⟩
    rw [add_add_add_comm,add_halves]
  have pair := approximate X pos _ _ (groups X b.color _ d) ε ok
  refine ⟨wExtend_le.mpr pair.1, (wExtend_le.mpr pair.2).trans ?_⟩
  rw [wExtend_add,wExtend_coe]

end Env
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
