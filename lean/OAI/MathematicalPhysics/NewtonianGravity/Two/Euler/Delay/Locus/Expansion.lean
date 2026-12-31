module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.ChartSpec
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Flow
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic

noncomputable section

open Set
open scoped Real OAI.MathematicalPhysics.NewtonianGravity.FastNormed
open Filter
open scoped Topology ENNReal

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Locus

section

section Dim

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma core {r : ℝ≥0∞} {s : Set E} (hs : r < dimH s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ x ∈ t, ∀ u ∈ 𝓝 x, r < dimH (u ∩ t) := by
  let t := {x ∈ s | ∀ v ∈ 𝓝[s] x, r < dimH v}
  refine ⟨t, fun _ h => h.1, ?_, ?_⟩
  · exact exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hs
  have h : dimH (s \ t) ≤ r := by
    by_contra! hr
    obtain ⟨x, hx, hv⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hr
    exact hx.2 ⟨hx.1, fun v w => hv v (nhdsWithin_mono x sdiff_subset w)⟩
  intro x hx u hu
  have sub : s ∩ u ⊆ u ∩ t ∪ s \ t := by
    intro y hy
    by_cases w : y ∈ t
    · exact Or.inl ⟨hy.2, w⟩
    · exact Or.inr ⟨hy.1, w⟩
  refine lt_of_not_ge fun le => (hx.2 _ (inter_mem_nhdsWithin _ hu)).not_ge
    ((dimH_mono sub).trans ?_)
  rw [dimH_union]; exact max_le le h

private lemma critical {t : Set E} {x : E} {g : E → ℝ} {L : E →L[ℝ] ℝ}
    (hi : ∀ u ∈ 𝓝 x, ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) < dimH (u ∩ t))
    (hg : HasStrictFDerivAt g L x) (hz : ∀ y ∈ t, g y = 0) : L = 0 := by
  by_contra h
  have ne : L.toLinearMap ≠ 0 := fun he => h (ContinuousLinearMap.coe_injective he)
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero ne 1
  change L v = 1 at hv
  obtain ⟨u, hu, w, hw, hdiff⟩ := mem_nhds_prod_iff.mp
    (hg.isLittleO.bound (show 0 < 1 / (2 * ‖v‖ + 1) by est))
  let S := (u ∩ w) ∩ t
  let K := L.toLinearMap.ker
  let p : S → K := fun y => ⟨y - L y • v, by
    change L (y - L y • v) = 0
    rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]⟩
  have hp : AntilipschitzWith 2 p := by
    refine .of_le_mul_dist fun ⟨y, hy⟩ ⟨z, hz'⟩ => ?_
    have hd : ‖g y - g z - L (y-z)‖ ≤ 1 / (2 * ‖v‖ + 1) * ‖y-z‖ :=
      @hdiff (y, z) ⟨hy.1.1, hz'.1.2⟩
    rw [hz _ hy.2, hz _ hz'.2, sub_self, zero_sub, norm_neg] at hd
    rw [NNReal.coe_ofNat]
    change dist y z ≤ 2 * dist (y - L y • v) (z - L z • v)
    rw [dist_eq_norm_sub, dist_eq_norm_sub, sub_sub_sub_comm, ← sub_smul, ← map_sub]
    est [hd]
  apply (hi _ (inter_mem hu hw)).not_ge
  have hK : K ≠ ⊤ := mt LinearMap.ker_eq_top.mp ne
  calc
    dimH S = dimH (univ : Set S) := by
      have e : Isometry ((↑) : S → E) := isometry_subtype_coe
      rw [← e.dimH_image, image_univ, Subtype.range_val]
    _ ≤ dimH (univ : Set K) := hp.dimH_preimage_le univ
    _ ≤ _ := by
      rw [Real.dimH_univ_eq_finrank]
      exact Nat.cast_le.mpr (Nat.le_pred_of_lt (Submodule.finrank_lt hK))

public theorem dim_zero {s : Set E} (hs : Convex ℝ s) {f : E → ℝ}
    (hf : AnalyticOnNhd ℝ f s) {a : E} (ha : a ∈ s) (hne : f a ≠ 0) :
    dimH {x ∈ s | f x = 0} ≤ ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  by_contra! h
  obtain ⟨t, ht, ⟨x, hx⟩, hi⟩ := core h
  let l : ℝ → E := AffineMap.lineMap x a
  have hl (r) : AnalyticAt ℝ l r :=
    (analyticAt_id.smul (analyticAt_const (v := a-x))).add (analyticAt_const (v := x))
  have l0 : l 0 ∈ t := by simpa only [l, AffineMap.lineMap_apply_zero] using hx
  have ord (n : ℕ) {g : E → ℝ} (hg : AnalyticOnNhd ℝ g t) (hz : ∀ y ∈ t, g y = 0) :
      n ≤ analyticOrderAt (g ∘ l) 0 := by
    induction n generalizing g with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      have an := hg _ l0
      apply (analyticOrderAt_deriv_ge_iff (an.comp (hl 0)) (hz _ l0)).mp
      let d y := fderiv ℝ g y (a-x)
      have eq : deriv (g ∘ l) =ᶠ[𝓝 0] d ∘ l := by
        filter_upwards [(hl 0).continuousAt.eventually an.eventually_analyticAt] with r hr
        exact (hr.differentiableAt.hasFDerivAt.comp_hasDerivAt _
          AffineMap.hasDerivAt_lineMap).deriv
      rw [analyticOrderAt_congr eq]
      apply ih
      · exact fun y hy => AnalyticAt.ngClmApply (hg y hy).fderiv analyticAt_const
      · intro y hy
        unfold d
        rw [critical (hi y hy) (hg y hy).hasStrictFDerivAt hz]
        rfl
  have van : f ∘ l =ᶠ[𝓝 0] 0 :=
    analyticOrderAt_eq_top.mp (ENat.eq_top_iff_forall_ge.mpr fun n =>
      ord n (fun y hy => hf y (ht hy).1) fun _ hy => (ht hy).2)
  have an : AnalyticOnNhd ℝ (f ∘ l) (Icc 0 1) :=
    fun r hr => (hf _ (hs.mapsTo_lineMap (ht hx).1 ha hr)).comp (hl r)
  have last : f (l 1) = 0 := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Icc ⟨le_rfl, zero_le_one⟩ van (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  exact hne (by simpa only [l, AffineMap.lineMap_apply_one] using last)

end Dim

/-! ## Applying to the second velocity sum -/

variable (p : PassageSpec) (v : VFiniteSpec) (g : GateSpec)

private def test (q : ℝ × ℝ) :=
  (wedge q.1 q.2).second .A + (wedge q.1 q.2).second .B

private def region : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioi 0

private lemma mem (q : ℝ × ℝ) : q ∈ region ↔ (wedge q.1 q.2).Pos :=
  (pos_wedge ..).symm

include p in
private lemma analytic : AnalyticOnNhd ℝ test region := by
  intro q h
  have hw : AnalyticAt ℝ (fun q : ℝ × ℝ => wedge q.1 q.2) q := by
    refine (analyticAt_pi_iff (f := fun i (r : ℝ × ℝ) => wedge r.1 r.2 i)).mpr ?_
    intro i
    have hi : AnalyticAt ℝ id q := analyticAt_id
    fin_cases i
    exacts [(AnalyticAt.ngFst hi), analyticAt_const.sub (AnalyticAt.ngFst hi), (AnalyticAt.ngSnd hi)]
  exact ((p.analytic_second ((mem q).mp h) .A).comp (f := fun r : ℝ × ℝ => wedge r.1 r.2) hw).add
    ((p.analytic_second ((mem q).mp h) .B).comp (f := fun r : ℝ × ℝ => wedge r.1 r.2) hw)

private lemma speed_nonneg (m : Wedge) : 0 ≤ speedUnit m := by
  unfold speedUnit scale Wedge.bStar rad clk
  positivity

private lemma positive {a c : ℝ} (h : 0 < s (wedge a c)) : 0 < test (a, c) :=
  pos_of_mul_pos_right h (speed_nonneg _)

private lemma negative {a c : ℝ} (h : s (wedge a c) < 0) : test (a, c) < 0 :=
  lt_of_not_ge fun hn => h.not_ge (mul_nonneg (speed_nonneg _) hn)

include g in
private lemma locus_mem {a c : ℝ} (hm : (wedge a c).Ordered)
    (h : test (a, c) = 0) : (a, c) ∈ locus :=
  ⟨hm, (g.exceptional_iff hm).mpr h⟩

include p in
private lemma cont {a c : ℝ} (hm : (wedge a c).Ordered) :
    ContinuousAt (fun a => test (a, c)) a :=
  (analytic p _ ((mem (a, c)).mpr hm.pos)).continuousAt.comp (f := fun x => (x, c))
    (continuousAt_id.prodMk_nhds continuousAt_const)

include p g in
public lemma find_root {a b c : ℝ} (hab : a ≤ b)
    (ord : ∀ x ∈ Icc a b, (wedge x c).Ordered)
    (ha : 0 < s (wedge a c)) (hb : s (wedge b c) < 0) :
    ∃ x, (x, c) ∈ locus := by
  have h : ContinuousOn (fun x => test (x, c)) (Icc a b) :=
    fun x hx => (cont p (ord x hx)).continuousWithinAt
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc' hab h ⟨(negative hb).le, (positive ha).le⟩
  exact ⟨x, locus_mem g (ord x hx) hx'⟩

private def a₀ : ℝ := 511/1024

private lemma a_mem : a₀ ∈ Ioo 0 (1/2) := by
  unfold a₀; constructor <;> est

include v in
private lemma signs :
    ∃ l m u, 1 ≤ l ∧ l ≤ m ∧ m ≤ u ∧
      0 < test (a₀, l) ∧ test (a₀, m) < 0 ∧ 0 < test (a₀, u) := by
  let c (d : ℝ) := cDelta a₀ (d^4) / (d^4)^3
  have hc : 1 ≤ c (3/4) ∧ c (3/4) ≤ c (5/8) ∧ c (5/8) ≤ c (1/4) := by
    norm_num [c, a₀, cDelta]
  exact ⟨_, _, _, hc.1, hc.2.1, hc.2.2,
    positive v.signs.2.2, negative v.signs.2.1, positive v.signs.1⟩

include p v g

public lemma two :
    ∀ᶠ a : ℝ in 𝓝 (511/1024), ∃ c₁ c₂, c₁ ≠ c₂ ∧ (a, c₁) ∈ locus ∧ (a, c₂) ∈ locus := by
  obtain ⟨l, m, u, hl, hm, hu, sl, sm, su⟩ := signs v
  have C {x : ℝ} (hx : 1 ≤ x) := cont p (ordered_wedge a_mem.1 a_mem.2.le hx)
  filter_upwards [isOpen_Ioo.mem_nhds a_mem,
      (C hl).eventually (lt_mem_nhds sl),
      (C (hl.trans hm)).eventually (gt_mem_nhds sm),
      (C ((hl.trans hm).trans hu)).eventually (lt_mem_nhds su)] with a ha al am au
  have ord {x} (hx : l ≤ x) := ordered_wedge ha.1 ha.2.le (hl.trans hx)
  have H {x y} (hx : l ≤ x) : ContinuousOn (fun c => test (a, c)) (Icc x y) :=
    fun c hc => ((analytic p _ ((mem (a, c)).mpr (ord (hx.trans hc.1)).pos)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨b, hb, hb'⟩ := intermediate_value_Ioo' hm (H le_rfl) ⟨am, al⟩
  obtain ⟨c, hc, hc'⟩ := intermediate_value_Ioo hu (H hm) ⟨am, au⟩
  exact ⟨b, c, (hb.2.trans hc.1).ne, locus_mem g (ord hb.1.le) hb',
    locus_mem g (ord (hm.trans hc.1.le)) hc'⟩

public lemma dim : dimH locus = 1 := by
  apply le_antisymm
  · obtain ⟨l, _, _, hl, _, _, sl, _⟩ := signs v
    have sub : locus ⊆ {x ∈ region | test x = 0} :=
      fun x hx => ⟨(mem x).mpr hx.1.pos, (g.exceptional_iff hx.1).mp hx.2⟩
    apply (dimH_mono sub).trans
    have cv : Convex ℝ region := (convex_Ioo _ _).prod (convex_Ioi _)
    have anchor := (mem (a₀, l)).mpr (ordered_wedge a_mem.1 a_mem.2.le hl).pos
    simpa using dim_zero cv (analytic p) anchor sl.ne'
  · let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
    have proj : π₁ '' locus ∈ 𝓝 a₀ := (two p v g).mono fun x hx => by
      obtain ⟨b, _, _, hb, _⟩ := hx
      exact ⟨(x, b), hb, rfl⟩
    have le := π₁.lipschitzWith.dimH_image_le locus
    rw [Real.dimH_of_mem_nhds proj, Module.finrank_self, Nat.cast_one] at le
    exact le

end

@[expose] public section

variable {α β : Type*} {d : α → α → ℝ} {f g : α → ℝ}

def Bd (f : α → ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x, |f x| ≤ C

/-- Bounded below by a positive constant. -/
def Away (f : α → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ f x

structure Stable (d : α → α → ℝ) (f : α → ℝ) : Prop where
  bd : Bd f
  lip : ∃ C : ℝ, 0 < C ∧ ∀ x y, |f x - f y| ≤ C * |d x y|

namespace Bd

lemma mk (K : ℝ) (h : ∀ x, |f x| ≤ K) : Bd f :=
  ⟨max K 1, lt_max_of_lt_right zero_lt_one, fun x => (h x).trans (le_max_left ..)⟩

lemma const (c : ℝ) : Bd (fun _ : α => c) :=
  mk |c| fun _ => le_rfl

lemma pull (hf : Bd f) (p : β → α) : Bd (fun x => f (p x)) :=
  let ⟨C, h, h'⟩ := hf
  ⟨C, h, fun _ => h' _⟩

lemma mono (hf : Bd f) (le : ∀ x, |g x| ≤ |f x|) : Bd g :=
  let ⟨C, h, h'⟩ := hf
  ⟨C, h, fun x => (le x).trans (h' x)⟩

lemma congr (hf : Bd f) (eq : ∀ x, g x = f x) : Bd g := funext eq ▸ hf

lemma neg (hf : Bd f) : Bd (fun x => -f x) :=
  hf.mono (fun x => (abs_neg (f x)).le)

lemma add (hf : Bd f) (hg : Bd g) : Bd (fun x => f x + g x) :=
  let ⟨C, _, h⟩ := hf
  let ⟨D, _, k⟩ := hg
  mk (C+D) fun x => (abs_add_le ..).trans (add_le_add (h x) (k x))

lemma mul (hf : Bd f) (hg : Bd g) : Bd (fun x => f x * g x) :=
  let ⟨C, hc, h⟩ := hf
  let ⟨D, _, k⟩ := hg
  mk (C*D) fun x => (abs_mul ..).trans_le (mul_le_mul (h x) (k x) (abs_nonneg _) hc.le)

lemma pow (hf : Bd f) (n : ℕ) : Bd (fun x => f x ^ n) := by
  induction n with
  | zero => exact (const 1).congr fun _ => pow_zero _
  | succ n ih => exact (ih.mul hf).congr fun _ => pow_succ ..

end Bd

namespace Away

lemma const {c : ℝ} (hc : 0 < c) : Away (fun _ : α => c) := ⟨c, hc, fun _ => le_rfl⟩

lemma pos (hf : Away f) (x : α) : 0 < f x :=
  let ⟨_, h, h'⟩ := hf
  h.trans_le (h' x)

lemma ne (hf : Away f) (x : α) : f x ≠ 0 := (hf.pos x).ne'

lemma pull (hf : Away f) (p : β → α) : Away (fun x => f (p x)) :=
  let ⟨c, h, h'⟩ := hf
  ⟨c, h, fun _ => h' _⟩

lemma mono (hf : Away f) (le : ∀ x, f x ≤ g x) : Away g :=
  let ⟨c, h, h'⟩ := hf
  ⟨c, h, fun x => (h' x).trans (le x)⟩

lemma mul (hf : Away f) (hg : Away g) : Away (fun x => f x * g x) :=
  let ⟨c, hc, h⟩ := hf
  let ⟨e, he, k⟩ := hg
  ⟨c*e, mul_pos hc he, fun x =>
    mul_le_mul (h x) (k x) he.le (hc.le.trans (h x))⟩

lemma div (hf : Away f) (hg : Bd g) (pos : ∀ x, 0 < g x) :
    Away (fun x => f x / g x) :=
  let ⟨c, hc, h⟩ := hf
  let ⟨C, hC, k⟩ := hg
  ⟨c/C, div_pos hc hC, fun x =>
    div_le_div₀ (hc.le.trans (h x)) (h x) (pos x) ((le_abs_self _).trans (k x))⟩

lemma pow (hf : Away f) (n : ℕ) : Away (fun x => f x ^ n) :=
  let ⟨c, hc, h⟩ := hf
  ⟨c^n, pow_pos hc _, fun x => pow_le_pow_left₀ hc.le (h x) n⟩

lemma sqrt (hf : Away f) : Away (fun x => √(f x)) :=
  let ⟨c, hc, h⟩ := hf
  ⟨√c, Real.sqrt_pos.mpr hc, fun x => Real.sqrt_le_sqrt (h x)⟩

lemma rpow (hf : Away f) {r : ℝ} (hr : 0 ≤ r) : Away (fun x => f x ^ r) :=
  let ⟨c, hc, h⟩ := hf
  ⟨c ^ r, Real.rpow_pos_of_pos hc _, fun x => Real.rpow_le_rpow hc.le (h x) hr⟩

end Away

namespace Stable

lemma of (hf : Bd f) (K : ℝ) (h : ∀ x y, |f x - f y| ≤ K * |d x y|) : Stable d f :=
  ⟨hf, max K 1, lt_max_of_lt_right zero_lt_one, fun x y =>
    (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))⟩

lemma const (c : ℝ) : Stable d (fun _ => c) :=
  of (.const c) 0 fun _ _ => by simp

lemma congr (hf : Stable d f) (eq : ∀ x, g x = f x) : Stable d g := funext eq ▸ hf

lemma pull (hf : Stable d f) {e : β → β → ℝ} (p : β → α)
    (h : ∀ x y, |d (p x) (p y)| ≤ |e x y|) :
    Stable e (fun x => f (p x)) :=
  let ⟨K, hk, k⟩ := hf.lip
  of (hf.bd.pull p) K fun x y =>
    (k _ _).trans (mul_le_mul_of_nonneg_left (h x y) hk.le)

lemma neg (hf : Stable d f) : Stable d (fun x => -f x) := by
  obtain ⟨K, _, k⟩ := hf.lip
  apply of hf.bd.neg K
  intro x y
  rw [neg_sub_neg, abs_sub_comm]
  exact k x y

lemma add (hf : Stable d f) (hg : Stable d g) :
    Stable d (fun x => f x + g x) := by
  obtain ⟨K, _, k⟩ := hf.lip
  obtain ⟨L, _, l⟩ := hg.lip
  apply of (hf.bd.add hg.bd) (K+L)
  intro x y
  rw [add_mul, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (k x y) (l x y))

lemma sub (hf : Stable d f) (hg : Stable d g) : Stable d (fun x => f x - g x) :=
  (hf.add hg.neg).congr fun _ => sub_eq_add_neg ..

lemma mul (hf : Stable d f) (hg : Stable d g) : Stable d (fun x => f x * g x) := by
  obtain ⟨K, _, k⟩ := hf.lip
  obtain ⟨L, _, l⟩ := hg.lip
  obtain ⟨C, _, h⟩ := hf.bd
  obtain ⟨D, _, j⟩ := hg.bd
  apply of (hf.bd.mul hg.bd) (C*L + D*K)
  intro x y
  est [k x y, l x y, h x, j y]

lemma pow (hf : Stable d f) (n : ℕ) : Stable d (fun x => f x ^ n) := by
  induction n with
  | zero => exact (const 1).congr fun _ => pow_zero _
  | succ n ih => exact (ih.mul hf).congr fun _ => pow_succ ..

lemma rpow (hf : Stable d f) (away : Away f) (r : ℝ) : Stable d (fun x => f x ^ r) := by
  obtain ⟨c, hc, h⟩ := away
  obtain ⟨C, _, h'⟩ := hf.bd
  obtain ⟨K, _, k⟩ := hf.lip
  have mem (x) : f x ∈ Icc c C := ⟨h x, (le_abs_self _).trans (h' x)⟩
  have cd : ContDiffOn ℝ 1 (fun x => x ^ r) (Icc c C) :=
    contDiffOn_id.rpow contDiffOn_const fun _ hx => (hc.trans_le hx.1).ne'
  obtain ⟨B, b⟩ := isCompact_Icc.exists_bound_of_continuousOn cd.continuousOn
  obtain ⟨L, l⟩ := cd.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  apply of (.mk B fun x => b _ (mem x)) (L*K)
  intro x y
  rw [mul_assoc]
  exact (l.dist_le_mul _ (mem x) _ (mem y)).trans
    (mul_le_mul_of_nonneg_left (k x y) L.coe_nonneg)

lemma sqrt (hf : Stable d f) (away : Away f) : Stable d (fun x => √(f x)) :=
  (hf.rpow away _).congr fun _ => Real.sqrt_eq_rpow _

lemma inv (hf : Stable d f) (away : Away f) : Stable d (fun x => (f x)⁻¹) :=
  (hf.rpow away (-1)).congr fun _ => (Real.rpow_neg_one _).symm

lemma div (hf : Stable d f) (hg : Stable d g) (away : Away g) :
    Stable d (fun x => f x / g x) :=
  (hf.mul (hg.inv away)).congr fun _ => div_eq_mul_inv ..

lemma div_const (hf : Stable d f) (c : ℝ) : Stable d (fun x => f x / c) :=
  (hf.mul (.const c⁻¹)).congr fun _ => div_eq_mul_inv ..

/-- A bounded ratio becomes Lipschitz once multiplied by another
numerator of the same size. -/
lemma ratio_mul {z : α → ℝ} (hf : Stable d f) (hg : Stable d g) (hz : Stable d z)
    (hne : ∀ x, z x ≠ 0) (bf : Bd (fun x => f x / z x)) (bg : Bd (fun x => g x / z x)) :
    Stable d (fun x => f x / z x * g x) := by
  have bd := bf.mul hg.bd
  obtain ⟨C, hc, c⟩ := bf
  obtain ⟨D, hd, j⟩ := bg
  obtain ⟨K, _, k⟩ := hf.lip
  obtain ⟨L, _, l⟩ := hg.lip
  obtain ⟨M, _, m⟩ := hz.lip
  apply of bd (C*L + D*(K+C*M))
  intro x y
  have eq : f x / z x * g x - f y / z y * g y =
      f x / z x * (g x - g y) +
        g y / z y * ((f x - f y) - f x / z x * (z x - z y)) := by
    est [hne x, hne y]
  rw [eq, add_mul, mul_assoc, mul_assoc, add_mul, mul_assoc]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  refine add_le_add (mul_le_mul (c x) (l x y) (abs_nonneg _) hc.le)
    (mul_le_mul (j y) ?_ (abs_nonneg _) hd.le)
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (k x y) (mul_le_mul (c x) (m x y) (abs_nonneg _) hc.le)

end Stable

end

@[expose] public section

/-- One physical mass point in the small rectangle, with tour. -/
structure Point extends Param ℝ where
  c : ℝ
  ha : a ∈ Icc (63/128) (1/2)
  δ_small : δ ≤ 1 / 2^40
  δ_eq : δ = delta (wedge a c)
  order : (wedge a c).Ordered
  tour : Tour toParam
  ready : toParam.Ready
  valid : tour.Valid
  bounds : tour.Bounds
  tracks : tour.Tracks (wedge a c)
  speed : speedUnit (wedge a c) = toParam.lambda * toParam.γ

namespace Point

variable (p : Point)

def wed := wedge p.a p.c
def x := p.δ ^ (1/12 : ℝ)
def gap (q : Point) := |p.a - q.a| + |p.x - q.x|

end Point

structure Expansion : Prop where
  coeff_lip : Stable Point.gap (fun p : Point => coeff p.wed)
  sharp : ∃ E : Point → ℝ, Bd E ∧ ∀ p : Point,
    s p.wed = 4 * (1/2 - p.a) + p.x^20 * (coeff p.wed + p.x^4 * E p)
  coarse : ∃ R : Point → ℝ, Stable Point.gap R ∧ ∀ p : Point,
    s p.wed = 4 * (1/2 - p.a) + p.x * R p

namespace Point
variable (p : Point)

lemma ordered : p.wed.Ordered := p.order

lemma a_m : Delay.a p.wed = p.a := a_wedge ..
lemma b_m : Delay.b p.wed = p.b := b_wedge ..
lemma real : Realizes p.wed p.toParam := ⟨p.ordered, p.a_m.symm, p.δ_eq⟩
lemma δ_pos : 0 < p.δ := p.real.δ_pos
lemma δ_le : p.δ ≤ 1/10000 := p.δ_small.trans (by norm_num)

lemma x_pos : 0 < p.x := Real.rpow_pos_of_pos p.δ_pos _
lemma x_le : p.x ≤ 1 := Real.rpow_le_one p.δ_pos.le (by est [p.δ_le]) (by est)

lemma x_pow : p.x ^ 12 = p.δ := by
  rw [x, ← Real.rpow_mul_natCast p.δ_pos.le]
  norm_num

lemma a_stable : Stable gap (fun p : Point => p.a) := by
  apply Stable.of (.mk 1 fun p => by est [p.ha.1, p.ha.2]) 1
  intro p q
  unfold gap; est

lemma b_stable : Stable gap (fun p : Point => p.b) :=
  (.const 1 : Stable gap _).sub a_stable

lemma x_stable : Stable gap (fun p : Point => p.x) := by
  apply Stable.of (.mk 1 fun p => by est [p.x_pos, p.x_le]) 1
  intro p q
  unfold gap; est

lemma δ_stable : Stable gap (fun p : Point => p.δ) :=
  (x_stable.pow 12).congr fun p => p.x_pow.symm

/-- Compactified c. -/
def compact := cDelta p.a p.δ

lemma mass_eq : p.c * p.δ ^ 3 = p.compact := p.real.cDelta_wedge

lemma compact_lower : 1/4 ≤ p.compact := by
  unfold compact cDelta; est [p.ha.1, p.ha.2, p.δ_pos, p.δ_le]

lemma compact_stable : Stable gap (fun p : Point => p.compact) := by
  have one : Stable gap (fun _ : Point => 1) := .const _
  have two : Stable gap (fun _ : Point => 2) := .const _
  have d := δ_stable
  have j := one.sub d
  exact (((j.pow 3).mul (one.add ((a_stable.mul d).mul (one.add d)))).sub
    (b_stable.mul (d.pow 3))).div (one.add (j.mul (two.sub d)))
    ⟨1, zero_lt_one, fun p => by est [p.δ_le]⟩

end Point

end

/-! ## Existence and uniqueness -/

private def y (c : ℝ) := (3*c) ^ (-(1/36) : ℝ)
private def H (p : Point) := (3*p.compact) ^ (1/36 : ℝ)

private lemma H_stable : Stable Point.gap H :=
  ((Stable.const 3).mul Point.compact_stable).rpow
    ⟨1/2, by est, fun p => by est [p.compact_lower]⟩ _

private lemma y_zero : Tendsto y atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by est : (0 : ℝ) < 1/36)).comp
    (tendsto_id.const_mul_atTop (by est : (0 : ℝ) < 3))

private lemma x_eq (p : Point) : p.x = y p.c * H p := by
  have hc : 0 < 3*p.c := mul_pos (by norm_num) (p.order.pos 2)
  rw [Point.x, y, H, ← p.mass_eq, ← mul_assoc, Real.mul_rpow hc.le
    (pow_nonneg p.δ_pos.le _)]
  rw [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul,
    ← Real.rpow_natCast_mul p.δ_pos.le]
  norm_num

private lemma point_exists (h : SmallSpec) {a c : ℝ}
    (ho : (wedge a c).Ordered) (ha : a ∈ Icc (63/128) (1/2))
    (hd : delta (wedge a c) ≤ 1 / 2^40) :
    ∃ p : Point, p.a = a ∧ p.c = c := by
  let s : Param ℝ := ⟨a, delta (wedge a c)⟩
  have real : Realizes (wedge a c) s := ⟨ho, (a_wedge ..).symm, rfl⟩
  obtain ⟨ready, t, v, b, tr, _⟩ := h.tour real ha.1 hd
  exact ⟨⟨s, c, ha, hd, rfl, ho, t, ready, v, b, tr, h.speed real⟩, rfl, rfl⟩

private lemma physical (h : SmallSpec) :
    ∀ᶠ c : ℝ in atTop, ∀ a ∈ Icc (63/128) (1/2),
      ∃ p : Point, p.a = a ∧ p.c = c := by
  let k : ℝ := 1/2^40
  have hk : 0 < k := by unfold k; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (4/k^3)]
    with c hc hc'
  intro a ha
  have ord := ordered_wedge (by est [ha.1]) ha.2 hc
  let p : Param ℝ := ⟨a, delta (wedge a c)⟩
  have real : Realizes (wedge a c) p := ⟨ord, (a_wedge ..).symm, rfl⟩
  have le : c * p.δ^3 ≤ 4 := by
    rw [real.cDelta_wedge]; unfold cDelta; est [real.a_pos, real.a_half, real.δ_pos, real.δ_lt]
  exact point_exists h ord ha (show p.δ ≤ k by est [le, hk, hc, hc'])

private lemma coeff_mem (v : VFiniteSpec) (p : Point) :
    coeff p.wed ∈ Icc (-35/64) (-25/64) :=
  v.small p.ordered (by rw [p.a_m]; exact p.ha.1) (p.δ_eq ▸ p.δ_small)

private lemma small {R : Point → ℝ} (b : Bd R) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ c in atTop, ∀ p : Point, p.c = c → |p.x * R p| < r := by
  obtain ⟨C, _, h⟩ := H_stable.bd.mul b
  have l : Tendsto (fun c => |y c| * C) atTop (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using y_zero.abs.mul_const C
  filter_upwards [l.eventually (gt_mem_nhds hr)] with c hc p hp
  rw [x_eq, hp, mul_assoc, abs_mul]
  exact (mul_le_mul_of_nonneg_left (h p) (abs_nonneg _)).trans_lt hc

private lemma exists_root (e : Expansion) (h : SmallSpec)
    (pa : PassageSpec) (v : VFiniteSpec) (g : GateSpec) :
    ∀ᶠ c : ℝ in atTop, ∃ a, (a, c) ∈ locus := by
  obtain ⟨R, b, eq⟩ := e.coarse
  obtain ⟨E, b', eq'⟩ := e.sharp
  have b'' := (Point.x_stable.bd.pow 3).mul b'
  filter_upwards [eventually_ge_atTop (1 : ℝ), physical h,
      small b.bd (by est : (0 : ℝ) < 1/32), small b'' (by est : (0 : ℝ) < 1/4)]
    with c hc hp hR hE
  have le : (63/128:ℝ) ≤ 1/2 := by est
  refine find_root pa g le (fun a ha => ordered_wedge (by est [ha.1]) ha.2 hc) ?_ ?_
  · obtain ⟨p, ha, hc⟩ := hp _ ⟨le_rfl, le⟩
    rw [← ha, ← hc]
    change 0 < s p.wed
    rw [eq, ha]
    est [hR p hc]
  · obtain ⟨p, ha, hc⟩ := hp _ ⟨le, le_rfl⟩
    rw [← ha, ← hc]
    change s p.wed < 0
    rw [eq', ha, sub_self, mul_zero, zero_add]
    apply mul_neg_of_pos_of_neg (pow_pos p.x_pos _)
    est [hE p hc, (coeff_mem v p).2]

private lemma cover (h : SmallSpec) (v : VFiniteSpec) (g : GateSpec) :
    ∀ᶠ c : ℝ in atTop, ∀ a, (a, c) ∈ locus →
      ∃ p : Point, p.a = a ∧ p.c = c ∧ s p.wed = 0 := by
  filter_upwards [physical h] with c hc a ha
  have ord : (wedge a c).Ordered := ha.1
  have hs := (g.exceptional_iff ord).mp ha.2
  obtain ⟨_, d⟩ := v.exists_inDelay ord.pos .A
  obtain ⟨_, d'⟩ := v.exists_inDelay ord.pos .B
  have lo := (v.bounds ord hs d d').1
  rw [a_wedge] at lo
  have hi : a ≤ 1 - a := ord.ab
  obtain ⟨p, rfl, rfl⟩ := hc a ⟨lo.le, by est [hi]⟩
  exact ⟨p, rfl, rfl, by rw [s, Point.wed, hs, mul_zero]⟩

private lemma unique (e : Expansion) :
    ∀ᶠ c : ℝ in atTop, ∀ p q : Point, p.c = c → q.c = c →
      s p.wed = 0 → s q.wed = 0 → p.a = q.a := by
  obtain ⟨R, b, eq⟩ := e.coarse
  let F := fun p => H p * R p / 4
  obtain ⟨C, _, hC⟩ := (show Stable Point.gap F from
    (H_stable.mul b).div_const 4).lip
  obtain ⟨D, _, hD⟩ := H_stable.lip
  have l : Tendsto (fun c => |y c| * (C+D)) atTop (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using y_zero.abs.mul_const (C+D)
  filter_upwards [l.eventually (gt_mem_nhds zero_lt_one)] with c hc p q pc qc ps qs
  have aeq (r : Point) (rc : r.c = c) (rs : s r.wed = 0) : r.a = 1/2 + y c * F r := by
    rw [eq, x_eq, rc] at rs
    unfold F; est [rs]
  have gap : p.gap q = |y c| * (|F p - F q| + |H p - H q|) := by
    rw [Point.gap, aeq p pc ps, aeq q qc qs, add_sub_add_left_eq_sub, ← mul_sub,
      x_eq p, x_eq q, pc, qc, ← mul_sub, abs_mul, abs_mul, ← mul_add]
  have le : p.gap q ≤ |y c| * (C+D) * |p.gap q| := by
    apply gap.trans_le
    rw [mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hC p q) (hD p q)) (abs_nonneg _)
  change |y c| * (C+D) < 1 at hc
  unfold Point.gap at le
  est [le, hc]

/-! ## The coefficient up to δ = 0 -/

private lemma extend_coeff (e : Expansion) (h : SmallSpec) (v : VFiniteSpec) :
    ∃ C, IsCoeff C ∧ ∀ p : Point, C (p.a, p.δ) = coeff p.wed := by
  let loc := fun p : Point => (p.a, p.x)
  let f := fun z : ℝ × ℝ => coeff (wedgeAt z.1 (z.2 ^ 12))
  have eq (p : Point) : f (loc p) = coeff p.wed := by
    change coeff (wedgeAt p.a (p.x ^ 12)) = _
    rw [p.x_pow, wedgeAt, ← p.real.cDelta_wedge, mul_div_cancel_right₀ _ (pow_pos p.δ_pos _).ne']
    rfl
  obtain ⟨K, pos, lip⟩ := e.coeff_lip.lip
  have hf : LipschitzOnWith ⟨K*2, by positivity⟩ f (range loc) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    rw [eq, eq, Real.dist_eq]
    apply (lip p q).trans
    change _ ≤ K*2 * dist (p.a,p.x) (q.a,q.x)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ pos.le
    simp only [Point.gap, Prod.dist_eq, Real.dist_eq]
    est
  obtain ⟨g, gl, ge⟩ := hf.extend_real
  let C := fun z : ℝ × ℝ => max (-35/64) (min (-25/64) (g (z.1, z.2 ^ (1/12 : ℝ))))
  have ce (p : Point) : C (p.a, p.δ) = coeff p.wed := by
    change max _ (min _ (g (loc p))) = _
    rw [← ge (mem_range_self _), eq, min_eq_right (coeff_mem v p).2,
      max_eq_right (coeff_mem v p).1]
  refine ⟨C, ⟨?_, fun z => ⟨le_max_left .., max_le (by est) (min_le_left ..)⟩, ?_⟩, ce⟩
  · exact continuous_const.max (continuous_const.min (gl.continuous.comp
      (continuous_fst.prodMk (continuous_snd.rpow_const fun _ => .inr (by est)))))
  · intro a δ ha hd
    have hp := realizes_wedgeAt (p := ⟨a,δ⟩)
      (show a ∈ Ioc _ _ from ⟨by est [ha.1], ha.2⟩) ⟨hd.1, hd.2.trans (by norm_num)⟩
    have d : delta (wedgeAt a δ) = δ := hp.δ_eq.symm
    refine ⟨hp.ordered, d, ?_⟩
    have all {a c : ℝ} (ho : (wedge a c).Ordered) (ha : a ∈ Icc (63/128) (1/2))
        (hd : delta (wedge a c) ≤ 1 / 2^40) :
        C (a, delta (wedge a c)) = coeff (wedge a c) := by
      obtain ⟨p,rfl,rfl⟩ := point_exists h ho ha hd
      rw [← p.δ_eq]
      exact ce p
    nth_rw 1 [← d]
    exact all hp.ordered ha (d.trans_le hd.2)

private lemma asymptotic (e : Expansion) (h : SmallSpec) (v : VFiniteSpec) (q : ℝ → Point)
    (hq : ∀ᶠ c in atTop, (q c).c = c ∧ s (q c).wed = 0) :
    ∃ κ ∈ Ioo (3/32) (9/64),
      Tendsto (fun c => (1/2 - (q c).a) * (3*c) ^ (5/9 : ℝ)) atTop (𝓝 κ) ∧
      ∃ C, IsCoeff C ∧ κ = -C (1/2, 0) / 4 := by
  have hz {f : Point → ℝ} (hf : Bd f) :
      Tendsto (fun c => (q c).x * f (q c)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [small hf hε, hq] with c hc h
    rw [Real.dist_eq, sub_zero]
    exact hc _ h.1
  have x : Tendsto (fun c => (q c).x) atTop (𝓝 0) := by
    simpa only [mul_one] using hz (.const 1)
  have a : Tendsto (fun c => (q c).a) atTop (𝓝 (1/2)) := by
    obtain ⟨R, hR, eq⟩ := e.coarse
    have h := tendsto_const_nhds (x := (1/2:ℝ)) |>.add ((hz hR.bd).div_const 4)
    rw [zero_div, add_zero] at h
    refine h.congr' (hq.mono ?_)
    intro c hc
    dsimp only
    est [hc.2, eq (q c)]
  have d : Tendsto (fun c => (q c).δ) atTop (𝓝 0) := by
    simpa only [Point.x_pow, zero_pow (by decide : (12:ℕ) ≠ 0)] using x.pow 12
  obtain ⟨C, spec, eqC⟩ := extend_coeff e h v
  have l : Tendsto (fun c => coeff (q c).wed) atTop (𝓝 (C (1/2, 0))) :=
    (spec.continuous.continuousAt.tendsto.comp (a.prodMk_nhds d)).congr fun c => eqC (q c)
  have hC := spec.bounds (1/2, 0)
  refine ⟨-C (1/2, 0)/4, ⟨by est [hC.2], by est [hC.1]⟩, ?_, C, spec, rfl⟩
  have hH : Tendsto (fun c => H (q c)) atTop (𝓝 1) := by
    have t : Tendsto (fun c => 3 * (q c).compact) atTop (𝓝 (3 * cDelta (1/2) 0)) := by
      have one : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have two : Tendsto (fun _ : ℝ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
      have j := one.sub d
      exact (((j.pow 3).mul (one.add ((a.mul d).mul (one.add d)))).sub
        ((one.sub a).mul (d.pow 3)) |>.div (one.add (j.mul (two.sub d))) (by est)).const_mul 3
    rw [show 3 * cDelta (1/2) 0 = 1 by unfold cDelta; est] at t
    simpa only [Real.one_rpow, H] using t.rpow_const (p := 1/36) (Or.inl one_ne_zero)
  obtain ⟨E, b, eq⟩ := e.sharp
  have t := ((hH.pow 20).mul (l.add (hz ((Point.x_stable.bd.pow 3).mul b)))).neg.div_const 4
  rw [one_pow, add_zero, one_mul] at t
  apply t.congr'
  filter_upwards [hq, eventually_gt_atTop 0] with c hc pos
  have power : (q c).x ^ 20 * (3*c) ^ (5/9:ℝ) = H (q c) ^ 20 := by
    have hp : 0 < 3*c := by est [pos]
    rw [x_eq, hc.1, mul_pow, mul_comm ((y c)^20), mul_assoc, y,
      ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    norm_num
  rw [← power, ← mul_assoc (q c).x, ← pow_succ' (q c).x 3]
  have z := hc.2
  rw [eq] at z
  rw [mul_right_comm, (eq_neg_of_add_eq_zero_right z)]
  est

/-! ## Interpretation for general masses

At q = 0 a simultaneous rescaling of all masses doesn't change the
shape flow. Thus exceptional membership really depends just on the
ratios, as implicit in V. -/

private lemma rescale {m n : Wedge} {k : ℝ} (hk : 0 < k)
    (h : ∀ i, m i = k * n i) (hm : m.Pos) (hn : n.Pos) :
    m.Exceptional ↔ n.Exceptional := by
  let s := √k
  let F := k^2 * s
  have s_pos : 0 < s := Real.sqrt_pos_of_pos hk
  have F_pos : 0 < F := mul_pos (pow_pos hk 2) s_pos

  have al : m.alpha = n.alpha := by
    unfold Wedge.alpha
    simp only [h]
    congr 2
    rw [← mul_add, ← mul_add, mul_mul_mul_comm k _ k, mul_mul_mul_comm k _ k,
      mul_div_mul_left _ _ (mul_pos hk hk).ne']
  have reg : m.reg = n.reg := by funext _; simp only [Wedge.reg, al]
  have ang (D) : m.ang D = n.ang D := by funext _; cases D <;> simp only [Wedge.ang, al]
  have mu (D) : √(m.mu D) = s * √(n.mu D) := by
    rw [show m.mu D = k * n.mu D from ?_, Real.sqrt_mul hk.le]
    simp only [Wedge.mu, Wedge.mass, h]
    rw [← mul_add, mul_mul_mul_comm k _ k, mul_assoc, mul_div_mul_left _ _ hk.ne', mul_div_assoc]
  have gap (D θ) : m.gap D θ = n.gap D θ / s := by
    rw [Wedge.gap, Wedge.gap, ang, mu, div_div, mul_comm s]
  have span (θ) : m.span θ = n.span θ / s := by
    simp only [Wedge.span, gap, add_div]

  have V : m.V = fun θ => F * n.V θ := by
    funext θ
    simp only [Wedge.V, F, h, gap, span, div_div_eq_mul_div]
    ring
  have rv (θ) : m.regV θ = F * n.regV θ := by
    simp only [Wedge.regV, Wedge.K0, Wedge.mass, F, reg, h, al, span, mu, div_div_eq_mul_div]
    ring

  have θ : m.theta .A = n.theta .A := by
    simp only [Wedge.theta, Wedge.V', V, ang, al, deriv_const_mul_field,
      mul_eq_zero_iff_left F_pos.ne']
  have star : m.star = F * n.star := by rw [Wedge.star, Wedge.star, V, θ]
  have eu : m.euler (-1) = n.euler (-1) := by rw [Wedge.euler, Wedge.euler, θ]

  have u {z : State} (hq : z.q = 0) : m.u z = n.u z := by
    rw [Wedge.u, Wedge.u, reg, rv, star, hq, zero_div, zero_div, mul_div_mul_left _ _ F_pos.ne']
  have valid {z : State} (hq : z.q = 0) : m.Valid z ↔ n.Valid z :=
    ⟨fun v => ⟨hn, al ▸ v.theta_mem, by rw [← reg, ← u hq]; exact v.sq⟩,
     fun v => ⟨hm, al.symm ▸ v.theta_mem, by rw [reg, u hq]; exact v.sq⟩⟩
  have field {z : State} (hq : z.q = 0) : m.field z = n.field z := by
    have spin : m.spin z = n.spin z := by
      simp only [Wedge.spin, reg, u (z := (z.q, _, z.v, 0)) hq]
    simp only [Wedge.field, u hq, spin, Wedge.rate, reg, hq, mul_zero, zero_div]

  have flow {z : State} (hq : z.q = 0) (hz : n.Valid z) : m.flow z = n.flow z := by
    funext x
    refine ((valid hq).mpr hz).flow_unique ordConnected_univ trivial (n.flow_zero z) ?_
      (mem_univ x)
    intro t _
    rw [field (hz.q_flow_zero hq t)]
    exact (hz.hasDerivAt_flow t).hasDerivWithinAt
  unfold Wedge.Exceptional Wedge.FromMinus
  rw [eu]
  constructor
  · intro e z hz hq
    rw [← flow hq hz]
    exact e z ((valid hq).mpr hz) hq
  · intro e z hz hq
    have v := (valid hq).mp hz
    rw [flow hq v]
    exact e z v hq

private lemma ratios {m : Wedge} (hm : m.Ordered) : m.Exceptional ↔ (a m, c m) ∈ locus := by
  let p : Param ℝ := ⟨a m, delta m⟩
  let n : Wedge := wedge (a m) (c m)
  have hp : Realizes m p := ⟨hm,rfl,rfl⟩
  have h (i) : m i = M m * n i := by
    fin_cases i
    exacts [hp.m0, hp.m1, hp.m2]
  have le {i j} (e : m i ≤ m j) : n i ≤ n j :=
    (mul_le_mul_iff_right₀ hp.M_pos).mp (by rwa [← h, ← h])
  have hn : n.Ordered := ⟨fun i =>
    (mul_pos_iff_of_pos_left hp.M_pos).mp ((h i) ▸ hm.pos i), le hm.ab, le hm.bc⟩
  change _ ↔ n.Ordered ∧ n.Exceptional
  rw [rescale hp.M_pos h hm.pos hn.pos, and_iff_right hn]

/-! ## Locus result -/

public theorem ofExpansion (e : Expansion) (h : SmallSpec)
    (pa : PassageSpec) (v : VFiniteSpec) (g : GateSpec) : LocusSpec := by
  refine ⟨ratios, dim pa v g, two pa v g, ?_⟩
  have hex : ∀ᶠ c in atTop, ∃ q : Point,
      (q.c = c ∧ s q.wed = 0) ∧ ∀ a, (a, c) ∈ locus ↔ a = q.a := by
    filter_upwards [exists_root e h pa v g, cover h v g, unique e] with c root all uniq
    obtain ⟨a, ha⟩ := root
    obtain ⟨q, rfl, qc, qs⟩ := all a ha
    refine ⟨q, ⟨qc, qs⟩, fun b => ⟨fun hb => ?_, fun eq => eq ▸ ha⟩⟩
    obtain ⟨p, rfl, pc, ps⟩ := all b hb
    exact uniq p q pc qc ps qs
  obtain ⟨q, hq⟩ := hex.choice
  exact ⟨fun c => (q c).a, hq.mono fun _ hc => hc.2, asymptotic e h v q (hq.mono fun _ hc => hc.1)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Locus
