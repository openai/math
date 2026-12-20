module
public import OAI.NumberTheory.BSD.C05.Energy.Promotion
public import OAI.NumberTheory.BSD.C05.Energy.PD
import OAI.NumberTheory.BSD.Prob.Energy.Closed
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Closed matrix degree: domain on flags

Under `Closed` and `Finite`, every PD view has the same regular flag domain,
and the spread has closed matrix hypograph. We derive consequences for
optimization and convergence.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR MeasureTheory Filter Topology

variable {P : Paint} {L : Type*} [RankLat L] {D : MatrixDegree P L}
  {F : ShaFiniteness.F L} {X Y : P.Swatch} {q r : Request P L}

namespace Closed
variable (hc : D.Closed) (hf : D.Finite)
include hc hf

private lemma regular_views (hx : P.PD X) (hy : P.PD Y)
    (hr : (D.view X).Regular F) : (D.view Y).Regular F := by
  obtain ⟨c,_,h⟩ := hx.le_smul Y
  have hz := sub_nonneg.mpr h
  refine (hf hy.nonneg).regular_of_le hr.reg ((hc.view hy).measurable_layer F).aemeasurable
    ((hr.int.const_mul c).sub (@integrable_layer_pair _ inferInstance _ F (D.view (c • X - Y)).probe)) ?_
  filter_upwards [hr.reg] with t ht
  change D.reg (cut F t) at ht
  have k := (hf hz).supports.layer_le (Q := F) ht
  rw [D.layer_view hz, Paint.dot_sub_left, Paint.dot_smul_left] at k
  rw [Pi.sub_apply, D.layer_view hx.nonneg, D.layer_view hy.nonneg]
  exact sub_le_comm.mp k

lemma regular_view (hx : P.PD X) : (D.view X).Regular F ↔ D.Regular F := by
  refine ⟨fun hr => ⟨hr.reg, P.integrable_of_dot fun Y => ?_⟩, fun h => h.view hx.nonneg⟩
  obtain ⟨c, hpos, hle⟩ := hx.le_smul Y
  have hz := hx.add_nonneg (sub_nonneg.mpr hle)
  have h := hc.regular_views hf hx hz hr
  have hi := (hr.int.const_mul (1+c)).sub h.int
  apply hi.congr
  exact .of_forall fun t => by
    rw [Pi.sub_apply, D.layer_view hx.nonneg, D.layer_view hz.nonneg, Paint.dot_add_left,
      Paint.dot_sub_left, Paint.dot_smul_left]
    ring

lemma regular_channel (hq : 0 ≤ q) (hx : P.PD q.1) :
    (D.channel q).Regular F ↔ D.Regular F :=
  (D.regular_channel hq).trans (hc.regular_view hf hx)

omit hf in
lemma channel (hx : P.PD q.1) : (D.channel q).Closed :=
  channel_closed_of_view (hc.view hx)

lemma attains_pd (hq : 0 ≤ q) (hx : P.PD q.1) : D.Attains q := by
  have h := (hc.channel hx).maximizer_probe (hf.ok hq).finite
  exact (D.maximizer_channel hq ((hc.regular_channel hf hq hx).mp h.regular)).mp h

variable {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ShaFiniteness.F L}
  {u : ι → ℝ} {b : ℝ}

lemma eval_limit_pd (hq : 0 ≤ q) (hx : P.PD q.1)
    (ht : Tendsto f l (𝓝 F)) (hu : Tendsto u l (𝓝 b))
    (hr : ∀ᶠ i in l, D.Regular (f i) ∧ u i ≤ D.eval q (f i)) :
    D.Regular F ∧ b ≤ D.eval q F := by
  have h := (hc.channel hx).spread_limit (hf.ok hq).finite ht hu (by
    filter_upwards [hr] with i hi
    rw [D.spread_channel hq hi.1]
    exact ⟨hi.1.channel hq, hi.2⟩)
  have hF := (hc.regular_channel hf hq hx).mp h.1
  rw [← D.spread_channel hq hF]
  exact ⟨hF, h.2⟩

lemma dot_limit (hx : P.PD X)
    (ht : Tendsto f l (𝓝 F)) (hu : Tendsto u l (𝓝 b))
    (hr : ∀ᶠ i in l, D.Regular (f i) ∧ u i ≤ X ⬝ₘ D.spread (f i)) :
    D.Regular F ∧ b ≤ X ⬝ₘ D.spread F := by
  rw [← eval_bare]
  apply hc.eval_limit_pd hf (bare_nonneg hx.nonneg) hx ht hu
  simpa only [eval_bare]

lemma obj_limit_pd (hq : 0 ≤ q) (hx : P.PD q.1)
    (ht : Tendsto f l (𝓝 F)) (hu : Tendsto u l (𝓝 b))
    (hr : ∀ᶠ i in l, D.Regular (f i) ∧ u i ≤ D.obj q (f i)) :
    D.Regular F ∧ b ≤ D.obj q F := by
  rw [obj, le_sub_iff_add_le]
  apply hc.eval_limit_pd hf hq hx ht
    (hu.add ((((continuous_size.tendsto _).comp ht).pow 2).div_const 2))
  exact hr.mono fun _ h => ⟨h.1, (le_sub_iff_add_le.mp h.2)⟩

lemma spread_limit (ht : Tendsto f l (𝓝 F)) {g : ι → P.Swatch} (hg : Tendsto g l (𝓝 Y))
    (hr : ∀ᶠ i in l, D.Regular (f i) ∧ g i ≤ D.spread (f i)) :
    D.Regular F ∧ Y ≤ D.spread F := by
  have h X (hx : P.PD X) :=
    hc.dot_limit hf hx ht (P.tendsto_dot (tendsto_const_nhds (x := X)) hg)
      (hr.mono fun _ h => ⟨h.1, P.dot_mono_right hx.nonneg h.2⟩)
  exact ⟨(h 1 P.pd_one).1, P.le_iff_dot_pd.mpr fun X hx => (h X hx).2⟩

lemma isClosed_spread :
    IsClosed {p : ShaFiniteness.F L × P.Swatch | D.Regular p.1 ∧ p.2 ≤ D.spread p.1} := by
  rw [isClosed_iff_forall_filter]
  intro x f _ hm ht
  have k := tendsto_id'.mpr ht
  exact hc.spread_limit hf k.fst_nhds k.snd_nhds (le_principal_iff.mp hm)

end Closed

/-! ## Convergence detected at a PD test -/

variable {ι : Type*}

lemma Finite.ultra_compact (hf : D.Finite)
    {U : Ultrafilter ι} {f : ι → ShaFiniteness.F L}
    (hr : ∀ᶠ i in (U : Filter ι), D.Regular (f i))
    {C : ℝ} (hC : ∀ᶠ i in (U : Filter ι), size (f i) ≤ C)
    {x : ι → P.Swatch} (hx : Tendsto x U (𝓝 X)) (hp : P.PD X)
    {b : ℝ} (hb : ∀ᶠ i in (U : Filter ι), b ≤ x i ⬝ₘ D.spread (f i)) :
    ∃ Y, Tendsto (fun i => D.spread (f i)) U (𝓝 Y) := by
  let t (i) := (1 + ‖D.spread (f i)‖)⁻¹
  have ht i : 0 < t i := by unfold t; positivity
  let g i := t i • D.spread (f i)
  have rel i : t i + ‖g i‖ = 1 := by
    rw [show ‖g i‖ = t i * _ from (norm_smul ..).trans
      (congrArg (· * _) ((Real.norm_of_nonneg (ht i).le))), ← mul_one_add]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨Y,_,hY⟩ := (isCompact_closedBall (0 : P.Swatch) 1).ultrafilter_le_nhds' (U.map g)
    (show ∀ᶠ i in (U : Filter ι), g i ∈ _ from .of_forall fun i => by
      rw [Metric.mem_closedBall, dist_zero_right]
      cash only [ht i, rel i])
  change Tendsto g U (𝓝 Y) at hY
  have ht' : Tendsto t U (𝓝 (1 - ‖Y‖)) :=
    (hY.norm.const_sub 1).congr (fun i => (eq_sub_iff_add_eq.mpr (rel i)).symm)
  have hn : 1 - ‖Y‖ ≠ 0 := by
    intro e
    rw [e] at ht'
    have hle : Y ≤ 0 := by
      apply P.le_iff_dot_pd.mpr
      intro Z hz
      rw [Paint.dot_zero_right, ← zero_mul (size (D.opt (bare Z)) * C)]
      apply le_of_tendsto_of_tendsto (P.tendsto_dot tendsto_const_nhds hY) (ht'.mul_const _)
      filter_upwards [hr, hC] with i hi hc
      dsimp only [g]
      rw [Paint.dot_smul_right, ← eval_bare]
      apply mul_le_mul_of_nonneg_left _ (ht i).le
      exact ((hf.ok (bare_nonneg hz.nonneg)).eval_le hi).trans
        (mul_le_mul_of_nonneg_left hc (size_nonneg _))
    have hge : X ⬝ₘ 0 ≤ X ⬝ₘ Y := by
      rw [Paint.dot_zero_right, ← zero_mul b]
      apply le_of_tendsto_of_tendsto (ht'.mul_const _) (P.tendsto_dot hx hY)
      filter_upwards [hb] with i hi
      dsimp only [g]
      rw [Paint.dot_smul_right]
      exact mul_le_mul_of_nonneg_left hi (ht i).le
    rw [Paint.pd_dot_eq_of_le hp hle hge, norm_zero, sub_zero] at e
    exact one_ne_zero e
  exact ⟨_, ((ht'.inv₀ hn).smul hY).congr fun i => inv_smul_smul₀ (ht i).ne' _⟩

namespace Closed
variable (hc : D.Closed) (hf : D.Finite)
include hc hf

lemma ultra_spread {U : Ultrafilter ι} {f : ι → ShaFiniteness.F L}
    (ht : Tendsto f U (𝓝 F)) (hr : ∀ᶠ i in (U : Filter ι), D.Regular (f i))
    {x : ι → P.Swatch} (hx : Tendsto x U (𝓝 X)) (hp : P.PD X)
    {b : ℝ} (hb : ∀ᶠ i in (U : Filter ι), b ≤ x i ⬝ₘ D.spread (f i)) :
    D.Regular F ∧ ∃ Y, Y ≤ D.spread F ∧ Tendsto (fun i => D.spread (f i)) U (𝓝 Y) := by
  obtain ⟨c,hc'⟩ := exists_gt (size F)
  have k := ((continuous_size.tendsto _).comp ht).eventually (ge_mem_nhds hc')
  obtain ⟨Y,hY⟩ := hf.ultra_compact hr k hx hp hb
  have h := hc.spread_limit hf ht hY (hr.mono fun _ hi => ⟨hi, le_rfl⟩)
  exact ⟨h.1, Y, h.2, hY⟩

lemma tendsto_spread_pd {l : Filter ι} {f : ι → ShaFiniteness.F L}
    (ht : Tendsto f l (𝓝 F)) (hr : ∀ᶠ i in l, D.Regular (f i))
    {x : ι → P.Swatch} (hx : Tendsto x l (𝓝 X)) (hp : P.PD X)
    (hb : ∀ b, b < X ⬝ₘ D.spread F → ∀ᶠ i in l, b ≤ x i ⬝ₘ D.spread (f i)) :
    Tendsto (fun i => D.spread (f i)) l (𝓝 (D.spread F)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hu
  obtain ⟨c,hc'⟩ := exists_lt (X ⬝ₘ D.spread F)
  obtain ⟨-,Y,hY,h⟩ := hc.ultra_spread hf (ht.mono_left hu) (hr.filter_mono hu)
    (hx.mono_left hu) hp ((hb c hc').filter_mono hu)
  have e := Paint.pd_dot_eq_of_le hp hY (le_of_forall_lt_imp_le_of_dense fun b hb' =>
    ge_of_tendsto (P.tendsto_dot (hx.mono_left hu) h) ((hb b hb').filter_mono hu))
  exact e ▸ h

lemma tendsto_spread_of_dot {l : Filter ι} {f : ι → ShaFiniteness.F L}
    (ht : Tendsto f l (𝓝 F)) (hr : ∀ᶠ i in l, D.Regular (f i)) (hp : P.PD X)
    (hb : Tendsto (fun i => X ⬝ₘ D.spread (f i)) l (𝓝 (X ⬝ₘ D.spread F))) :
    Tendsto (fun i => D.spread (f i)) l (𝓝 (D.spread F)) :=
  hc.tendsto_spread_pd hf ht hr tendsto_const_nhds hp
    (fun _ hb' => hb.eventually (le_mem_nhds hb'))

end Closed

/-! ## Optimizer perturbation -/

variable {k : ℝ}

/-- Any backed lower bound on slope can be realized on flags nearly
optimal for q. -/
lemma Earn.approx (h : D.Earn q r k) (hq : D.OK q) (hr : D.OK r) :
    ∃ (f : ℕ → ShaFiniteness.F L) (u : ℕ → ℝ),
      (∀ n, D.Simple (f n)) ∧
      Tendsto f atTop (𝓝 (D.opt q)) ∧
      Tendsto (fun n => D.obj q (f n)) atTop (𝓝 (D.energy q)) ∧
      Tendsto u atTop (𝓝 k) ∧ (∀ n, u n ≤ D.eval r (f n)) := by
  obtain ⟨t,_,ht,ht0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hf hf' using fun n =>
    D.exists_obj_gt (hq.add (hr.smul (ht n).le)).nonneg
      ((sub_lt_self _ (pow_pos (ht n) 2)).trans_le (h _ (ht n)))
  simp only [obj_add, eval_smul] at hf'
  have high n := hq.obj_le (hf n).regular
  let C := D.energy (q+r) - D.energy q - k
  have low n (hn : t n ≤ 1/2) :
      D.energy q - 2 * (t n * C + t n ^ 2) ≤ D.obj q (f n) := by
    have sum := (hq.add hr).obj_le (hf n).regular
    rw [obj_add] at sum
    unfold C
    cash only [mul_le_mul_of_nonneg_left sum (ht n).le, hf' n,
      mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (high n))]
  have hm : Tendsto (fun n => D.obj q (f n)) atTop (𝓝 (D.energy q)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds
      ((ht0.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono low) (.of_forall high)
    simpa using (((ht0.mul_const C).add (ht0.pow 2)).const_mul 2).const_sub (D.energy q)
  refine ⟨f, fun n => k - t n, hf, hq.tendsto_opt (.of_forall fun n => (hf n).regular) hm,
    hm, by simpa using ht0.const_sub k, fun n => ?_⟩
  apply le_of_mul_le_mul_left _ (ht n)
  cash only [hf' n, high n]

private lemma lim (a b : ℝ) : Tendsto (fun t => a + t*b) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const b).const_add a

lemma Earn.paid_pd (h : D.Earn q r k) (hc : D.Closed) (hf : D.Finite)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hy : P.PD r.1) :
    D.Paid q r k := by
  obtain ⟨f,u,hf',ht,hm,hu,hle⟩ := h.approx (hf.ok hq) (hf.ok hr)
  obtain ⟨hF,hk⟩ := hc.eval_limit_pd hf hr hy ht hu (.of_forall fun n => ⟨(hf' n).regular, hle n⟩)
  refine ⟨⟨hf.ok hq, hF, ((hf.ok hq).obj_le hF).antisymm ?_⟩, hk⟩
  apply le_of_tendsto_of_tendsto (lim _ k) (lim _ (D.eval r (D.opt q)))
  filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
  rw [← eval_smul, ← obj_add]
  refine (hc.obj_limit_pd hf (add_nonneg hq (Request.smul_nonneg ht'.le hr))
    ((hy.smul ht').nonneg_add hq.1) ht (hm.add (hu.const_mul t)) ?_).2
  refine .of_forall fun n => ⟨(hf' n).regular, ?_⟩
  rw [obj_add, eval_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle n) ht'.le)

/-- To show a lower bound at the optimizer, it suffices to show slope
bounds after arbitrarily small positive perturbations. -/
lemma paid_of_perturb (hc : D.Closed) (hf : D.Finite)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → D.Earn q (r + ε • bare 1) (k + ε*c)) :
    D.Paid q r k := by
  have h' ε (he : 0 < ε) :=
    (h ε he).paid_pd hc hf hq
      (add_nonneg hr (Request.smul_nonneg he.le (bare_nonneg P.one_nonneg)))
      ((P.pd_one.smul he).nonneg_add hr.1)
  refine ⟨(h' 1 zero_lt_one).1, ?_⟩
  apply le_of_tendsto_of_tendsto (lim _ c) (lim _ (D.eval (bare 1) (D.opt q)))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [← eval_smul, ← eval_add]
  exact (h' _ ht).2

/-! ## Graph density -/

lemma Regular.maximizer_atom (h : D.Regular F) : D.Maximizer (atom F 1) F := by
  apply D.maximizer_of_support (atom_nonneg _ zero_le_one) h
  · simp
  · rw [eval_atom, one_mul, pair_self]

lemma Regular.approx (h : D.Regular F) (hc : D.Closed) (hf : D.Finite) :
    ∃ f : ℕ → ShaFiniteness.F L, (∀ n, D.Simple (f n)) ∧
      Tendsto f atTop (𝓝 F) ∧ Tendsto (fun n => D.spread (f n)) atTop (𝓝 (D.spread F)) := by
  have hq := hf.ok (bare_nonneg P.one_nonneg)
  obtain ⟨f,u,hs,ht,-,hu,hle⟩ := (h.maximizer_atom.earn hq).approx h.maximizer_atom.ok hq
  rw [← h.maximizer_atom.eq_opt] at ht
  simp only [eval_bare] at hu hle
  exact ⟨f,hs,ht,hc.tendsto_spread_pd hf ht (.of_forall fun n => (hs n).regular)
    tendsto_const_nhds P.pd_one
    (fun _ hb => (hu.eventually (le_mem_nhds hb)).mono fun n hn => le_trans hn (hle n))⟩

lemma Closed.cadd (hc : D.Closed) (hf : D.Finite) {G}
    (h : D.Regular F) (h' : D.Regular G) :
    D.Regular (cadd F G) ∧ D.spread F + D.spread G ≤ D.spread (cadd F G) := by
  obtain ⟨_,hs,ht,hu⟩ := h.approx hc hf
  obtain ⟨_,hs',ht',hu'⟩ := h'.approx hc hf
  exact hc.spread_limit hf (ht.cadd ht') (hu.add hu') (.of_forall fun n =>
    ⟨((hs n).cadd (hs' n)).regular, D.le_spread_cadd_simple (hs n) (hs' n)⟩)

end OAI.NumberTheory.BSD.Paints.MatrixDegree
