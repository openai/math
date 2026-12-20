module
public import OAI.NumberTheory.BSD.C02.Sync.Reading

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Sync

open RankCircuits Filter HeckeWeil.AR HeckeWeil.G
open scoped Topology

section
variable {I : Type*} (E : Mean I) {f g : I → ℝ} {a b : ℝ}

lemma b_abs (hf : Mean.Bounded f) : Mean.Bounded (fun i => |f i|) := by
  obtain ⟨C,h⟩ := hf
  exact ⟨C, fun i => by rw [abs_abs]; exact h i⟩

lemma b_pos (hf : Mean.Bounded f) : Mean.Bounded (fun i => max (f i) 0) :=
  (Mean.Bounded.const 0).sandwich (b_abs hf)
    (fun _ => le_max_right ..) (fun _ => max_le (le_abs_self _) (abs_nonneg _))

lemma mean_abs (hf : Mean.Bounded f) :
    |E.avg f| ≤ E.avg (fun i => |f i|) :=
  abs_le.mpr ⟨by rw [← E.neg]; exact E.mono (b_abs hf).neg hf fun _ => neg_abs_le _,
              E.mono hf (b_abs hf) fun _ => le_abs_self _⟩

lemma mean_le (hf : Mean.Bounded f)
    (h : E.avg (fun i => max (f i - a) 0) = 0) :
    E.avg f ≤ a := by
  have g := hf.sub (.const a)
  have k := E.mono g (b_pos g) fun _ => le_max_left ..
  rwa [h, E.sub, E.const, sub_nonpos] at k

/-- If g ≤ b in mean positive-part sense, then for f ≤ g,
average absolute deviation from any c ≤ b is controlled by b-c
and downward drift of the average. -/
lemma mean_abs_le (hf : Mean.Bounded f) (hg : Mean.Bounded g)
    (hle : ∀ i, f i ≤ g i)
    (h : E.avg (fun i => max (g i - a) 0) = 0) (hab : a ≤ b) {c} (hcb : c ≤ b) :
    E.avg (fun i => |f i - c|) ≤ 2*(b-c) + (c - E.avg f) := by
  calc
    _ ≤ E.avg (fun i => (2*b - c - f i) + 2 * max (g i - a) 0) :=
      E.mono (b_abs (hf.sub (.const c)))
        (((Mean.Bounded.const _).sub hf).add ((b_pos (hg.sub (.const a))).const_mul 2))
        fun i => by
          apply abs_le.mpr
          constructor
          · linarith only [hcb, le_max_right (g i - a) 0]
          · linarith only [hle i, hab, le_max_left (g i - a) 0]
    _ = _ := by rw [E.add, E.const_mul, h, E.sub, E.const]; ring
end

variable {P : Type} {ν : P → ℝ}
namespace Mesh
variable (M : Mesh ν)

/-- A simple tail bound. -/
def tail (n : ℕ) := M.scale n + 2 * M.scale (n+1)

lemma le_tail (n) : M.scale n ≤ M.tail n :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (M.spos _).le)

lemma tail_pos (n) : 0 < M.tail n := (M.spos n).trans_le (M.le_tail n)

lemma tail_step :
    ∀ᶠ n in atTop, M.scale n + M.tail (n+1) ≤ M.tail n := by
  filter_upwards [((tendsto_add_atTop_nat 1).eventually
    (M.ratio.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))))] with n h
  unfold tail
  have := (div_lt_iff₀ (M.spos (n+1))).mp h
  linarith

lemma tail_div :
    Tendsto (fun n => M.tail n / M.scale n) atTop (𝓝 1) := by
  simpa [tail, add_div, (M.spos _).ne', mul_div_assoc] using
    (M.ratio.const_mul 2).const_add 1

lemma root_pos (n) : 0 < M.root n := Real.sqrt_pos_of_pos (M.spos n)

lemma tendsto_root : Tendsto M.root atTop (𝓝 0) := by
  unfold root; simpa using M.tendsto_scale.sqrt

lemma tail_root :
    Tendsto (fun n => M.tail n / M.root n) atTop (𝓝 0) := by
  rw [← mul_zero (1 : ℝ)]
  apply (M.tail_div.mul M.tendsto_root).congr
  intro n
  rw [div_mul_eq_mul_div, div_eq_div_iff (M.spos n).ne' (M.root_pos n).ne',
    root, mul_assoc, Real.mul_self_sqrt (M.spos n).le]

variable [Fintype P] [Nonempty P]

/-- Weighted expectation as a Mean. -/
def globalMean (n : ℕ) : Mean M.Ω where
  avg := M.expect n
  const := M.expect_const n
  add := M.expect_add n
  const_mul c f := by
    simp only [expect, Mean.const_mul, mul_left_comm (ν _) c, ← Finset.mul_sum, mul_div_assoc]

  mono hf hg h :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left
        ((M.mean n v).mono (hf.comp _) (hg.comp _) fun _ => h _) (M.pos v).le) M.mass_pos.le

lemma compare_global {B c} (h : M.Compare B c) (n) :
    (M.globalMean (n+1)).avg (fun i =>
      max (B i - ((M.globalMean n).avg B + M.scale n * c / ∑ v, ν v)) 0) = 0 := by
  change M.expect (n+1) (fun i => max (B i - (M.expect n B + _)) 0) = 0
  rw [expect]
  simp [h n]

lemma compare_div {B c} (h : M.Compare B c) {t : ℝ} (ht : 0 < t) :
    M.Compare (fun i => B i / t) (c / t) := by
  intro n v
  rw [show M.expect n (fun i => B i / t) = M.expect n B / t from (M.globalMean n).div_const B t,
    ← mul_div_assoc, div_right_comm _ t, ← add_div]
  have z (u v : ℝ) : max (u / t - v / t) 0 = max (u-v) 0 / t := by
    have g : Monotone (fun x => x / t) := fun _ _ h => div_le_div_of_nonneg_right h ht.le
    rw [← sub_div]; conv_lhs => arg 2; rw [← zero_div t]
    exact g.map_max.symm
  simp_rw [z]
  rw [Mean.div_const, h, zero_div]

/-- Input for the scalar estimate. -/
structure Signal where
  a : ℝ
  nonneg : 0 ≤ a
  f : ℝ → M.Ω → ℝ
  mono : ∀ {s t}, 0 < s → s ≤ t → ∀ ω, f s ω ≤ f t ω
  bound : ∃ C, ∀ {t}, 0 < t → ∀ ω, |f t ω| ≤ C
  compare : ∀ {t}, 0 < t → M.Compare (f t) (a / t)

namespace Signal
variable {M} (S : M.Signal) {n : ℕ} {t : ℝ}

omit [Nonempty P] in
lemma bounded (ht : 0 < t) : Mean.Bounded (S.f t) :=
  S.bound.imp fun _ h => h ht

def cap (n t) := (M.globalMean n).avg (S.f t) + M.tail n * (S.a / t) / ∑ v, ν v

lemma eventually_cap :
    ∃ N, ∀ {t}, 0 < t → ∀ {n m}, N ≤ n → n ≤ m → S.cap m t ≤ S.cap n t := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 M.tail_step
  refine ⟨N, fun {t} ht {n m} hn hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    apply le_trans _ ih
    unfold cap
    refine (add_le_add_left
      (mean_le _ (S.bounded ht) (M.compare_global (S.compare ht) m)) _).trans ?_
    rw [add_assoc, ← add_div, ← add_mul]

    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN _ (hn.trans hm)) (div_nonneg S.nonneg ht.le))
      M.mass_pos.le) _

lemma lower_bound : ∃ b, ∀ {t}, 0 < t → ∀ n, b ≤ S.cap n t := by
  obtain ⟨C,h⟩ := S.bound
  exact ⟨-C, fun {t} ht n =>
    le_add_of_le_of_nonneg
      ((M.globalMean n).ge_const (S.bounded ht) fun i => (abs_le.mp (h ht i)).1)
      (div_nonneg (mul_nonneg (M.tail_pos n).le (div_nonneg S.nonneg ht.le)) M.mass_pos.le)⟩

/-- Weighted mean absolute deviation (unnormalized). -/
def error (c : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ v, ν v * (M.mean n v).avg (fun i => |S.f t ⟨n,v,i⟩ - c|)

lemma estimate :
    ∃ c, ∀ ε : ℝ, 0 < ε →
      ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, ∀ u, 0 < u → u ≤ t →
        S.error c n u ≤ ε + M.tail n * (S.a / u) := by
  obtain ⟨N,hN⟩ := S.eventually_cap
  let caps := {x | ∃ n t, N ≤ n ∧ 0 < t ∧ S.cap n t = x}
  have hne : caps.Nonempty := ⟨_, N, 1, le_rfl, zero_lt_one, rfl⟩
  have hb : BddBelow caps := by
    obtain ⟨b,h⟩ := S.lower_bound
    exact ⟨b, by rintro _ ⟨n,t,_,ht,rfl⟩; exact h ht n⟩
  let c := sInf caps
  refine ⟨c, fun ε hε => ?_⟩
  have hcb : c < c + (ε / ∑ v, ν v) / 2 :=
    lt_add_of_pos_right _ (half_pos (div_pos hε M.mass_pos))
  obtain ⟨_,⟨n,t,hn,ht,rfl⟩,ht'⟩ := exists_lt_of_csInf_lt hne hcb
  refine ⟨t,ht,?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  cases m with
  | zero => omega
  | succ m =>
    intro u hu hut
    have hlo : c ≤ S.cap (m+1) u :=
      csInf_le hb ⟨_,_,hn.trans hm.le,hu,rfl⟩
    apply (div_le_div_iff_of_pos_right M.mass_pos).mp
    rw [add_div]
    refine (mean_abs_le _ (S.bounded hu) (S.bounded ht) (S.mono hu hut)
      (M.compare_global (S.compare ht) m) ?_ hcb.le).trans ?_
    · refine le_trans ?_ ((hN ht hn (show n ≤ m by omega)).trans ht'.le)
      exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (M.le_tail m) (div_nonneg S.nonneg ht.le)) M.mass_pos.le) _
    · unfold cap at hlo
      linarith only [hlo]

/-- Critical common value. -/
def c := S.estimate.choose

lemma eventually_error (s : ℕ → ℝ) (pos : ∀ n, 0 < s n)
    (small : Tendsto s atTop (𝓝 0))
    {r : ℝ} (ratio : Tendsto (fun n => M.tail n / s n) atTop (𝓝 r))
    (ht : 0 < t) {b} (hb : r * (S.a / t) < b) :
    ∀ᶠ n in atTop, S.error S.c n (s n * t) < b := by
  obtain ⟨d,hd,hdb⟩ := exists_between hb
  obtain ⟨u,hu,h⟩ := S.estimate.choose_spec (b-d) (sub_pos.mpr hdb)
  filter_upwards [h, small.eventually (gt_mem_nhds (div_pos hu ht)),
    (ratio.mul_const _).eventually (gt_mem_nhds hd)] with n hn hs hr
  refine (hn _ (mul_pos (pos n) ht) ((lt_div_iff₀ ht).mp hs).le).trans_lt ?_
  have he : M.tail n * (S.a / (s n * t)) < d := by
    rw [div_mul_eq_div_div]
    exact lt_of_eq_of_lt (by ring) hr
  linarith only [he]

/-- Observable at a scale varying with level. -/
def read (s : ℕ → ℝ) (t : ℝ) (ω : M.Ω) : ℝ := S.f (s ω.1 * t) ω

omit [Nonempty P] in
lemma bounded_read {s : ℕ → ℝ} (pos : ∀ n, 0 < s n) (ht : 0 < t) :
    Mean.Bounded (S.read s t) :=
  S.bound.imp fun _ h ω => h (mul_pos (pos ω.1) ht) ω

lemma scale_estimate (ht : 0 < t) {b} (hb : S.a / t < b) :
    ∀ᶠ n in atTop, ∑ v, ν v *
      |(M.mean n v).avg (fun i => S.read M.scale t ⟨n,v,i⟩) - S.c| < b := by
  filter_upwards [S.eventually_error _ M.spos M.tendsto_scale M.tail_div ht
    (by simpa only [one_mul] using hb : 1 * _ < b)] with n h
  apply lt_of_le_of_lt _ h
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (M.pos v).le
  rw [← (M.mean n v).const S.c, ← Mean.sub, (M.mean n v).const]
  exact mean_abs _ (((S.bounded_read M.spos ht).comp _).sub (.const S.c))

lemma root_estimate (ht : 0 < t) (v : P) :
    Tendsto (fun n => (M.mean n v).avg
      (fun i => |S.read M.root t ⟨n,v,i⟩ - S.c|)) atTop (𝓝 0) := by
  have pos (n w) : 0 ≤ (M.mean n w).avg (fun i => |S.read M.root t ⟨n,w,i⟩ - S.c|) :=
    Mean.ge_const _ (b_abs (((S.bounded_read M.root_pos ht).comp _).sub (.const S.c)))
      fun _ => abs_nonneg _
  refine tendsto_order.2 ⟨fun _ ha => .of_forall fun n => ha.trans_le (pos n v), fun b hb => ?_⟩
  filter_upwards [S.eventually_error _ M.root_pos M.tendsto_root M.tail_root ht
    ((zero_mul _).trans_lt (mul_pos (M.pos v) hb))] with n h
  refine (mul_lt_mul_iff_right₀ (M.pos v)).mp (lt_of_le_of_lt ?_ h)
  exact Finset.single_le_sum (fun w _ => mul_nonneg (M.pos w).le (pos n w)) (Finset.mem_univ v)

end Signal
end Mesh

variable [Fintype P] [Nonempty P] {M : Mesh ν}
  {F : Frame} [Copies F] {D : Persona M F} {A : F}

/-- The slope of a quoted family against a test forms a signal. -/
def Persona.Valid.signal (h : D.Valid) {x : D.Family A} {a} (hx : D.Quote x a)
    (m : Test A) : M.Signal where
  a := a
  nonneg := h.nonneg hx
  f t ω := slope (x ω) (D.ray m ω) t
  mono hs hst _ := slope_mono _ _ hs hst
  bound := by
    obtain ⟨C,hC⟩ := h.bound hx
    obtain ⟨E,hE⟩ := h.bound (h.test m)
    exact ⟨C * E, fun ht ω => (slope_bound _ _ ht).trans
      (mul_le_mul (hC ω) (hE ω) (size_nonneg _) ((size_nonneg _).trans (hC ω)))⟩
  compare {t} ht := by
    apply M.compare_div _ ht
    simpa [Persona.ray, Test.sky_apply_one, Test.sky_apply _ _ ht.le] using
      h.compare hx (m.scale t)


/-! ## Requirements on the views -/
open scoped BigOperators
variable {v₀ : P}

namespace View

/-- The aggregate reflects convergence to convergence of means,
along a common coarse ultrafilter. -/
def Aggregate (V : View M v₀ M.scale) (u : Ultrafilter ℕ) : Prop :=
  ∀ {f : M.Ω → ℝ}, Mean.Bounded f → ∀ {c},
    Tendsto (fun i => 𝔼 j, f (V.obs i j)) V.uf (𝓝 c) →
    Tendsto (fun n => (M.mean n v₀).avg (fun i => f ⟨n,v₀,i⟩)) u (𝓝 c)

/-- The auxiliary sample respects convergence with vanishing
mean absolute deviation. -/
def Auxiliary (V : View M v₀ M.root) : Prop :=
  ∀ {f : M.Ω → ℝ}, Mean.Bounded f → ∀ {c},
    Tendsto (fun n => (M.mean n v₀).avg (fun i => |f ⟨n,v₀,i⟩ - c|)) atTop (𝓝 0) →
    Tendsto (fun i => 𝔼 j, f (V.obs i j)) V.uf (𝓝 c)

end View

lemma Shots.ready (S : Shots D v₀) (h : D.Valid)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (agg : ∀ v, (S.view (some v)).Aggregate u)
    (aux : (S.view none).Auxiliary) :
    S.Ready := by
  intro A x a hx m
  let g := h.signal hx m
  let y (o) := (S.plate o).render x
  let z (o) := m.eval (S.Y o).sky
  let b (t) (o) := |slope (y o) (z o) t - g.c|

  have bound {t} (ht : 0 < t) : ∑ v, ν v * b t (some v) ≤ a / t := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    refine le_of_tendsto (tendsto_finsetSum _ fun v _ =>
      ((agg v (g.bounded_read M.spos ht)
        ((S.plate (some v)).tendsto_slope h hx m t)).sub_const g.c).abs.const_mul _) ?_
    exact ((g.scale_estimate ht hr).filter_mono hu).mono fun _ hn => hn.le
  refine ⟨-g.c, ?_, ?_⟩
  · rintro (_|v)
    · rw [← neg_inj, neg_neg]; symm
      refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
        (tendsto_slope (y none) (z none)) ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact tendsto_nhds_unique (aux (g.bounded_read M.root_pos ht) (g.root_estimate ht _))
        ((S.plate none).tendsto_slope h hx m t)
    · rw [← neg_inj, neg_neg, ← sub_eq_zero, ← abs_nonpos_iff,
        ← mul_le_mul_iff_right₀ (M.pos v), mul_zero]
      refine le_of_tendsto_of_tendsto
        (((tendsto_slope (y (some v)) (z (some v))).sub_const g.c).abs.const_mul (ν v))
        ((tendsto_const_nhds (x := a)).div_atTop tendsto_id) ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      apply le_trans _ (bound ht)
      exact Finset.single_le_sum (f := fun w => ν w * b t (some w))
        (fun w _ => mul_nonneg (M.pos w).le (abs_nonneg _)) (Finset.mem_univ v)
  · have b1 := bound zero_lt_one
    rw [div_one] at b1

    refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (M.pos v).le) b1
    unfold b slope z y
    rw [Test.sky_apply_one, div_one]
    simpa [add_comm] using neg_le_abs (-rayPair ((S.plate (some v)).render x)
      (m.eval (S.Y (some v))) - g.c)

end OAI.NumberTheory.BSD.C02.Sync
