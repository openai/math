module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RG.Fog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Re-Gaussianization by the normal PDE

We prove `RG.Theory`. Seek φ(x)=x+n•a(x), n=x₂. By the symmetries
we impose, ∂₀φ and ∂₁φ are standard basis vectors. So to compute
the unit normal only ∂₃φ is needed, and it is easy to write down
a conormal. We prescribe

  ∂₂φ = unit normal computed from g(φ) and ∂₃φ,

by requiring a to be the average along n of the RHS minus
the basis vector with index 2. We do this on a sleeve such that
`High w n` (`sleeve w`).

The contraction: on any thinner sleeve (`v > w`), ∂₃ still only
costs w in prices, by analytic regularity at width w (take discs
in the 3-direction only for estimating differences). But n
is of price v! So the dependence on a via φ and ∂₃φ gains
v-w. See also Fog for the principles of solving with these
estimates; they let us also compare on smaller sleeves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RG

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Ultra Matrix Set
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

variable [Zoom]

local notation "e" => normalRow
local notation "s" => unit 3

/-! ## Formula for the normal -/

/-- Conormal corresponding to a last tangent t. -/
def cov (t : KV 4) : KV 4 := t 3 • e - t 2 • s

def raw (M : KMat 4 4) (t : KV 4) : KV 4 := M⁻¹ *ᵥ cov t

def normSq (M : KMat 4 4) (t : KV 4) : K := cov t ⬝ᵥ raw M t

def invRoot (x : K) : K := x.sqrt⁻¹

def normal (M : KMat 4 4) (t : KV 4) : KV 4 := invRoot (normSq M t) • raw M t

variable {M N : KMat 4 4} {t u : KV 4} {p : ℝ}

theorem cov_diff (h : Price p (t-u)) : Price p (cov t - cov u) := by
  rw [cov, cov, sub_sub_sub_comm, ← sub_smul, ← sub_smul]
  have v₂ : Price 0 e := price_unit 2
  simpa only [add_zero, Pi.sub_apply] using ((h 3).smul v₂).sub ((h 2).smul (price_unit 3))

theorem cov_s : cov s = e := by simp [cov, unit]

structure Safe (M : KMat 4 4) (t : KV 4) : Prop where
  val : Price 0 M
  det : ExactPrice 0 M.det
  symm : M.IsSymm
  row : High 0 (M 2 - e)
  tangent : High 0 (t - s)

namespace Safe

theorem co (h : Safe M t) : High 0 (cov t - e) :=
  let ⟨_, hp, ht⟩ := h.tangent
  cov_s ▸ (cov_diff ht).high hp

theorem price_n : Price 0 e := price_unit 2

theorem co_price (h : Safe M t) : Price 0 (cov t) := by
  simpa only [sub_add_cancel] using h.co.price.add price_n

theorem inv (h : Safe M t) : Price 0 M⁻¹ := by
  simpa only [neg_zero, mul_zero, add_zero] using h.val.matrix_invZ h.det.low

theorem invert (h : Safe M t) (v) : M⁻¹ *ᵥ M *ᵥ v = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det.ne_zero), one_mulVec]

theorem lower (h : Safe M t) : M *ᵥ raw M t = cov t := by
  rw [raw, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det.ne_zero), one_mulVec]

theorem error (h : Safe M t) (v) (k : Price p (cov t - M *ᵥ v)) :
    Price p (raw M t - v) := by
  have z := h.inv.mulVec k
  rw [zero_add, mulVec_sub, h.invert] at z
  exact z

theorem col (h : Safe M t) : M *ᵥ e = M 2 := by
  ext i
  change M i ⬝ᵥ Pi.single 2 1 = _
  rw [dotProduct_single, mul_one, h.symm.apply]

theorem near (h : Safe M t) : High 0 (raw M t - e) := by
  obtain ⟨_, hp, k⟩ := h.co.sub_trans h.row.sub_symm
  exact (h.error _ (by rwa [h.col])).high hp

theorem raw_price (h : Safe M t) : Price 0 (raw M t) := by
  simpa only [sub_add_cancel] using h.near.price.add price_n

theorem raw_diff (h : Safe M t) (k : Safe N u)
    (hm : Price p (M-N)) (ht : Price p (t-u)) :
    Price p (raw M t - raw N u) := by
  refine h.error _ ((cov_diff ht).sub_trans ?_)
  rw [← k.lower, ← sub_mulVec]
  simpa only [add_zero] using hm.sub_symm.mulVec k.raw_price

theorem norm_near (h : Safe M t) : normSq M t ∈ disc 0 (1 : K) := by
  rw [mem_disc, normSq]
  refine High.sub_trans (b := cov t ⬝ᵥ e) ?_ ?_
  · rw [← dotProduct_sub]
    obtain ⟨_, hp, hr⟩ := h.near
    exact (h.co_price.dotZ hr).high (by rwa [zero_add])
  · rw [normalRow, dotProduct_single, mul_one]
    exact h.co.apply 2

theorem norm_diff (h : Safe M t) (k : Safe N u)
    (hm : Price p (M-N)) (ht : Price p (t-u)) :
    Price p (normSq M t - normSq N u) := by
  rw [normSq, normSq]
  refine Price.sub_trans (b := cov t ⬝ᵥ raw N u) ?_ ?_
  · rw [← dotProduct_sub]
    simpa only [zero_add] using h.co_price.dotZ (h.raw_diff k hm ht)
  · rw [← sub_dotProduct]
    simpa only [add_zero] using (cov_diff ht).dotZ k.raw_price

end Safe

theorem pos {z : K} (hz : z ∈ disc 0 (1 : K)) : 0 < z := by
  have h := (mem_disc.mp hz).abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at h
  linarith only [h.1]

theorem root_cost {z : K} (hz : z ∈ disc 0 (1 : K)) : ExactPrice 0 z.sqrt := by
  have exact_z : ExactPrice 0 z := by
    simpa only [add_sub_cancel] using ExactPrice.one.add (mem_disc.mp hz)
  simpa only [zero_div] using exact_z.sqrt (pos hz).le

theorem factor_cost : ∀ z ∈ disc 0 (1 : K), Price 0 (invRoot z) :=
  fun _ hz => inv_cost (root_cost hz)

section
variable [ArcTheory] [ElemTheory]

theorem factor_hol : Hol invRoot (disc 0 (1 : K)) :=
  (hol_sqrt ExactPrice.one.low).inv (fun _ => root_cost)

theorem Safe.normal_diff (h : Safe M t) (k : Safe N u)
    (hm : Price p (M-N)) (ht : Price p (t-u)) :
    Price p (normal M t - normal N u) := by
  refine scale_diff (factor_cost _ h.norm_near) k.raw_price ?_ (h.raw_diff k hm ht)
  simpa only [zero_add, sub_zero] using factor_hol.price_sub_disc
    factor_cost h.norm_near k.norm_near (h.norm_diff k hm ht)

theorem Safe.normal_near (h : Safe M t) : High 0 (normal M t - e) := by
  have f := factor_hol.high_sub_disc factor_cost h.norm_near mem_disc_self
    (mem_disc.mp h.norm_near)
  rw [add_zero, sub_zero, show invRoot 1 = 1 by simp [invRoot]] at f
  refine High.sub_trans ?_ h.near
  simpa only [add_zero, sub_smul, one_smul, normal] using f.smul_price h.raw_price

end

theorem cov_series (t : KV 4) : cov t ⬝ᵥ t = 0 := by
  simp only [cov, normalRow, unit, sub_dotProduct, smul_dotProduct, single_dotProduct,
    one_mul, smul_eq_mul]
  rw [mul_comm, sub_self]

theorem cov_low (t : KV 4) (i : Fin 4) (hi : i < 2) : cov t ⬝ᵥ unit i = 0 := by
  have h₃ : i ≠ 3 := (hi.trans (by decide)).ne
  simp [cov, normalRow, unit, dotProduct_single, hi.ne, h₃]

theorem Safe.norm (h : Safe M t) :
    invRoot (normSq M t) * (cov t ⬝ᵥ normal M t) = 1 := by
  rw [normal, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← pow_two]
  change invRoot (normSq M t) ^ 2 * normSq M t = 1
  have hpos := pos h.norm_near
  rw [invRoot, inv_pow, K.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

theorem Safe.pull (h : Safe M t) (D : KMat 4 4)
    (hlow : ∀ i : Fin 4, i < 2 → Dᵀ i = unit i)
    (ht : Dᵀ 3 = t) (hn : Dᵀ 2 = normal M t) :
    (Dᵀ * M * D) 2 = e := by
  have f : (Dᵀ * M) 2 = invRoot (normSq M t) • cov t := by
    change Dᵀ 2 ᵥ* M = _
    rw [hn, ← mulVec_transpose, h.symm.eq, normal, mulVec_smul, h.lower]
  ext i
  change (Dᵀ * M) 2 ⬝ᵥ Dᵀ i = _
  rw [f, smul_dotProduct, smul_eq_mul]
  rcases lt_trichotomy i 2 with hi|rfl|hi
  · rw [hlow i hi, cov_low t i hi, mul_zero, normalRow, Pi.single_apply, ite_eq_right hi.ne]
  · rw [hn, h.norm]; rfl
  · have hi : i = 3 := by omega
    rw [hi, ht, cov_series, mul_zero]; rfl

theorem Safe.straight (h : Safe M s) (hrow : M 2 = e) : normal M s = e := by
  have hr : raw M s = e := by
    rw [raw, cov_s]
    calc
      M⁻¹ *ᵥ e = M⁻¹ *ᵥ M *ᵥ e := by rw [h.col, hrow]
      _ = _ := h.invert _
  have hi : e ⬝ᵥ e = 1 := by simp [normalRow]
  rw [normal, normSq, cov_s, hr, hi, invRoot, K.sqrt_one, inv_one, one_smul]

/-! ### Symmetry of the formula -/

theorem rev_apply (u : KV 4) (i) : revL u i = sign i * u i := mirror _ _

theorem rev_s : revL s = -s := by
  ext i
  rw [rev_apply, unit, Pi.neg_apply, Pi.single_apply]
  split
  · subst i; exact mul_one _
  · rw [mul_zero, neg_zero]

theorem cov_rev (t : KV 4) : cov (-revL t) = revL (cov t) := by
  have : revL t 3 = -t 3 := rfl
  rw [cov, Pi.neg_apply, this, neg_neg, Pi.neg_apply, rev_n, cov,
    map_sub, map_smul, map_smul, rev_normal, rev_s, neg_smul, smul_neg]

theorem sign_self (i) : sign i * sign i = 1 := by
  fin_cases i <;> simp [sign]

theorem dot_rev (t u : KV 4) : revL t ⬝ᵥ revL u = t ⬝ᵥ u := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [rev_apply, rev_apply, mul_mul_mul_comm, sign_self, one_mul]

theorem Safe.reversed (h : Safe M t) (k : Safe N u)
    (hm : ∀ i j, N i j = sign i * sign j * M i j)
    (hu : u = -revL t) :
    normal N u = revL (normal M t) := by
  have mv (v : KV 4) : N *ᵥ revL v = revL (M *ᵥ v) := by
    ext i
    rw [rev_apply]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hm, rev_apply, mul_mul_mul_comm, mul_assoc (sign i), sign_self, mul_one]
  have c : cov u = revL (cov t) := by rw [hu, cov_rev]
  have r : raw N u = revL (raw M t) := by
    rw [raw, c, ← h.lower, ← mv, k.invert]
  rw [normal, normal, normSq, normSq, c, r, dot_rev, map_smul]

/-! ### Regularity -/

variable {w v q : ℝ} {g g' : Metric} {a b : Change} {x : KV 4}

theorem ad_normal [ArcTheory] [ElemTheory]
    (hg : Adapted w (sleeve w) g) (ha : Adapted w (sleeve w) a)
    (hs : ∀ x ∈ sleeve w, Safe (g x) (a x)) :
    Adapted w (sleeve w) (fun x => normal (g x) (a x)) := by
  have c : Adapted w (sleeve w) (fun x => cov (a x)) :=
    ((ha.apply _).smul (.const _)).sub ((ha.apply _).smul (.const _))
  have i : Adapted w (sleeve w) (fun x => (g x)⁻¹) :=
    ⟨⟨fun x => (hg.lifts.model x)⁻¹, fun _ hx _ hr =>
      (hg.lifts.models hx hr).inv_mat (hs _ hx).det.ne_zero⟩,
      fun _ hx => (hg.hol _ hx).matrix_invZ (fun _ hy => (hs _ (room hx hy)).det)⟩
  have r : Adapted w (sleeve w) (fun x => raw (g x) (a x)) :=
    ⟨i.lifts.mulVec c.lifts, fun _ hx => (i.hol _ hx).mulVecZ (c.hol _ hx)⟩
  have n : Adapted w (sleeve w) (fun x => normSq (g x) (a x)) :=
    .sum (t := Finset.univ) (fun j _ => (c.apply j).mul (r.apply j))
  refine Adapted.smul ?_ r
  exact ⟨n.lifts.sqrt.inv (fun _ hx => (root_cost (hs _ hx).norm_near).ne_zero),
    fun _ hx => factor_hol.comp (n.hol _ hx) (fun _ hy => (hs _ (room hx hy)).norm_near)⟩

/-! ## Tangential derivative -/

def tan (a : Change) (x : KV 4) : KV 4 := difZ (chart a) x s

theorem across (hx : x ∈ sleeve w) (t : K) : x + t • s ∈ sleeve w := by
  simpa only [mem, Pi.add_apply, Pi.smul_apply, show s 2 = 0 from rfl, smul_zero, add_zero]
    using hx

namespace Mist

variable [ArcTheory]

theorem tan_ad [TransferTheory] [FilterTheory] (ha : Mist w a) :
    Adapted w (sleeve w) (tan a) :=
  ha.ad.difZ_along (.const s) width

theorem has_tan (ha : Mist w a) (hx : x ∈ sleeve w) :
    HasDifZ (chart a) x s (tan a x) :=
  (ha.ad.atZ hx).hasDifZ _

theorem tangent (ha : Mist w a) (hx : x ∈ sleeve w) : High 0 (tan a x - s) := by
  rw [tan, (ha.has_chart hx s).difZ, show s 2 = 0 from rfl, zero_smul, zero_add,
    add_sub_cancel_left]
  simpa only [add_neg_cancel] using (mem.mp hx).smul_price (ha.price_dif hx 3)

theorem tan_shift (ha : Mist w a) (hx : x ∈ sleeve w) {z} (hz : Shift z) :
    tan a (x+z) = tan a x := by
  apply HasDifZ.difZ
  have d := (ha.has_tan hx).add (.const z)
  rw [add_zero] at d
  refine d.congr_line (Filter.Eventually.of_forall fun t => ?_)
  rw [add_right_comm x z, ha.move (across hx t) hz]

theorem tan_rev (ha : Mist w a) (hx : x ∈ sleeve w) :
    tan a (revL x) = -revL (tan a x) := by
  rw [tan, ← neg_eq_iff_eq_neg, ← (ha.ad.atZ (rev_mem hx)).difZ_dir_neg]
  apply HasDifZ.difZ
  refine ((ha.has_tan hx).linear revL).congr_line (Filter.Eventually.of_forall fun t => ?_)
  rw [← ha.reverse_chart (across hx t), map_add, map_smul, rev_s]

/-- Key gain. Estimate on discs within the leaf. -/
theorem tan_diff (ha : Mist w a) (hb : Mist w b)
    (hw : w ≤ v) (h : Close v q a b) :
    Close v (q + (v-w)) (tan a) (tan b) := by
  intro x hx
  have hx' := sleeve_anti hw hx
  have hol : Hol (fun t : K => chart a (x + t • s) - chart b (x + t • s))
      (disc w 0) := by
    refine ((ha.ad.hol _ hx').sub (hb.ad.hol _ hx')).comp
      (.add (.const x) (.smul .id (.const s))) ?_
    intro t ht
    have ht' := mem_disc.mp ht
    rw [sub_zero] at ht'
    apply add_mem_disc
    simpa only [add_zero] using ht'.smul_price (price_unit 3)
  have k := hol.price_difZ_disc (fun t _ => (h.high_chart (across hx t)).price)
    mem_disc_self Price.one
  rw [difZ_line (f := fun y => chart a y - chart b y),
    ((ha.has_tan hx').sub (hb.has_tan hx')).difZ, add_zero, add_sub_assoc] at k
  exact k

end Mist

theorem shift_unit {i : Fin 4} (hi : i < 2) (t : K) : Shift (t • unit i) := by
  have h₃ : 3 ≠ i := (hi.trans (by decide)).ne'
  refine .inl ⟨(t • unit i) 0, (t • unit i) 1, ?_⟩
  ext j
  fin_cases j <;> simp [unit, hi.ne', h₃]

theorem Mist.low (ha : Mist w a) (hx : x ∈ sleeve w) {i : Fin 4} (hi : i < 2) :
    HasDifZ (chart a) x (unit i) (unit i) :=
  (HasDifZ.id (x := chart a x)).congr_line
    (Filter.Eventually.of_forall fun t => (ha.move hx (shift_unit hi t)).symm)

/-! ## Solve the normal equation -/

def rhs (g : Metric) (a : Change) (x : KV 4) : KV 4 :=
  normal (g (chart a x)) (tan a x) - e

def step (g : Metric) (a : Change) : Change := average (rhs g a)

public def solved (g : Metric) : Change := fix (step g)

namespace Good

public theorem restrict (hg : Good w g) (hw : w ≤ v) : Good v g where
  toAdapted := (hg.toAdapted.mono hw).restrict (sleeve_anti hw)
  nonneg := hg.nonneg.trans hw
  val hx := hg.val (sleeve_anti hw hx)
  det hx := hg.det (sleeve_anti hw hx)
  row hx := hg.row (sleeve_anti hw hx)
  symm hx := hg.symm (sleeve_anti hw hx)
  toric hx := hg.toric (sleeve_anti hw hx)
  periodic hx := hg.periodic (sleeve_anti hw hx)
  rev hx := hg.rev (sleeve_anti hw hx)

theorem shift (hg : Good w g) (hx : x ∈ sleeve w) {z} (hz : Shift z) :
    g (x + z) = g x := by
  rcases hz with ⟨t, y, rfl⟩|d
  · exact hg.toric hx t y
  · exact hg.periodic hx d

variable [ArcTheory]

theorem safe (hg : Good w g) (ha : Mist w a) (hx : x ∈ sleeve w) :
    Safe (g (chart a x)) (tan a x) :=
  have hy := ha.into hx
  ⟨hg.val hy, hg.det hy, hg.symm hy, hg.row hy, ha.tangent hx⟩

variable [ElemTheory] [TransferTheory] [FilterTheory]

theorem rhs_mist (hg : Good w g) (ha : Mist w a) : Mist w (rhs g a) where
  toAdapted := (ad_normal
    (hg.toAdapted.comp_of_disc ha.ad (fun _ => ha.into) (fun _ => ha.maps_disc))
    ha.tan_ad (fun _ => hg.safe ha)).sub (.const _)
  tiny hx := (hg.safe ha hx).normal_near
  even hx hz := by rw [rhs, rhs, ha.move hx hz, hg.shift (ha.into hx) hz, ha.tan_shift hx hz]
  rev hx := by
    rw [rhs, rhs, map_sub, rev_normal]
    congr 1
    apply (hg.safe ha hx).reversed (hg.safe ha (rev_mem hx)) _ (ha.tan_rev hx)
    rw [ha.reverse_chart hx]
    exact hg.rev (ha.into hx)

variable [IntegrationTheory] [GenericTheory]

theorem improves (hg : Good w g) (hg' : Good w g')
    (ha : Mist w a) (hb : Mist w b)
    (hw : w ≤ v) (h : Close v q a b) (k : Close v (q + (v-w)) g g') :
    Close v (q + (v-w)) (step g a) (step g' b) := by
  apply Close.avg _ ((hg.rhs_mist ha).mono hw) ((hg'.rhs_mist hb).mono hw)
  intro x hx
  rw [rhs, rhs, sub_sub_sub_cancel_right]
  have hx' := sleeve_anti hw hx
  exact (hg.safe ha hx').normal_diff (hg'.safe hb hx')
    (close_comp hg.hol (fun _ => hg.val) ha hb hw h k hx)
    (ha.tan_diff hb hw h hx)

theorem contract (hg : Good w g) : Contract w (step g) :=
  ⟨fun ha => (hg.rhs_mist ha).avg, fun ha hb hw h => hg.improves hg ha hb hw h (.refl _)⟩

public theorem compare (hg : Good w g) (hg' : Good w g') (k : Close w p g g') :
    Close w p (solved g) (solved g') := by
  apply hg.contract.compare hg'.contract
  intro _ _ ha hb h
  have := hg.improves hg' ha hb le_rfl h
  rw [sub_self, add_zero] at this
  exact this k

public theorem mist (hg : Good w g) : Mist w (solved g) :=
  hg.contract.mist_fix

/-! ## Gaussian property -/

theorem has_normal (hg : Good w g) (hx : x ∈ sleeve w) :
    HasDifZ (chart (solved g)) x e
      (normal (g (chart (solved g) x)) (tan (solved g) x)) := by
  have d := HasDifZ.id.add ((hg.rhs_mist hg.mist).dif_avg hx)
  rw [show e + rhs g (solved g) x = _ from add_sub_cancel _ _] at d
  refine d.congr ⟨w, fun y hy => ?_⟩
  simp only [Set.mem_ofPred_eq]
  have eqn : solved g y = average (rhs g (solved g)) y :=
    hg.contract.fixed (room hx hy)
  rw [chart, eqn]

omit [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] in
private theorem col_eq {i v} (h : HasDifZ a x (unit i) v) :
    (jac a x)ᵀ i = v :=
  funext fun j => (h.apply j).difZ

public theorem outcome (hg : Good w g) :
    Outcome w g (chart (solved g)) (chart (back (solved g))) where
  forward := hg.mist.nice
  backward := hg.mist.mist_back.nice
  left_inv := hg.mist.left_inv
  right_inv := hg.mist.right_inv
  row hx := (hg.safe hg.mist hx).pull _
    (fun _ hi => col_eq (hg.mist.low hx hi))
    (col_eq (hg.mist.has_tan hx))
    (col_eq (hg.has_normal hx))

/-! ## If the metric already has the good row -/

public theorem fixed (hg : Good w g) (hrow : ∀ x ∈ sleeve w, g x 2 = e)
    (hx : x ∈ sleeve w) :
    chart (solved g) x = x ∧ chart (back (solved g)) x = x := by
  have h : EqOn (step g 0) 0 (sleeve w) := by
    intro y hy
    rw [step, average]
    refine Eq.trans ?_ (integralZ_zero (boxZ (0 : K) 1))
    refine integralZ_congr' (fun t ht => ?_)
    have hz := toward_mem hy ht
    have c : chart 0 = fun x => x := by funext; simp [chart]
    have ts : tan 0 (toward y t) = s := by rw [tan, c]; exact HasDifZ.id.difZ
    have k := hg.safe Mist.zero hz
    rw [ts, c] at k
    rw [rhs, ts, c, k.straight (hrow _ hz), sub_self]
  have h0 : solved g x = 0 := hg.contract.at_zero h hx
  have hf : chart (solved g) x = x := by rw [chart, h0, smul_zero, add_zero]
  have hi := hg.mist.left_inv hx
  rw [hf] at hi
  exact ⟨hf, hi⟩

end Good

end

open ZoomCalc

@[instance_reducible, expose] public def build [ArcTheory] [ElemTheory] [TransferTheory]
    [FilterTheory] [IntegrationTheory] [GenericTheory] : Theory where
  φ _ g := chart (solved g)
  ψ _ g := chart (back (solved g))
  outcome hg := hg.outcome
  compare hg hg' e₁ e₂ _ k _ hx :=
    have h := hg.restrict e₁
    have h' := hg'.restrict e₂
    have cmp := h.compare h' (fun x => k x)
    ⟨cmp.high_chart hx, (h.mist.compare_back h'.mist cmp).high_chart hx⟩
  fixed hg h _ hx := hg.fixed h hx

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.RG.build

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RG
