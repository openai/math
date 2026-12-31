module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Frozen.Stable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Calc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Local Schauder estimates with recovery of higher regularity

This file proves the Schauder estimates at all orders, assuming
frozen stability, as in `Reg.Symbol`.

1. Passing from an improvement property to a local estimate by
   a natural scale of Hölder norms.
2. The order-zero case: the improvement follows by freezing.
   See `Frozen.prior`.
3. Through calculus for working up to a boundary.
4. Recovering normal-normal regularity.
5. Higher orders: induction with tangential difference quotients.
   See `Frozen.regular`, `Frozen.regular_interior`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Frozen

set_option autoImplicit false

noncomputable section

open Filter Set Metric Ultra
open scoped Topology FastInstances FastInstances.Normed

variable {n : ℕ} {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {s : Option (Fin n)} {α : ℝ}

/-!
## Part 1. A local estimate from an improvement property

Here we prove the abstract part of the local estimate. Roughly:
if on small patches after zoom and normalization we can improve
a Hölder bound on a slightly smaller patch (down to the desired cost),
then we have the actual Hölder estimate. We also need an a priori bound
at an arbitrary cost.

The argument is to take the least envelope over patch radii up to an
infinitesimal limit, charging derivative costs at a width given by
the radius gap. Rescaling the estimates at half the width, the envelope
cannot be too large or it would improve.

In the sequel the improvement will come from freezing the symbol
of a differential operator.
-/

section

variable {k : ℕ}

/-! ### Scaling -/

section

variable {C r rd R L : ℝ} {v w : Set (V n)} {u : V n → E} {x : V n}

public theorem hb_zoom (h : HB α k v u C)
    (hm : MapsTo (zoom x r) w v)
    (ha : α ∈ Ioo 0 1)
    (hr : 0 < r) (hrd : 1 ≤ rd) (hle : r ≤ rd) :
    HB α k w (u ∘ zoom x r) (rd^(k+1) * C) := by
  have hp (i : ℕ) (hi : i ≤ k) : r^i ≤ rd^k :=
    (pow_le_pow_left₀ hr.le hle i).trans (pow_le_pow_right₀ hrd hi)
  have hp' : r^α ≤ rd :=
    (Real.rpow_le_rpow hr.le hle ha.1.le).trans
      ((Real.rpow_le_rpow_of_exponent_le hrd ha.2.le).trans_eq (Real.rpow_one _))
  have hd : 0 ≤ rd := zero_le_one.trans hrd
  refine ⟨fun y hy => (h.cd _ (hm hy)).comp y (contDiff_zoom x r).contDiffAt, ?_, ?_⟩
  · intro l hl y hy
    rw [pds_zoom, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul ((hp _ hl).trans (pow_le_pow_right₀ hrd (Nat.le_succ k)))
      (h.bound l hl _ (hm hy)) (norm_nonneg _) (by positivity)
  · intro l hl y hy z hz
    rw [pds_zoom, pds_zoom, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity), pow_succ]
    refine (mul_le_mul (hp _ hl) (h.holder l hl _ (hm hy) _ (hm hz))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [dist_zoom, abs_of_pos hr, Real.mul_rpow hr.le dist_nonneg,
      mul_right_comm (rd ^ k) rd C, mul_assoc, mul_assoc]
    gcongr
    exact h.nonneg (hm hy)

/-- Envelope predicate at cutoff L. -/
def Envelope (α : ℝ) (s : Option (Fin n)) (x : V n) (L : ℝ)
    (u : V n → E) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ R r : ℝ, 1 ≤ R → 0 < r → r * (R+1) ≤ L →
    HB α 2 (patch s R) (u ∘ zoom x r) M

theorem hb_closed : IsClosed {M | HB α k v u M} := by
  refine isClosed_iff_frequently.mpr fun M (h : ∃ᶠ M in 𝓝 M, HB α k v u M) => ?_
  obtain ⟨_, hb⟩ := h.exists
  exact ⟨hb.cd, fun l hl y hy =>
    ge_of_tendsto_of_frequently tendsto_id (h.mono fun _ h => h.bound l hl y hy),
    fun l hl y hy z hz => ge_of_tendsto_of_frequently (tendsto_id.mul_const _)
      (h.mono fun _ h => h.holder l hl y hy z hz)⟩

theorem envelope_closed : IsClosed {M | Envelope α s x L u M} := by
  simp only [Envelope, ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_const continuous_id).inter <|
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => hb_closed

public theorem zoom_dist (hr : 0 < r) (x y : V n) :
    dist (zoom x r y) x = r * dist y 0 := by
  simpa only [zoom_zero, abs_of_pos hr] using dist_zoom x r y 0

public theorem maps_patch (hx : Tan s x) (hr : 0 < r) (hle : r * R ≤ L) :
    MapsTo (zoom x r) (patch s R) (ball x L ∩ domain s) := by
  intro y hy
  refine ⟨?_, (hx.dom_zoom hr y).mpr hy.2⟩
  rw [mem_ball, zoom_dist hr]
  exact (mul_lt_mul_of_pos_left hy.1 hr).trans_le hle

theorem exists_least (ha : α ∈ Ioo 0 1) (hx : Tan s x)
    (hL : L ≤ 1) (hb : HB α 2 (ball x L ∩ domain s) u C) :
    ∃ M, Envelope α s x L u M ∧ ∀ D, Envelope α s x L u D → M ≤ D := by
  let t := {M | Envelope α s x L u M}
  have hne : t.Nonempty := by
    refine ⟨|C|, abs_nonneg _, fun R r hR hr hle => ?_⟩
    have hi : r * R ≤ L := by rw [mul_add, mul_one] at hle; linarith
    have hr1 := (le_mul_of_one_le_right hr.le hR).trans (hi.trans hL)
    exact (hb_zoom hb (maps_patch hx hr hi) ha hr le_rfl hr1).mono
      (by rw [one_pow, one_mul]; exact le_abs_self _)
  have hm : IsLeast t (sInf t) :=
    envelope_closed.isLeast_csInf hne ⟨0, fun _ h => h.1⟩
  exact ⟨_, hm.1, fun _ h => hm.2 h⟩

/-- Returning from half the width. -/
theorem double (ha : α ∈ Ioo 0 1) (hC : 0 ≤ C)
    (h : HB α 2 (patch s (2*R)) (u ∘ zoom x (r/2)) (C/256)) :
    HB α 2 (patch s R) (u ∘ zoom x r) (C/2) := by
  have h' := hb_zoom h (maps_patch (Tan.zero s) zero_lt_two le_rfl)
    ha zero_lt_two (by norm_num) le_rfl
  rw [show (u ∘ zoom x (r/2)) ∘ zoom 0 2 = u ∘ zoom x r by
    ext y; simp only [Function.comp_apply, zoom, zero_add, smul_smul,
      div_mul_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]] at h'
  exact h'.mono (by linarith)

end

/-! ### Ultrapower improvement lemma -/

@[expose] public def localD (s : Option (Fin n)) (x y : Hy (V n)) : Prop :=
  Halo x y ∧ Ev (y ∈ domain s)

@[expose] public def localE (s : Option (Fin n)) (x y : Hy (V n)) : Prop :=
  Halo x y ∧ Ev (y ∈ edge s)

@[expose] public def Step (α : ℝ) (s : Option (Fin n)) (x : Hy (V n))
    (u : Hy (V n → E)) (C : Hy ℝ) : Prop :=
  ∀ R r M : Hy ℝ, Ev (1 ≤ R) → Ev (0 < r) → r * (R+1) ≺ 1 →
    Ev (0 < M) → C ≺ M →
    Ev (HB α 2 (patch s (R+1)) (u ∘ zoom x r) M) →
    Ev (HB α 2 (patch s R) (u ∘ zoom x r) (M/256))

variable {u : Hy (V n → E)} {C D M L : Hy ℝ} {x : Hy (V n)}

theorem improve (ha : α ∈ Ioo 0 1) (hs : Step α s x u C) (hL : L ≺ 1)
    (h : Ev (Envelope α s x L u M)) (hc : C ≺ M) :
    Ev (Envelope α s x L u (M/2)) := by
  have hp : Ev (0 < M) := by
    filter_upwards [h, hc.nz] with _ h hne using lt_of_le_of_ne h.1 (Ne.symm hne)
  refine ev_and.mpr ⟨hp.mono (fun hm => by positivity), ev_forall.mpr fun R =>
    ev_forall.mpr fun r => ev_imp.mpr fun hR => ev_imp.mpr fun hr =>
    ev_imp.mpr fun hle => ?_⟩
  have hb : Ev (HB α 2 (patch s (2*R+1)) (u ∘ zoom x (r/2)) M) := by
    filter_upwards [h, hR, hr, hle] with _ h hR hr hle
    exact h.2 _ _ (by linarith) (by positivity) (by linarith)
  have ht : r/2 * (2*R+1) ≺ 1 := by
    refine Bound.trans_strict (.of_le ?_ ?_) hL
    · filter_upwards [hr, hR] with _ hr hR using mul_nonneg (by positivity) (by linarith)
    · filter_upwards [hr, hle] with _ hr hle; linarith
  filter_upwards [hs _ _ _ (hR.mono fun hR => by linarith)
    (hr.mono fun hr => by positivity) ht hp hc hb, hp] with _ he hp using double ha hp.le he

theorem envelope (ha : α ∈ Ioo 0 1) (hs : Step α s x u C) (hL : L ≺ 1)
    (hx : Ev (Tan s x)) (hu : HC α 2 (localD s x) u D) :
    ∃ M : Hy ℝ, M ≲ C ∧ Ev (Envelope α s x L u M) := by
  obtain ⟨b, hb, d, _, hd⟩ := hc_halo_on_iff.mp hu
  have hLb : Ev (L ≤ min b 1) := by
    filter_upwards [hL.lt_mul (lt_min hb zero_lt_one)] with _ h
    simpa only [abs_one, mul_one] using ((le_abs_self L).trans h.le)
  have he : Ev (∃ M, Envelope α s x L u M ∧ ∀ d, Envelope α s x L u d → M ≤ d) := by
    filter_upwards [hd, hLb, hx] with _ hd hle hx
    rw [le_min_iff] at hle
    exact exists_least ha hx hle.2
      (hd.subset (inter_subset_inter_left _ (ball_subset_ball hle.1)))
  obtain ⟨M, h⟩ := ev_exists.mp he
  refine ⟨M, ?_, h.left⟩
  by_contra hn
  have hc : C ≺ M := hn
  refine ev_const.mp (show Ev False from ?_)
  filter_upwards [improve ha hs hL h.left hc, hc.nz, h] with _ himp hne h
  exact hne (by linarith [h.1.1, h.2 _ himp])

theorem standard_zoom (ha : α ∈ Ioo 0 1) (hs : Step α s x u C)
    (hx : Ev (Tan s x)) (hu : HC α 2 (localD s x) u D) :
    ∃ r : ℝ, 0 < r ∧ ∃ d : ℝ, 0 < d ∧ Ev (HB α 2 (patch s 1) (u ∘ zoom x r) (d * |C|)) := by
  by_contra hn
  obtain ⟨i, hi, hbad⟩ :=
    overspill (fun i =>
      ¬ HB α 2 (patch s 1) (u ∘ zoom x (1/((i:ℝ)+1))) ((i+1) * |C|)) fun _ =>
        ev_not.mpr fun h => hn ⟨_, by positivity, _, by positivity, h⟩
  let r : Hy ℝ := 1/((i:ℝ)+1)
  have ht : Near (𝓝 0) (r * (1+1)) := by
    simpa only [Near, zero_mul] using
      (hi.map tendsto_one_div_add_atTop_nhds_zero_nat).tendsto.mul_const (1+1:ℝ)
  have hL : r * (1+1) ≺ 1 := by
    have := (halo_std ..).mpr ht
    simp only [Halo, Real.dist_eq, sub_zero] at this
    exact (abs_same _).2.trans_strict this
  obtain ⟨M, ⟨d, _, hd⟩, h⟩ := envelope ha hs hL hx hu
  apply ev_not.mp hbad
  filter_upwards [h, hd, near_atTop.mp (hi.map tendsto_natCast_atTop_atTop) d]
    with _ h hd hle
  exact (h.2 1 r le_rfl (by unfold r; positivity) le_rfl).mono
    ((le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_right
      (hle.trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _))))

theorem unzoom (ha : α ∈ Ioo 0 1) {r d : ℝ} (hr : 0 < r) {x : V n}
    (hx : Tan s x) {u : V n → E}
    (h : HB α 2 (patch s 1) (u ∘ zoom x r) d) :
    HB α 2 (ball x r ∩ domain s) u ((max 1 r⁻¹)^3 * d) := by
  let g := zoom (-(r⁻¹ • x)) r⁻¹
  have he (y) : zoom x r (g y) = y := by
    convert zoom_inv x hr.ne' y using 2
    rw [smul_sub, sub_eq_add_neg, add_comm]
    rfl
  have hm : MapsTo g (ball x r ∩ domain s) (patch s 1) := by
    intro y hy
    refine ⟨mem_ball.mpr ((mul_lt_mul_iff_right₀ hr).mp ?_), (hx.dom_zoom hr _).mp ?_⟩
    · rw [← zoom_dist hr x, he, mul_one]
      exact hy.1
    · rw [he]; exact hy.2
  rw [show u = (u ∘ zoom x r) ∘ g from
    funext fun y => congrArg u (he y).symm]
  exact hb_zoom h hm ha (inv_pos.mpr hr) (le_max_left ..) (le_max_right ..)

/-- A small-scale improvement implies the local Schauder bound,
given an a priori estimate. -/
public theorem of_step (ha : α ∈ Ioo 0 1) (hs : Step α s x u C)
    (hx : Ev (Tan s x)) (hu : HC α 2 (localD s x) u D) :
    HC α 2 (localD s x) u C := by
  obtain ⟨r, hr, d, hd, h⟩ := standard_zoom ha hs hx hu
  refine hc_halo_on_iff.mpr ⟨r, hr, (max 1 r⁻¹)^3 * d, by positivity, ?_⟩
  filter_upwards [hx, h] with _ hx h
  rw [mul_assoc]
  exact unzoom ha hr hx h

end

/-!
## Part 2. The Schauder estimate at order zero

After rescaling, the principal coefficients are arbitrarily close
(in Hölder norm) to the frozen ones; also the lower order coefficients
become small. Thus the improvement property for frozen symbols gives
the small-scale improvement needed to conclude the local estimate by
the envelope argument.

This part also packages the hypotheses for the higher-order bootstrap.
-/

section

variable {k : ℕ} {x : Hy (V n)}

/-! ### Hypotheses on a full or half halo -/

public structure Operator (α : ℝ) (k : ℕ) (s : Option (Fin n)) (x : Hy (V n))
    (A : BulkSym n E G) (B : BoundarySym n E F)
    (L : Hy (V n → Bulk n E G)) (N : Hy (V n → Boundary n E F)) : Prop where
  range : α ∈ Ioo 0 1
  center : Ev (Tan s x)
  stable : (A, B) ∈ stableSet α s
  near_a : Halo A (principal (L x))
  near_b : Halo B (boundaryPrincipal (N x))
  left : HC α k (localD s x) L 1
  edge : HC α (k+1) (localD s x) N 1

public structure Problem (α : ℝ) (k : ℕ) (s : Option (Fin n)) (x : Hy (V n))
    (L : Hy (V n → Bulk n E G)) (N : Hy (V n → Boundary n E F))
    (u : Hy (V n → E)) (f : Hy (V n → G)) (g : Hy (V n → F)) (C : Hy ℝ) : Prop where
  data : HC α k (localD s x) f C
  bdry : HC α (k+1) (localD s x) g C
  rough : ∃ D : Hy ℝ, HC α 2 (localD s x) u D
  sup : ∀ y : Hy (V n), localD s x y → ‖u y‖ ≲ C
  bulk : ∀ y : Hy (V n), localD s x y → Ev (L y (state u y) = f y)
  side : ∀ y : Hy (V n), localE s x y → Ev (N y (u y, grad u y) = g y)

variable {A : BulkSym n E G} {B : BoundarySym n E F}
  {L : Hy (V n → Bulk n E G)} {N : Hy (V n → Boundary n E F)}
  {u : Hy (V n → E)} {f : Hy (V n → G)} {g : Hy (V n → F)} {C : Hy ℝ}

public theorem Operator.normal (h : Operator α k s x A B L N) :
    Normal s A := (interior_subset h.stable).2

public theorem hc_principal {U : Hy (V n) → Prop} (h : HC α k U L C) :
    HC α k U (fun y => principal (L y)) C := by
  unfold principal
  exact h.map principalL

public theorem hc_boundaryPrincipal {U : Hy (V n) → Prop} (h : HC α k U N C) :
    HC α k U (fun y => boundaryPrincipal (N y)) C := by
  unfold boundaryPrincipal
  exact h.map boundaryPrincipalL

/-! ### Rescaling the equation -/

section

variable (l : Bulk n E G) (p : Boundary n E F) (R M : ℝ)

def eb (A : BulkSym n E G) (q : State n E) (z : G) :=
  (R * R) • (M⁻¹ • z)
    - l (R • (R • q.1), R • q.2.1, 0)
    - (principal l - A) q.2.2

def es (B : BoundarySym n E F) (q : E × Grad n E) (z : F) :=
  R • (M⁻¹ • z)
    - p (R • q.1, 0)
    - (boundaryPrincipal p - B) q.2

variable {v : V n → E} {a y : V n}

def scale (v : V n → E) (a : V n) := M⁻¹ • (v ∘ zoom a R)

theorem scale_bulk {z} (h : l (state v (zoom a R y)) = z) :
    eb l R M A (state (scale R M v a) y) z = A (hess (scale R M v a) y) := by
  let w := scale R M v a
  have he : (R*R) • (M⁻¹ • state v (zoom a R y)) =
      (R • (R • w y), R • grad w y, 0) + ((0, 0, hess w y) : State n E) := by
    simp only [w, scale, grad_smul, hess_smul, grad_zoom, hess_zoom,
      Pi.smul_apply, Function.comp_apply, state, Prod.smul_mk, Prod.mk_add_mk,
      add_zero, zero_add]
    rw [smul_comm M⁻¹ R, smul_comm M⁻¹ (R^2), sq]
    simp only [mul_smul]
  rw [eb, ← h, ← map_smul, ← map_smul, he, map_add]
  change _ - l (R • (R • w y), R • grad w y, 0)
    - (l (0, 0, hess w y) - _) = _
  rw [add_sub_cancel_left, sub_sub_cancel]
  rfl

theorem scale_side {z} (h : p (v (zoom a R y), grad v (zoom a R y)) = z) :
    es p R M B (scale R M v a y, grad (scale R M v a) y) z =
      B (grad (scale R M v a) y) := by
  let w := scale R M v a
  have he : R • (M⁻¹ • (v (zoom a R y), grad v (zoom a R y))) =
      (R • w y, 0) + ((0, grad w y) : E × Grad n E) := by
    simp only [w, scale, grad_smul, grad_zoom,
      Pi.smul_apply, Function.comp_apply, Prod.smul_mk, Prod.mk_add_mk,
      add_zero, zero_add]
    rw [smul_comm M⁻¹ R]
  rw [es, ← h, ← map_smul, ← map_smul, he, map_add]
  change _ - p (R • w y, 0) - (p (0, grad w y) - _) = _
  rw [add_sub_cancel_left, sub_sub_cancel]
  rfl

end

variable {r R d M : Hy ℝ}

/-! ### Cost bookkeeping -/

theorem inv_tiny (h : C ≺ M) : M⁻¹ * C ≺ 1 := by
  apply little_one_iff.mp
  have he : Ev (M⁻¹ * M = 1) := h.nz.mono inv_mul_cancel₀
  exact ((Bound.refl _).mul_little h.little).trans_bound (.of_ev_eq he)

theorem tiny_merge (h : C ≺ 1) (h' : M ≺ 1) :
    ∃ d : Hy ℝ, d ≺ 1 ∧ C ≲ d ∧ M ≲ d :=
  (bound_total C M).elim (fun e => ⟨M, h', e, .rfl⟩) fun e => ⟨C, h, .rfl, e⟩

theorem le_tiny (h : C ≺ 1) {δ : ℝ} (hδ : 0 < δ) : Ev (C ≤ δ) := by
  filter_upwards [h.lt_mul hδ] with _ hb
  simpa only [abs_one, mul_one] using (le_abs_self C).trans hb.le

theorem tiny_hb {w : Hy (Set (V n))} (hd : d ≺ 1)
    (h : HC α k (fun y => Ev (y ∈ w)) u d) {δ : ℝ} (hδ : 0 < δ) :
    Ev (HB α k w u δ) := by
  obtain ⟨b, _, hb⟩ := hc_internal_iff.mp h
  filter_upwards [hb, le_tiny (((abs_same d).1.const_mul b).trans_strict hd) hδ]
    with _ hh he using hh.mono he

theorem hc_congr_zero {w : Hy (V n) → Prop} {v : Hy (V n → E)}
    (h : HC α 0 w u C)
    (hd : ∀ y : Hy (V n), w y → Ev (ContDiffAt ℝ 0 v y))
    (he : ∀ y : Hy (V n), w y → Ev (u y = v y)) :
    HC α 0 w v C := by
  refine HC.order_zero hd (fun y hy => ?_) fun y hy z hz => ?_
  · exact (h.val y hy).congr ((he y hy).mono (congrArg _)) (.of_forall rfl)
  · refine (h.diff y hy z hz).congr ?_ (.of_forall rfl)
    filter_upwards [he y hy, he z hz] with _ hy hz
    rw [hy, hz]

/-- Zoom data, d an error budget. -/
structure Lens (α : ℝ) (s : Option (Fin n)) (x : Hy (V n)) (R r d : Hy ℝ) : Prop where
  alpha : 0 < α
  pos : Ev (0 < r)
  one : Ev (1 ≤ R)
  center : Ev (Tan s x)
  width : r * (R+1) ≺ 1
  rate : (r * (R+1))^α ≲ d
  r_cost : r ≲ d
  tiny : d ≺ 1

theorem le_width (hr : Ev (0 < r)) (hR : Ev (1 ≤ R)) :
    Ev (r ≤ r * (R+1)) := by
  filter_upwards [hr, hR] with _ hr hR
    using le_mul_of_one_le_right hr.le (by linarith)

local notation "P" => (fun y : Hy (V n) => Ev (y ∈ patch s (R+1)))

namespace Lens
variable (l : Lens α s x R r d)
include l

theorem bnd : r ≲ 1 := l.r_cost.trans l.tiny.bound

theorem center_mem : localD s x x :=
  ⟨.refl _, l.center.mono Tan.mem⟩

theorem dist_le (y : Hy (V n)) (hy : P y) :
    Ev (dist (zoom x r y) x ≤ r * (R+1)) := by
  filter_upwards [l.pos, hy] with _ hr hy
  rw [zoom_dist hr]
  exact mul_le_mul_of_nonneg_left (mem_ball.mp hy.1).le hr.le

theorem maps (y : Hy (V n)) (hy : P y) : localD s x (zoom x r y) := by
  refine ⟨(Bound.of_le (.of_forall dist_nonneg) (l.dist_le y hy)).trans_strict l.width, ?_⟩
  filter_upwards [l.pos, l.center, hy] with _ hr hx hy using (hx.dom_zoom hr y).mpr hy.2

theorem maps_edge (y : Hy (V n)) (hy : Ev (y ∈ ball 0 (R+1) ∩ edge s)) :
    localE s x (zoom x r y) := by
  refine ⟨(l.maps y (hy.mono fun hy => ⟨hy.1, edge_subset s hy.2⟩)).1, ?_⟩
  filter_upwards [l.pos, l.center, hy] with _ hr hx hy using (hx.edge_zoom hr y).mpr hy.2

theorem zoom_hc (h : HC α k (localD s x) u C) :
    HC α k P (fun y => u (zoom x r y)) C :=
  h.comp_zoom x l.alpha.le l.bnd l.maps

theorem rpow {a : Hy ℝ} (ha : Ev (0 ≤ a)) (hle : Ev (a ≤ r * (R+1))) :
    a^α ≲ d :=
  (bnd_rpow l.alpha.le ha (by
    filter_upwards [ha, hle] with _ ha hle using ha.trans hle) (.of_le ha hle)).trans l.rate

/-- Freezing. -/
theorem gain (h : HC α k (localD s x) u 1) (hz : ‖u x‖ ≲ d) :
    HC α k P (fun y => u (zoom x r y)) d := by
  refine HC.assembly (l.zoom_hc h).cd (fun y hy => ?_) (fun y hy z hz => ?_) ?_
  · have hb := h.diff _ (l.maps y hy) _ l.center_mem
    simp only [one_mul] at hb
    simpa only [sub_add_cancel] using bnd_norm_add
      (hb.trans (l.rpow (.of_forall dist_nonneg) (l.dist_le y hy))) hz
  · refine (h.diff _ (l.maps y hy) _ (l.maps z hz)).trans ?_
    have hr := l.rpow (l.pos.mono le_of_lt) (le_width l.pos l.one)
    refine Bound.trans (.of_ev_eq ?_) (hr.mul .rfl)
    filter_upwards [l.pos] with _ hr
    rw [one_mul, dist_zoom, abs_of_pos hr, Real.mul_rpow hr.le dist_nonneg]
  · rintro m rfl i
    refine ((l.zoom_hc (h.pd i)).const_smul l.r_cost).of_mul_one.congr_f
      (.of_forall (funext (fun y => (pd_zoom x r u i y).symm)))

end Lens

/-! ### Error estimates -/

section

variable (o : Operator α 0 s x A B L N) (h : Problem α 0 s x L N u f g C)
  (l : Lens α s x R r d)
local notation "v" => scale r M u x

include l

theorem Lens.force (hf : HC α k (localD s x) f C) (hc : M⁻¹ * C ≲ d) (t : Hy ℝ) (ht : t ≲ 1) :
    HC α k P (fun y => t • (M⁻¹ • f (zoom x r y))) d :=
  ((((l.zoom_hc hf).const_smul (Bound.refl (M⁻¹))).mono hc).const_smul ht).of_one_mul

include o h

theorem bulk_error (hv : HC α 2 P v 1)
    (hc : M⁻¹ * C ≲ d) (ha : ‖principal (L x) - A‖ ≲ d) :
    HC α 0 P (fun y => A (hess v y)) d := by
  have hp : HC α 0 P (fun y => principal (L (zoom x r y)) - A) d :=
    l.gain (u := fun y => principal (L y) - A)
      ((hc_principal o.left).sub (HC.const (a := A) (.const _))) ha
  have hq := hv.state (k := 0)
  have h₀ := ((hq.fst.const_smul l.bnd).of_mul_one.const_smul l.r_cost).of_mul_one
  have h₁ := (hq.snd.fst.const_smul l.r_cost).of_mul_one
  have hb : HC α 0 P
      (fun y => eb (L (zoom x r y)) r M A (state v y) (f (zoom x r y))) d :=
    ((l.force h.data hc (r*r) (bnd_mul_left l.bnd l.bnd)).sub
      ((l.zoom_hc o.left).clm_apply (h₀.prodMk (h₁.prodMk .zero))).of_one_mul).sub
      (hp.clm_apply hq.snd.snd).of_mul_one
  exact hc_congr_zero hb (hq.snd.snd.map A).cd fun y hy =>
    (h.bulk _ (l.maps y hy)).mono (fun e => scale_bulk _ _ _ e)

theorem side_error (hv : HC α 2 P v 1)
    (hc : M⁻¹ * C ≲ d) (hb : ‖boundaryPrincipal (N x) - B‖ ≲ d) :
    ∃ g₀ : Hy (V n → F), HC α 1 P g₀ d ∧
      Ev (∀ y ∈ ball 0 (R+1) ∩ edge s, B (grad v y) = g₀ y) := by
  have hp : HC α 1 P (fun y => boundaryPrincipal (N (zoom x r y)) - B) d :=
    l.gain (u := fun y => boundaryPrincipal (N y)-B)
      ((hc_boundaryPrincipal o.edge).sub (HC.const (a := B) (.const _))) hb
  have h₀ := ((hv.lower (Nat.le_succ 1)).const_smul l.r_cost).of_mul_one
  refine ⟨fun y => es (N (zoom x r y)) r M B (v y, grad v y) (g (zoom x r y)), ?_, ?_⟩
  · exact ((l.force h.bdry hc r l.bnd).sub
      ((l.zoom_hc o.edge).clm_apply (h₀.prodMk .zero)).of_one_mul).sub
      (hp.clm_apply hv.grad).of_mul_one
  · exact ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      (h.side _ (l.maps_edge y hy)).mono fun e => (scale_side _ _ _ e).symm

theorem scaled_improvement
    (hv : Ev (HB α 2 (patch s (R+1)) v 1))
    (hc : M⁻¹ * C ≲ d) (ha : ‖principal (L x) - A‖ ≲ d)
    (hb : ‖boundaryPrincipal (N x) - B‖ ≲ d) :
    Ev (HB α 2 (patch s R) v (1/256)) := by
  obtain ⟨δ, hδ, hi⟩ := (interior_subset o.stable).1
  obtain ⟨g₀, hg, he⟩ := side_error o h l (.of_ev hv) hc hb
  have hz : Ev (∀ y ∈ patch s (R+1), ‖v y‖ ≤ δ) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => le_tiny ?_ hδ
    simp only [scale, Pi.smul_apply, Function.comp_apply, norm_smul, Real.norm_eq_abs]
    exact (((abs_same _).1.mul (h.sup _ (l.maps y hy))).trans hc).trans_strict l.tiny
  filter_upwards [l.one, hv, hz, tiny_hb l.tiny (bulk_error o h l (.of_ev hv) hc ha) hδ,
    tiny_hb l.tiny hg hδ, he] with _ hR hv hz hb hg he using hi _ hR _ hv hz hb _ hg he

end

/-! ### The estimate -/

theorem step (o : Operator α 0 s x A B L N) (h : Problem α 0 s x L N u f g C) :
    Step α s x u C := by
  intro R r M hR hr hw hM hc hv
  have ha := o.near_a
  have hb := o.near_b
  simp only [Halo, dist_eq_norm] at ha hb
  obtain ⟨_, hta, ha, hb⟩ := tiny_merge ha hb
  obtain ⟨_, htb, hw', hrate⟩ := tiny_merge hw (tiny_rpow o.range.1 hw)
  obtain ⟨_, htc, hac, hc⟩ := tiny_merge hta (inv_tiny hc)
  obtain ⟨d, hd, hbd, hcd⟩ := tiny_merge htb htc
  have hr' := Bound.of_le (hr.mono le_of_lt) (le_width hr hR)
  have l : Lens α s x R r d :=
    ⟨o.range.1, hr, hR, o.center, hw, hrate.trans hbd, hr'.trans (hw'.trans hbd), hd⟩
  have hv' : Ev (HB α 2 (patch s (R+1)) (scale r M u x) 1) := by
    filter_upwards [hv, hM] with _ hv hm
    apply (hv.const_smul M⁻¹).mono
    rw [abs_of_pos (inv_pos.mpr hm), inv_mul_cancel₀ hm.ne']
  filter_upwards [hM, scaled_improvement o h l hv' (hc.trans hcd)
    ((ha.trans hac).trans hcd) ((hb.trans hac).trans hcd)] with _ hm hb
  have ht := hb.const_smul M
  rwa [scale, smul_smul, mul_inv_cancel₀ hm.ne', one_smul,
    abs_of_pos hm, ← mul_div_assoc, mul_one] at ht

public theorem prior (o : Operator α 0 s x A B L N) (h : Problem α 0 s x L N u f g C) :
    HC α 2 (localD s x) u C :=
  let ⟨_, hu⟩ := h.rough
  of_step o.range (step o h) o.center hu

end

/-!
## Part 3. Through the boundary

Utilities to manage higher regularity of functions defined on a
closed half-space. "Through" regularity on a halo means agreement
there with some extension satisfying the requested bound. We show
in particular how to infer higher through regularity from information
on the partial derivatives.

Also a Fatou result inside the ultrapower, applied below at the end
of difference quotient estimates in tangential directions.
-/

section

variable {k : ℕ} {x : Hy (V n)} {C D : Hy ℝ} {u v w : Hy (V n → E)}

local notation "D₀" => localD s x

@[expose] public section
open SmoothBranching.Extensions

def Agrees (s : Option (Fin n)) (x : Hy (V n)) (u v : Hy (V n → E)) : Prop :=
  ∀ y : Hy (V n), localD s x y → Ev (u y = v y)

def Good (k : ℕ) (s : Option (Fin n)) (x : Hy (V n)) (u : Hy (V n → E)) : Prop :=
  ∀ y : Hy (V n), localD s x y → Ev (ContDiffAt ℝ k u y)

def Through (α : ℝ) (k : ℕ) (s : Option (Fin n)) (x : Hy (V n))
    (u : Hy (V n → E)) (C : Hy ℝ) : Prop :=
  ∃ v : Hy (V n → E), HC α k (localD s x) v C ∧ Agrees s x u v

theorem Good.lower (h : Good k s x u) {i : ℕ} (hi : i ≤ k) : Good i s x u :=
  fun y hy => (h y hy).mono fun h => h.of_le (by exact_mod_cast hi)

theorem good_of (h : HC α k D₀ u C) : Good k s x u := h.cd

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Agrees.symm (h : Agrees s x u v) : Agrees s x v u :=
  fun y hy => (h y hy).mono Eq.symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Agrees.trans (h : Agrees s x u v) (h' : Agrees s x v w) : Agrees s x u w :=
  fun y hy => ((h y hy).and (h' y hy)).mono fun e => e.1.trans e.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Agrees.loc (h : Agrees s x u v) {y : Hy (V n)} (hy : D₀ y) :
    Ev (u =ᶠ[𝓝[domain s] y] v) := by
  obtain ⟨r, hr, h⟩ := halo_saturate_on (domain s) (fun z => u z = v z) h
  filter_upwards [h, hy.1.ball hr] with _ h hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy), self_mem_nhdsWithin]
    with z h₁ h₂ using h _ ⟨h₁, h₂⟩

protected theorem Good.pd (h : Good (k+1) s x u) (i) : Good k s x (pd i u) :=
  fun _ hy => (h _ hy).mono fun h => h.pd i (by simp)

protected theorem Agrees.pd (h : Agrees s x u v) (hu : Good 1 s x u) (hv : Good 1 s x v)
    (i) : Agrees s x (pd i u) (pd i v) := by
  intro y hy
  filter_upwards [h.loc hy, hu y hy, hv y hy, hy.2] with _ he hu hv hy
  rw [← pdWithin_eq_pd (dom_uniq s y hy) (hu.differentiableAt (by simp)),
      ← pdWithin_eq_pd (dom_uniq s y hy) (hv.differentiableAt (by simp)),
      pdWithin, pdWithin, he.fderivWithin_eq_of_mem hy]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem agrees_pi {p q : Hy (V n → Grad n E)}
    (h : ∀ i, Agrees s x (fun y => p y i) (fun y => q y i)) :
    Agrees s x p q := by
  intro y hy
  have he : Ev (∀ i, p y i = q y i) := eventually_all.mpr fun i => h i y hy
  exact he.mono funext

protected theorem Agrees.grad (h : Agrees s x u v) (hu : Good 2 s x u) (hv : Good 2 s x v) :
    Agrees s x (grad u) (grad v) :=
  agrees_pi (h.pd (hu.lower (by decide)) (hv.lower (by decide)))

protected theorem Agrees.state (h : Agrees s x u v) (hu : Good 2 s x u) (hv : Good 2 s x v) :
    Agrees s x (state u) (state v) := by
  have hh : Agrees s x (hess u) (hess v) := agrees_pi fun i => agrees_pi fun j =>
    (h.pd (hu.lower (by decide)) (hv.lower (by decide)) j).pd (hu.pd j) (hv.pd j) i
  intro y hy
  filter_upwards [h y hy, h.grad hu hv y hy, hh y hy] with _ he hg hh
    using Prod.ext he (Prod.ext hg hh)

/-! ### Through calculus -/

namespace Through

theorem ofHC (h : HC α k D₀ u C) : Through α k s x u C :=
  ⟨u, h, fun _ _ => .of_forall rfl⟩

theorem actual (h : Through α k s x u C) (hd : Good k s x u) :
    HC α k D₀ u C :=
  let ⟨_, hv, he⟩ := h
  hv.congrOn (.of_forall (dom_uniq s)) hd he.symm

theorem congr (h : Through α k s x u C) (he : Agrees s x u v) :
    Through α k s x v C :=
  let ⟨_, hw, hew⟩ := h
  ⟨_, hw, he.symm.trans hew⟩

protected theorem pd (h : Through α (k+1) s x u C) (hd : Good 1 s x u) (i) :
    Through α k s x (pd i u) C :=
  let ⟨_, hv, he⟩ := h
  ⟨_, hv.pd i, he.pd hd ((good_of hv).lower (by omega)) i⟩

theorem within (h : Through α k s x u C) (y : Hy (V n)) (hy : D₀ y) :
    Ev (ContDiffWithinAt ℝ k u (domain s) y) := by
  obtain ⟨_, hv, he⟩ := h
  filter_upwards [he.loc hy, hv.cd y hy, hy.2] with _ he hd hy using
    hd.contDiffWithinAt.congr_of_eventuallyEq_of_mem he hy

theorem zero : Through α k s x (fun _ => (0:E)) C := ofHC .zero

theorem pi {p : Hy (V n → Grad n E)}
    (h : ∀ i, Through α k s x (fun y => p y i) C) :
    Through α k s x p C := by
  let w (i : Fin n) : Hy (V n → E) := (h i).choose
  exact ⟨fun y i => w i y, HC.pi (fun i => (h i).choose_spec.1),
    agrees_pi fun i => (h i).choose_spec.2⟩

theorem sub (h : Through α k s x u C) (h' : Through α k s x v C) :
    Through α k s x (fun y => u y - v y) C :=
  let ⟨_, hu, he⟩ := h
  let ⟨_, hv, he'⟩ := h'
  ⟨_, hu.sub hv, fun y hy =>
    ((he y hy).and (he' y hy)).mono fun q => congrArg₂ (· - ·) q.1 q.2⟩

theorem prodMk {w : Hy (V n → F)} (h : Through α k s x u C) (h' : Through α k s x w C) :
    Through α k s x (fun y => (u y, w y)) C :=
  let ⟨_, hu, he⟩ := h
  let ⟨_, hw, he'⟩ := h'
  ⟨_, hu.prodMk hw, fun y hy =>
    ((he y hy).and (he' y hy)).mono fun q => Prod.ext q.1 q.2⟩

theorem clm {p : Hy (V n → E →L[ℝ] F)} (hp : HC α k D₀ p 1)
    (h : Through α k s x u C) :
    Through α k s x (fun y => p y (u y)) C :=
  let ⟨_, hu, he⟩ := h
  ⟨_, (hp.clm_apply hu).of_one_mul, fun y hy => (he y hy).mono (congrArg _)⟩

/-- Gain a derivative across the boundary. -/
theorem succ [Seeley.Theory]
    (h : HC α 1 D₀ u C)
    (hp : ∀ i, Through α k s x (pd i u) C) :
    Through α (k+1) s x u C := by
  have hd := good_of h
  have hwp (i) : Through α k s x (pdWithin (domain s) i u) C := by
    refine (hp i).congr ?_
    intro y hy
    filter_upwards [hd y hy, hy.2] with _ hd hy using
      (pdWithin_eq_pd (dom_uniq s y hy) (hd.differentiableAt (by simp))).symm
  let v : Hy (V n → E) := extend s u
  have hv : Good (k+1) s x v := by
    intro y hy
    have hh : Ev (∀ i, ContDiffWithinAt ℝ k (pdWithin (domain s) i u) (domain s) y) :=
      eventually_all.mpr fun i => (hwp i).within y hy
    filter_upwards [hh, h.ev_diff y hy, hy.2] with _ hh hd hy
    apply cd_extend hy
    rw [Nat.cast_succ]
    exact contDiffWithinAt_succ_of_pdWithin hy
      (mem_nhdsWithin_of_mem_nhds (hd.mono fun _ h => h.differentiableWithinAt)) hh
  have he : Agrees s x u v :=
    fun _ hy => hy.2.mono fun hy => (extend_eq s u hy).symm
  have hv₁ := hv.lower (show 1 ≤ k+1 by omega)
  have hc := ((ofHC h).congr he).actual hv₁
  refine ⟨v, HC.assembly hv hc.val hc.diff ?_, he⟩
  intro m e
  obtain rfl := Nat.succ.inj e
  exact fun i => ((hp i).congr (he.pd hd hv₁ i)).actual (hv.pd i)

end Through

/-! ### A limit at zero -/

variable [FiniteDimensional ℝ E] [Seeley.Theory]

theorem through_real (hα : 0 < α) {B : Set (V n)} (ho : IsOpen B) (hb : Convex ℝ B)
    {p : ℝ → V n → E} {q : V n → E} {c : ℝ}
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), HB α k (B ∩ domain s) (p t) c)
    (hl : ∀ y ∈ B ∩ domain s, Tendsto (fun t => p t y) (𝓝[>] 0) (𝓝 (q y))) :
    ∃ w, HB α k (B ∩ domain s) w c ∧ EqOn q w (B ∩ domain s) := by
  let t : Hy ℝ := 1/((UIdx.index:ℝ)+1)
  have hi : Near atTop UIdx.index := near_atTop.mpr ev_index
  have ht : Near (𝓝[>] 0) t :=
    tendsto_nhdsWithin_iff.mpr ⟨(hi.map tendsto_one_div_add_atTop_nhds_zero_nat).tendsto,
      .of_forall (fun _ => show 0 < t by unfold t; positivity)⟩
  refine ⟨_, (fatou hα hb ho (ht.ev hh)).1, fun y hy => ?_⟩
  rw [extend_eq _ _ hy.2]
  exact (st_eq (ht.map (hl y hy))).symm

omit [FiniteDimensional ℝ E] [Seeley.Theory] in
theorem hb_near_zero {p : Hy (ℝ → V n → E)}
    (hp : ∀ t : Hy ℝ, Near (𝓝[>] 0) t → HC α k D₀ (p t) C) :
    ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧
      Ev (∀ᶠ t in 𝓝[>] (0:ℝ), HB α k (ball x r ∩ domain s) (p t) (c * |C|)) := by
  let rad (i : ℕ) := 1 / ((i:ℝ) + 1)
  let ok : Hy (ℕ → ℝ → Prop) := fun i t =>
    HB α k (ball x (rad i) ∩ domain s) (p t) ((i+1) * |C|)
  by_contra hn
  have bad (i : ℕ) : Ev (¬ ∀ t ∈ Ioo 0 (rad i), ok i t) := by
    have hi : 0 < rad i := by unfold rad; positivity
    refine ev_not.mpr fun h => hn ⟨_, hi, i+1, by positivity, h.mono fun h =>
      Eventually.mono (Ioo_mem_nhdsGT hi) h⟩
  obtain ⟨i, hi, h⟩ := overspill _ bad
  simp only [not_forall, exists_prop] at h
  obtain ⟨t, h⟩ := ev_exists.mp h
  have ht : Near (𝓝[>] 0) t :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' (h.mono fun h => h.1.1.le)
      (h.mono fun h => h.1.2.le) (hi.map tendsto_one_div_add_atTop_nhds_zero_nat).tendsto,
      h.mono fun h => h.1.1⟩
  obtain ⟨r, hr, c, _, hb⟩ := hc_halo_on_iff.mp (hp t ht)
  apply ev_not.mp h.right
  filter_upwards [hb, (hi.map tendsto_one_div_add_atTop_nhds_zero_nat).ev (ge_mem_nhds hr),
    near_atTop.mp (hi.map tendsto_natCast_atTop_atTop) c] with _ hb hr hc
  exact (hb.subset (inter_subset_inter_left _ (ball_subset_ball hr))).mono
    (mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _))

theorem through_limit (hα : 0 < α) {p : Hy (ℝ → V n → E)}
    (hp : ∀ t : Hy ℝ, Near (𝓝[>] 0) t → HC α k D₀ (p t) C)
    (hl : ∀ y : Hy (V n), D₀ y → Ev (Tendsto (fun t => p t y) (𝓝[>] 0) (𝓝 (u y)))) :
    Through α k s x u C := by
  obtain ⟨r, hr, c, hc, hb⟩ := hb_near_zero hp
  obtain ⟨a, ha, hl⟩ := halo_saturate_on (domain s)
    (fun y => Tendsto (fun t => p t y) (𝓝[>] 0) (𝓝 (u y))) hl
  have he : Ev (∃ w, HB α k (ball x (min r a) ∩ domain s) w (c * |C|) ∧
      EqOn u w (ball x (min r a) ∩ domain s)) := by
    filter_upwards [hb, hl] with _ hb hl
    exact through_real hα isOpen_ball (convex_ball ..)
      (hb.mono fun _ h => h.subset (inter_subset_inter_left _
        (ball_subset_ball (min_le_left ..))))
      (fun y hy => hl y ⟨ball_subset_ball (min_le_right ..) hy.1, hy.2⟩)
  obtain ⟨w, hw⟩ := ev_exists.mp he
  refine ⟨w, hc_halo_on_iff.mpr ⟨_, lt_min hr ha, c, hc, hw.left⟩, fun y hy => ?_⟩
  filter_upwards [hw.right, hy.1.ball (lt_min hr ha), hy.2] with _ he h h' using he ⟨h, h'⟩

end

end

/-!
## Part 4. Recovering normal regularity from tangential

For the higher-order Schauder estimate, assuming we have gained one
derivative on all tangential derivatives (in through regularity), we can
upgrade the solution, by solving for the normal-normal second derivative.
-/

section

variable {k : ℕ} {x : Hy (V n)}

theorem left_inv [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (k : ℕ) {a : E →L[ℝ] G} (hi : Function.Injective a) :
    ∃ R : (E →L[ℝ] G) → (G →L[ℝ] E),
      ContDiffAt ℝ k R a ∧ ∀ᶠ b in 𝓝 a, ∀ z, R b (b z) = z := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨l, hl⟩ := a.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let r := l.toContinuousLinearMap
  let f (b : E →L[ℝ] G) := r.comp b
  have hd : ContDiffAt ℝ k f a := contDiffAt_const.clm_comp contDiffAt_id
  have ha : (f a).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl .., ContinuousLinearMap.ext fun z =>
      DFunLike.congr_fun hl.symm z⟩
  refine ⟨fun b => (f b).inverse.comp r,
    (ha.contDiffAt_map_inverse.comp a hd).clm_comp contDiffAt_const, ?_⟩
  have hi : ∀ᶠ b in 𝓝 a, (f b).IsInvertible :=
    hd.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds ha)
  exact hi.mono fun _ hi _ => hi.inverse_apply_eq.mpr rfl

local notation "D₀" => localD s x

theorem through_inj [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {a : E →L[ℝ] G} {p : Hy (V n → E →L[ℝ] G)} {u : Hy (V n → E)} {C : Hy ℝ}
    (hi : Function.Injective a) (hp : HC α k D₀ p 1)
    (hn : ∀ y : Hy (V n), D₀ y → Near (𝓝 a) (p y))
    (h : Through α k s x (fun y => p y (u y)) C) :
    Through α k s x u C :=
  let ⟨_, hd, he⟩ := left_inv (k+1) hi
  (h.clm (hp.postcomp_near hd hn)).congr fun y hy => ((hn y hy).ev he).mono fun e => e _

variable {A : BulkSym n E G} {B : BoundarySym n E F}
  {L : Hy (V n → Bulk n E G)} {N : Hy (V n → Boundary n E F)}
  {u : Hy (V n → E)} {f : Hy (V n → G)} {g : Hy (V n → F)} {C : Hy ℝ}

/-! ### Recover the normal-normal entry -/

variable (o : Operator α (k+1) s x A B L N)
  (h : Problem α (k+1) s x L N u f g C)
  (hu : HC α (k+2) (localD s x) u C)
  (ht : ∀ j, some j ≠ s → Through α (k+2) s x (pd j u) C)

include hu ht in
theorem through_other {i j : Fin n} (hne : some i ≠ s ∨ some j ≠ s) :
    Through α (k+1) s x (fun y => hess u y i j) C := by
  have hp i j (hj : some j ≠ s) : Through α (k+1) s x (fun y => hess u y i j) C :=
    (ht j hj).pd ((good_of (hu.pd j)).lower (show 1 ≤ k+1 by omega)) i
  rcases hne with hi|hj
  · exact (hp j i hi).congr fun y hy =>
      ((hu.lower (show 2 ≤ k+2 by omega)).cd y hy).mono fun hd => hess_symm hd j i
  · exact hp i j hj

def hole (ν : Fin n) (q : Hess n E) : Hess n E :=
  fun i j => if i = ν ∧ j = ν then 0 else q i j

local notation "part" => nnPart (E := E) (G := G)

theorem hole_eq (ν : Fin n) (l : Bulk n E G) (v : V n → E) (y) {z : G}
    (he : l (state v y) = z) :
    z - l (v y, grad v y, hole ν (hess v y)) =
      part ν (principal l) (hess v y ν ν) := by
  rw [← he, ← map_sub]
  change _ = l (0, 0, nn ν (hess v y ν ν))
  simp only [state, Prod.mk_sub_mk, sub_self]
  have hh : hess v y - hole ν (hess v y) = nn ν (hess v y ν ν) := by
    funext i j
    simp only [Pi.sub_apply, hole, nn_apply]
    split
    · rename_i he; rw [he.1, he.2, sub_zero]
    · exact sub_self _
  rw [hh]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
include o h hu ht

theorem through_normal {ν : Fin n} (hs : s = some ν) :
    Through α (k+1) s x (fun y => hess u y ν ν) C := by
  have hh : Through α (k+1) s x (fun y => hole ν (hess u y)) C := by
    refine Through.pi fun i => Through.pi fun j => ?_
    unfold hole
    by_cases e : i = ν ∧ j = ν
    · simp only [ite_eq_left e]
      exact .zero
    · simp only [ite_eq_right e]
      apply through_other hu ht
      simpa only [hs, ne_eq, Option.some.injEq, not_and_or] using e
  have hp := hc_principal o.left
  have hi : Function.Injective (part ν A) := o.normal ν hs
  refine through_inj hi (hp.map (part ν)) ?_ ?_
  · intro y hy
    have hx : D₀ x := ⟨.refl _, o.center.mono Tan.mem⟩
    exact ((halo_std ..).mp (o.near_a.trans (hp.halo o.range.1 hx hy hy.1))).map
      (part ν).continuous.continuousAt
  · have h₀ := Through.ofHC (hu.lower (Nat.le_succ _))
    have h₁ := Through.ofHC hu.grad
    have hl := (Through.ofHC h.data).sub ((h₀.prodMk (h₁.prodMk hh)).clm o.left)
    exact hl.congr fun y hy => (h.bulk y hy).mono (fun he => hole_eq ν (L y) u y he)

public theorem recover [Seeley.Theory] :
    Through α (k+3) s x u C := by
  refine Through.succ (hu.lower (show 1 ≤ k+2 by omega)) fun j =>
    Through.succ ((hu.pd j).lower (show 1 ≤ k+1 by omega)) fun i => ?_
  by_cases he : some i = s ∧ some j = s
  · obtain rfl := Option.some.inj (he.1.trans he.2.symm)
    exact through_normal o h hu ht he.1.symm
  · exact through_other hu ht (not_and_or.mp he)

end

/-!
## Part 5. The higher-order Schauder estimates

To gain one more derivative, apply the lower-order result to
tangential difference quotients. These satisfy an equation with the
same principal symbol and with controlled data. Hence they have the
same regularity and bounds as the solution. A Fatou argument gives
the same for exact tangential derivatives. This suffices by recovery
of normal derivatives.

At a boundary, each time we have the result in through regularity
we may upgrade the extension we are working with.
-/

section

variable {k : ℕ} {x : Hy (V n)}
variable {A : BulkSym n E G} {B : BoundarySym n E F}
  {L : Hy (V n → Bulk n E G)} {N : Hy (V n → Boundary n E F)}
  {u : Hy (V n → E)} {f : Hy (V n → G)} {g : Hy (V n → F)} {C : Hy ℝ}

local notation "D₀" => localD s x
local notation "E₀" => localE s x

theorem localE.subset {y : Hy (V n)} (hy : E₀ y) : D₀ y :=
  ⟨hy.1, hy.2.mono fun he => edge_subset s he⟩

theorem Operator.down (o : Operator α (k+1) s x A B L N) :
    Operator α k s x A B L N :=
  {o with left := o.left.lower (Nat.le_succ _), edge := o.edge.lower (Nat.le_succ _)}

theorem Problem.down (h : Problem α (k+1) s x L N u f g C) :
    Problem α k s x L N u f g C :=
  {h with data := h.data.lower (Nat.le_succ _), bdry := h.bdry.lower (Nat.le_succ _)}

theorem Problem.replace {v : Hy (V n → E)} (h : Problem α k s x L N u f g C)
    (hv : HC α 2 D₀ v C) (he : Agrees s x u v) :
    Problem α k s x L N v f g C := by
  obtain ⟨_, hu⟩ := h.rough
  refine ⟨h.data, h.bdry, ⟨_, hv⟩, hv.val, ?_, ?_⟩
  · intro y hy
    filter_upwards [he.state (good_of hu) (good_of hv) y hy, h.bulk y hy] with _ he hb
    rwa [← he]
  · intro y hy
    filter_upwards [he y hy.subset, he.grad (good_of hu) (good_of hv) y hy.subset, h.side y hy]
      with _ he hg hb
    rwa [← he, ← hg]

/-! ### Difference quotient -/

section Shift

variable {i : Fin n} {t : Hy ℝ} (hi : some i ≠ s) (ht : Near (𝓝[>] 0) t)

def translate (i : Fin n) (t : ℝ) (h : V n → E) :=
  h ∘ (fun y => t • e i + y)

def delta (i : Fin n) (t : ℝ) (h : V n → E) :=
  t⁻¹ • (translate i t h - h)

include ht

theorem halo_move {y : Hy (V n)} (hy : Halo x y) :
    Halo x (t • e i + y) := by
  have h := (halo_std (0 : ℝ) t).mpr (ht.tendsto.mono_right nhdsWithin_le_nhds)
  refine hy.trans ?_
  simpa only [Halo, dist_eq_norm, add_sub_cancel_right, norm_smul, e,
    Pi.norm_single, norm_one, mul_one, sub_zero] using h

include hi

theorem move_d {y : Hy (V n)} (hy : D₀ y) : D₀ (t • e i + y) :=
  ⟨halo_move ht hy.1, hy.2.mono fun hy => by
    change t • e i + y ∈ domain s
    rw [add_comm]; exact (tan_single hi t).add_dom hy⟩

theorem move_e {y : Hy (V n)} (hy : E₀ y) : E₀ (t • e i + y) :=
  ⟨halo_move ht hy.1, hy.2.mono fun hy => by
    change t • e i + y ∈ edge s
    rw [add_comm]; exact (tan_single hi t).add_edge hy⟩

theorem hc_translate (hα : 0 ≤ α) (h : HC α k D₀ u C) :
    HC α k D₀ (translate i t u) C :=
  h.translate _ hα fun _ => move_d hi ht

theorem hc_delta (h : HC α (k+1) D₀ u C) :
    HC α k D₀ (delta i t u) C := by
  have hs : SegClosed D₀ :=
    (SegClosed.halo x).inter (SegClosed.convex (.of_forall (by intro; exact dom_convex s)))
  have hm := h.translate_sub (t • e i) 0 (U := D₀) (fun y hy z hz =>
    hs _ (move_d hi ht hy) _ hy _ (hz.mono (by
      intro
      rintro ⟨a, b, ha, hb, e, h⟩
      refine ⟨a, b, ha, hb, e, ?_⟩
      rw [← h, smul_add, add_assoc, ← add_smul, e, one_smul, smul_zero, add_zero])))
  simp only [zero_add, dist_zero_right, norm_smul, e, Pi.norm_single, norm_one, mul_one] at hm
  refine (hm.const_smul (Bound.refl (t⁻¹))).mono (.of_ev_eq ?_)
  filter_upwards [ht.ev self_mem_nhdsWithin] with _ ht
  rw [Real.norm_of_nonneg (show 0 < t from ht).le,
    mul_comm C, inv_mul_cancel_left₀ (show 0 < t from ht).ne']

end Shift

section

variable (i : Fin n) (t : ℝ) {y : V n} {v : V n → E}

theorem state_translate :
    state (translate i t v) y = state v (t • e i + y) := by
  rw [show translate i t v = v ∘ zoom (t • e i) 1 from
    funext fun y => by simp [translate, zoom]]
  rw [state, grad_zoom, hess_zoom, Function.comp_apply,
    zoom, one_smul, one_pow, one_smul, one_smul]
  rfl

theorem state_delta (h : ContDiffAt ℝ 2 v y)
    (h' : ContDiffAt ℝ 2 v (t • e i + y)) :
    state (delta i t v) y = t⁻¹ • (state v (t • e i + y) - state v y) := by
  have hd : ContDiffAt ℝ 2 (translate i t v) y :=
    h'.comp y (contDiffAt_const.add contDiffAt_id)
  rw [delta, state_smul, state_sub hd h, state_translate]

def low (v : V n → E) (y : V n) := (v y, grad v y)

theorem low_delta (h : ContDiffAt ℝ 2 v y)
    (h' : ContDiffAt ℝ 2 v (t • e i + y)) :
    low (delta i t v) y = t⁻¹ • (low v (t • e i + y) - low v y) :=
  congrArg (fun z => (z.1, z.2.1)) (state_delta i t h h')

/-- Taking the difference commutes with an equation modulo a
correction involving differences of its coefficients. -/
def corr (p : V n → E →L[ℝ] G) (v : V n → E) (q : V n → G) (y : V n) :=
  delta i t q y - delta i t p y (translate i t v y)

theorem corr_eq {p : V n → E →L[ℝ] G} {q : V n → G}
    (h : p y (v y) = q y)
    (h' : p (t • e i + y) (v (t • e i + y)) = q (t • e i + y)) :
    p y (t⁻¹ • (v (t • e i + y) - v y)) = corr i t p v q y := by
  rw [map_smul, map_sub, h, corr]
  simp only [delta, translate, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
    smul_apply, sub_apply,
    h', ← smul_sub]
  rw [sub_sub_sub_cancel_left]

end

/-! ### Bootstrap -/

section

variable {i : Fin n} {t : Hy ℝ} (hi : some i ≠ s) (ht : Near (𝓝[>] 0) t)
include hi ht

theorem hc_corr (hα : 0 ≤ α) {p : Hy (V n → E →L[ℝ] G)}
    (hp : HC α (k+1) D₀ p 1)
    (hu : HC α k D₀ u C)
    (hf : HC α (k+1) D₀ f C) :
    HC α k D₀ (corr i t p u f) C :=
  (hc_delta hi ht hf).sub ((hc_delta hi ht hp).clm_apply
    (hc_translate hi ht hα hu)).of_one_mul

theorem delta_rough (hα : 0 ≤ α) (hu : HC α k D₀ u C) :
    HC α k D₀ (delta i t u) (t⁻¹ * C) :=
  ((hc_translate hi ht hα hu).sub hu).const_smul .rfl

variable (o : Operator α (k+1) s x A B L N) (h : Problem α (k+1) s x L N u f g C)
include o h

theorem derived (hu : HC α (k+2) D₀ u C) :
    Problem α k s x L N (delta i t u)
      (corr i t L (state u) f) (corr i t N (low u) g) C := by
  have ha := o.range.1.le
  have hl : HC α (k+1) D₀ (low u) C :=
    (hu.lower (Nat.le_succ _)).prodMk hu.grad
  have h₂ := hu.lower (show 2 ≤ k+2 by omega)
  refine ⟨hc_corr hi ht ha o.left hu.state h.data, hc_corr hi ht ha o.edge hl h.bdry,
    ⟨_, delta_rough hi ht ha h₂⟩, (hc_delta hi ht h₂).val, ?_, ?_⟩
  · intro y hy
    have hz := move_d hi ht hy
    filter_upwards [h₂.cd _ hy, h₂.cd _ hz, h.bulk _ hy, h.bulk _ hz] with _ hy hz he he'
    rw [state_delta i t hy hz]
    exact corr_eq i t he he'
  · intro y hy
    have hz := move_e hi ht hy
    filter_upwards [h₂.cd _ hy.subset, h₂.cd _ hz.subset, h.side _ hy, h.side _ hz]
      with _ hy hz he he'
    change N y (low (delta i t u) y) = _
    rw [low_delta i t hy hz]
    exact corr_eq i t he he'

end

theorem delta_tendsto (i : Fin n) {w : V n → E} {y} (h : DifferentiableAt ℝ w y) :
    Tendsto (fun t => delta i t w y) (𝓝[>] 0) (𝓝 (pd i w y)) :=
  (pd_limit h i).congr fun t => by rw [add_comm]; rfl

variable [Seeley.Theory] [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

public theorem regular (o : Operator α k s x A B L N)
    (h : Problem α k s x L N u f g C) :
    Through α (k+2) s x u C := by
  induction k generalizing u f g with
  | zero => exact .ofHC (prior o h)
  | succ k ih =>
    -- Replace u by a controlled extension through the boundary.
    obtain ⟨v, hv, he⟩ := ih o.down h.down
    have hv₂ := hv.lower (show 2 ≤ k+2 by omega)
    have hw := h.replace hv₂ he
    -- The only extra regularity we need is on tangential derivatives.
    refine Through.congr (recover o hw hv ?_) he.symm
    intro i hi
    refine through_limit (p := fun t => delta i t v) o.range.1 (fun t ht => ?_)
      (fun y hy => (hv₂.cd y hy).mono fun hd => delta_tendsto i (diff hd))
    -- Apply the lower estimate to the differences.
    exact (ih o.down (derived hi ht o hw hv)).actual (delta_rough hi ht o.range.1.le hv).cd

/-- Interior estimates. -/
public theorem regular_interior
    (ha : α ∈ Ioo 0 1) (hs : Stable α A)
    (ha' : Halo A (principal (L x))) (hl : HAt α k x L)
    (hf : HC α k (Halo x) f C)
    (hu : ∃ M : Hy ℝ, HC α 2 (Halo x) u M)
    (hb : ∀ y : Hy (V n), Halo x y → ‖u y‖ ≲ C)
    (he : ∀ y : Hy (V n), Halo x y → Ev (L y (state u y) = f y)) :
    HC α (k+2) (Halo x) u C := by
  have heq : localD none x = Halo x := by
    ext y
    simp only [localD, domain, mem_univ, ev_const, and_true]
  let Z : V n → Boundary n E ℝ := fun _ => 0
  have ho : Operator α k none x A 0 L Z := by
    refine ⟨ha, .of_forall (by intro _ _ e; cases e), hs, ha', ?_, ?_, HC.zero⟩
    · simp only [boundaryPrincipal, Z, map_zero]
      exact Halo.refl _
    · rw [heq]; exact hl
  have hp : Problem α k none x L Z u f (fun _ => 0) C := by
    refine ⟨?_, HC.zero, ?_, fun y hy => hb y hy.1, fun y hy => he y hy.1,
      fun _ _ => .of_forall rfl⟩
    · rw [heq]; exact hf
    · rw [heq]; exact hu
  obtain ⟨_, hv, he⟩ := regular ho hp
  rw [heq] at hv
  exact hv.congrHalo fun y hy => he.symm y ⟨hy, .of_forall trivial⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Frozen
