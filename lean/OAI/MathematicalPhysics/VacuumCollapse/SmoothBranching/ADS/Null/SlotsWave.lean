module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGraph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.SlotsSessions
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastFrontEpochConfined
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost

/-!
# Unfiltered slots

ADS Xflat, Xray. Unfiltered modest pairs and their wave parts:

* Path coefficients (`AlphaAPI`, by applying path transfer).
* Slice estimates and the resolution operator.
* The injected field and its image under the Hessian have half-negative
  bounds (improved cost with more derivatives lost in a high-band case).
* Leakage estimates for the Hessian and injection. E.g., wave fed in
  from spectral bands separated from an output set in the upper range
  results in a discounted estimate for the injection on that set.
  Use a full positive Sobolev bound for the part of the input up to
  roughly the cube root of the output threshold. For higher input
  frequencies use the frequency gap estimate, buying smallness on
  the input side via a full negative Sobolev norm.

We also include bookkeeping helpers (`Ledger`) for sharp spectral cuts
and weighted estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

noncomputable section
open scoped Ultra.Auction

open Micro Ultra RM Years Action Front
open scoped Real Years.TimePrice

section

variable [Request] [Design] [Scene] {x : Hy RunField}

public theorem Modest.wave_cost [Kit] (h : Modest x) :
    X opPath (wavePart x) ≲[faint] 1 :=
  .trans (.of_le (.of_forall (Xr_nonneg ..)) (.of_forall
    (le_add_of_nonneg_right (wnorm_nonneg ..)))) h.bound

public theorem Modest.ell_cost [Kit] (h : Modest x) :
    OBall faint 1 (ellPart x) 1 :=
  (RBall.of_ball (h.drawable.mono fun d => d.2.self)).trans
    (.trans (.of_le (.of_forall (wnorm_nonneg ..))
    (.of_forall (le_add_of_nonneg_left (Xr_nonneg ..)))) h.bound)

public theorem Modest.wave_l2 [Kit] (h : Modest x) :
    OBall faint 1 (wavePart x) 1 := by
  refine RBall.trans (RBall.of_ball (h.drawable.mono ?_)) h.wave_cost
  intro _ d
  exact (d.1.wmono (full.one_le zero_le_one)).self.mono (wnorm_le_Xr _ _ d.1)

public theorem Modest.wave_slice [Kit] [EnergyAPI] (h : Modest x) (t : Hy ℝ) :
    OBall faint 1 (atTime (wavePart x) t) 1 :=
  (RBall.of_ball ((EnergyAPI.energy.and h.drawable).mono fun ⟨e, d⟩ => e _ d.1 t)).trans
    (.mul_left (.const _) h.wave_cost)

variable [JointAPI] [ConAPI]

public theorem Acceptable.wave_full (h : Acceptable x) (k : ℕ) (hk : k ≤ 8) :
    OBall coarse (full k) (wavePart x) 1 := by
  have ha : OBall coarse (temp k) (wavePart x) 1 :=
    (RBd.of_ball (.of_forall (mbd_sumLeft (tempFreq k)))).ap₁ (h.motif.lower hk).temp
  have hb : OMB coarse (temp k) (full k) (coneCut 0.3) 1 :=
    (RBd.of_ball (.of_forall (mbd_coneCut_temp_full (by norm_num) _))).trans (.const _)
  exact (hb.ap₁ ha).congr (h.cone.mono InCone.fixed)

public theorem Acceptable.wave_fits (h : Acceptable x) :
    Ev (Fits (full 2) (wavePart x)) := by
  simpa using (h.wave_full 2 (by decide)).fits

variable [Kit] [GraphAPI]

public theorem Acceptable.wave_graph (h : Acceptable x) :
    Xgraph opPath 1 (wavePart x) ≲[coarse] 1 := by
  have bo : OMB coarse (full 1) 1 opPath 1 := by
    simpa using (GraphAPI.shift_path.bound 0).mono (Budget.base_le coarse)
  have wx : OBall coarse (full 1) (wavePart x) 1 := by simpa using h.wave_full 1 (by decide)
  unfold Xgraph
  apply Budget.Bound.add _ (bo.ap₁ wx).norm
  have wx0 : OBall coarse 1 (wavePart x) 1 := by simpa using h.wave_full 0 (by decide)
  exact .mul_left (.const _) wx0.norm

public theorem provideAlpha [RakeData] [RakeTransfer] : AlphaAPI where
  coeff_path hx _ _ h tc := by
    obtain ⟨a, path, price, he⟩ := coeff_path h hx.toAcceptable.wave_fits tc
    exact ⟨a, path, price.trans hx.wave_cost, he⟩
  coeff_max hx _ _ h tc := by
    obtain ⟨c, price, he⟩ := coeff_max h hx.toAcceptable.wave_fits tc
    exact ⟨c, price.trans hx.wave_cost, he⟩
  packet hx _ s h L := by
    obtain ⟨path, price, -⟩ := packet_est s h hx.toAcceptable.wave_fits L
    exact ⟨path, price.trans hx.wave_cost⟩
  packet_deriv hx _ s h L := by
    obtain ⟨-, -, hd⟩ := packet_est s h hx.toAcceptable.wave_fits L
    have hf : faint ≤ coarse := Budget.subpow_le_poly ..
    refine (hd.mono hf).trans (.add ?_ hx.toAcceptable.wave_graph)
    aprice [hx.wave_cost.mono hf, h.p_poly, h.R_pos, h.high.bound.mono hf]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.provideAlpha

end

public theorem rakeSquare_ap (p : ℝ) (x : Wave) (j) :
    rakeSquare p x j = rakeDiag p j.1.2 * x j :=
  MatOp.diag_ap _ _ _

public theorem rakeDiag_support {p : ℝ} {k} (h : rakeDiag p k ≠ 0) :
    slam k ∈ Set.Icc (p / 2 ^ 21) (2 ^ 21 * p) := by
  obtain ⟨lo, hi⟩ := rakeCut_support (x := slam k / p) (fun e => h (by simp [rakeDiag, e]))
  have hp : 0 < p := by
    by_contra! hn
    exact (div_nonpos_of_nonneg_of_nonpos (slam_pos _).le hn).not_gt
      ((show 0 < (1 : ℝ) / 2 ^ 21 by norm_num).trans_le lo)
  refine ⟨?_, (div_le_iff₀ hp).mp hi⟩
  simpa only [one_div, ← div_eq_inv_mul] using (le_div_iff₀ hp).mp lo

section Slice
variable [Period]

public theorem rakeSquare_slice (p : ℝ) (x : Wave) (t : ℝ) (j) :
    atTime (rakeSquare p x) t j = rakeDiag p j.1 * atTime x t j := by
  rw [atTime_apply, atTime_apply]

  rw [show (fun k => fiber k (rakeSquare p x) j) =
    rakeDiag p j.1 • (fun k => fiber k x j) from funext fun k => by
      simp [fiber_apply, rakeSquare_ap],
    map_smul]
  rfl

public theorem rakeSquare_resolve {r : Rake} {p : ℝ} (h : r.Tight p) (t) (x : Wave) :
    atTime (rakeSquare p x) t = r.synth t (r.coeff x t) := by
  funext j
  rw [rakeSquare_slice, h.synth_coeff]
end Slice

public theorem mbd_rakeSquare (w) (p : ℝ) : MBd w w (rakeSquare p) 1 :=
  .diag zero_le_one fun j => by
    rw [one_mul]
    exact mul_le_of_le_one_right (w.pos _).le (Rake.norm_rakeDiag ..)

namespace Modest

variable [Request] [Design] [Scene] [Kit] {x : Hy RunField}

public theorem resolution_l2 (h : Modest x) (p : Hy ℝ) :
    OBall faint 1 (rakeSquare p (wavePart x)) 1 :=
  (RBd.of_ball (.of_forall (mbd_rakeSquare ..))).ap₁ h.wave_l2

public theorem resolution_slice [EnergyAPI] (h : Modest x) (p t : Hy ℝ) :
    OBall faint 1 (atTime (rakeSquare p (wavePart x)) t) 1 := by
  have H : OMB faint 1 1 (MatOp.diag (fun j : S3.Freq × WaveIx => rakeDiag p j.1)) 1 :=
    RBd.of_ball (.of_forall (MBd.diag zero_le_one (fun j => by
      simpa using Rake.norm_rakeDiag p j.1)))
  exact (H.ap₁ (h.wave_slice t)).congr (.of_forall (funext (fun j => by
    rw [rakeSquare_slice, MatOp.diag_ap])))

end Modest

public theorem Lit.of_fin [Period] [BaseAPI] {I : Type} [Fintype I] {x : CField I}
    (h : FinSupp x) : Lit x :=
  ⟨h.fits _, continuous_toFn (h.fits _)⟩

public theorem rakeSquare_band [Period] [JointAPI] {p : ℝ} {x : Wave}
    (hx : InCone 0.3 x) {j} (hj : rakeSquare p x j ≠ 0) :
    x j ≠ 0 ∧ lam j.1 ∈ Set.Icc (p / 2 ^ 21) (7 * (2 ^ 21 * p)) ∧
    ‖rakeSquare p x j‖ ≤ ‖x j‖ := by
  rw [rakeSquare_ap] at hj ⊢
  obtain ⟨r, y⟩ := mul_ne_zero_iff.mp hj
  obtain ⟨a, b⟩ := rakeDiag_support r
  refine ⟨y, ⟨a.trans (slam_le_lam _),
    (hx.support_lam (by norm_num) y).2.trans (by gcongr)⟩, ?_⟩
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Rake.norm_rakeDiag ..)

section
variable [Request] [Design] [Scene] [JointAPI]

public theorem Acceptable.square_fin [BaseAPI] {x : Hy RunField}
    (h : Acceptable x) (p : Hy ℝ) :
    Ev (FinSupp (rakeSquare p (wavePart x))) :=
  h.cone.mono fun g => (finite_full_le _).subset fun _ hj => (rakeSquare_band g hj).2.1.2

private theorem square_moot {x : Hy Wave} (hx : Ev (InCone 0.3 x)) {p q : Hy ℝ}
    {f : Hy (CIdx → ℝ)} (hf : Confined f q x)
    (hv : Ev (∀ j, lam j ∈ Set.Icc (p / 2 ^ 21) (7 * (2 ^ 21 * p)) → q < f j)) :
    Moot (rakeSquare p x) := by
  apply Moot.dom_ev hf
  filter_upwards [hx, hv] with _ h v j
  by_cases e : rakeSquare p x j = 0
  · simp [e]
  obtain ⟨-, b, c⟩ := rakeSquare_band h e
  simpa only [ite_eq_left (v _ b)] using c

public theorem square_low {x : Hy Wave} (hx : Ev (InCone 0.3 x)) {p q : Hy ℝ}
    (hp : Ev (1 ≤ p)) (lo : q ≺[faint] p) (hf : Confined lam q x) :
    Moot (rakeSquare p x) := by
  have v : Ev (q < p / 2 ^ 21) := by aprice [lo, hp]
  exact square_moot hx hf (v.mono fun h _ b => h.trans_le b.1)

public theorem square_high {x : Hy Wave} (hx : Ev (InCone 0.3 x)) {p q : Hy ℝ}
    (hq : Ev (1 ≤ q)) (lo : p ≺[faint] q)
    (hf : Confined (fun j => -(lam j)) (-q) x) :
    Moot (rakeSquare p x) := by
  have v : Ev (7 * (2 ^ 21 * p) < q) := by aprice [lo, hq]
  exact square_moot hx hf (v.mono fun h _ b => neg_lt_neg (b.2.trans_lt h))
end

/-! ## Some bookkeeping with sharp cutoffs -/

public section

namespace Ledger

variable {I : Type}

section
variable [Period]

theorem close_slice (S : Set ℝ) {x : CField I}
    (h : ∀ i, x i ≠ 0 → lam i.1 ∈ S) :
    lamSlice S x = x := by
  funext i
  rw [lamSlice_ap]
  by_cases e : x i = 0
  · simp [e]
  · exact ite_eq_left (h _ e)

theorem slice_idem (S : Set ℝ) (x : CField I) :
    lamSlice S (lamSlice S x) = lamSlice S x :=
  close_slice S (fun i h => by contrapose! h; rw [lamSlice_ap, ite_eq_right h])

theorem slice_support {S : Set ℝ} {x : CField I} {i} (h : lamSlice S x i ≠ 0) :
    x i ≠ 0 ∧ lam i.1 ∈ S := by
  rw [lamSlice_ap] at h
  split at h
  · exact ⟨h, ‹_›⟩
  · contradiction

theorem slice_parts (S) (x : CField I) : lamSlice S x + lamSlice Sᶜ x = x := by
  funext i; rw [Pi.add_apply, lamSlice_ap, lamSlice_ap]
  by_cases h : lam i.1 ∈ S <;> simp [h]

private theorem mbd_slice (S : Set ℝ) (w) :
    MBd w w (lamSlice (I := I) S) 1 :=
  .diag zero_le_one fun i => by
    split
    · simp
    · simpa using (w.pos i).le

private theorem mbd_exp (S : Set ℝ) (s t : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ y ∈ S, 0 < y → y ^ (t - s) ≤ A) :
    MBd (full s) (full t) (lamSlice (I := I) S) A := by
  refine MBd.diag hA fun i => ?_
  split
  next hy =>
    rw [norm_one, mul_one, full_apply, full_apply]
    have g := h _ hy (lam_pos _)
    rwa [Real.rpow_sub (lam_pos _), div_le_iff₀ (Real.rpow_pos_of_pos (lam_pos _) _)] at g
  rw [norm_zero, mul_zero]
  exact mul_nonneg hA ((full s).pos i).le

end

section
variable [HPeriod] {S : Hy (Set ℝ)} (b : Budget) (s t : ℝ) {p : Hy ℝ}

theorem slice (S : Hy (Set ℝ)) {w : Hy (Wt (CIdx × I))} :
    OMB b w w (lamSlice S) 1 := RMB.of_mbd (.of_forall (mbd_slice ..))

theorem high (h : t ≤ s) (hp : Ev (0 < p)) (hs : Ev (S ⊆ Set.Ici p)) :
    OMB b (full s) (full t) (lamSlice (I := I) S) (p ^ (t - s)) :=
  RMB.of_mbd ((hp.and hs).mono fun ⟨pos, sub⟩ => mbd_exp _ _ _ (by positivity)
    fun _ hy _ => Real.rpow_le_rpow_of_nonpos pos (sub hy) (sub_nonpos.mpr h))

theorem low (h : s ≤ t) (hp : Ev (0 < p)) (hs : Ev (S ⊆ Set.Iic p)) :
    OMB b (full s) (full t) (lamSlice (I := I) S) (p ^ (t - s)) :=
  RMB.of_mbd ((hp.and hs).mono fun ⟨pos, sub⟩ => mbd_exp _ _ _ (by positivity)
    fun _ hy hy0 => Real.rpow_le_rpow hy0.le (sub hy) (sub_nonneg.mpr h))

-- Zero-order source/target shorthands avoid boilerplate.

theorem sink (ht : t ≤ 0) (hp : Ev (0 < p)) (hs : Ev (S ⊆ Set.Ici p)) :
    OMB b 1 (full t) (lamSlice (I := I) S) (p ^ t) := by
  simpa using (high (I := I) b 0 t ht hp hs)

theorem float (ht : 0 ≤ t) (hp : Ev (0 < p)) (hs : Ev (S ⊆ Set.Iic p)) :
    OMB b 1 (full t) (lamSlice (I := I) S) (p ^ t) := by
  simpa using (low (I := I) b 0 t ht hp hs)

theorem drop (hs : 0 ≤ s) (hp : Ev (0 < p)) (h : Ev (S ⊆ Set.Ici p)) :
    OMB b (full s) 1 (lamSlice (I := I) S) (p ^ (-s)) := by
  simpa using (high (I := I) b s 0 hs hp h)

theorem lift (hs : s ≤ 0) (hp : Ev (0 < p)) (h : Ev (S ⊆ Set.Iic p)) :
    OMB b (full s) 1 (lamSlice (I := I) S) (p ^ (-s)) := by
  simpa using (low (I := I) b s 0 hs hp h)
end

theorem weaken {J : Type} {b : Budget} {w z : Hy (Wt J)}
    {x : Hy (Arr J)} {r : Hy ℝ}
    (hx : OBall b w x r) (he : Ev (z ≤ w)) : OBall b z x r := by
  obtain ⟨a, ha, hb⟩ := hx
  exact ⟨a, (ha.and he).mono (fun ⟨h, w⟩ => Ball.wmono h w), hb⟩

variable [Request] [Design] [Scene]
open scoped Front.Epoch.Rates

theorem erase {J : Type} (r : Hy ℝ) {w : Hy (Wt J)} {x : Hy (Arr J)}
    (hx : RBall coarse.Little w x 1) (hr : 1 ≲[coarse] r) :
    OBall faint w x r := by
  obtain ⟨a, ha, hb⟩ := hx
  exact ⟨a, ha, by aprice [hb, hr]⟩

theorem negative {q : Hy ℝ} {x : Hy (CField I)}
    (hx : OBall faint 1 x 1)
    (hf : Confined (fun j => -(lam j)) (-q) x)
    (hq : Ev (1 ≤ q)) (hq' : q ≲[coarse] 1)
    (t : ℝ) (ht : t ≤ 0) :
    OBall faint (full t) x (q ^ t) := by
  let y : Hy (CField I) := lamSlice (Set.Ici q) x
  have hy : OBall faint (full t) y (q ^ t) := by
    have H := sink (I := I) faint t ht (p := q) (by aprice [hq])
      (S := Set.Ici q) (.of_forall (fun h => h))
    exact (H.ap hx).trans (by simp only [mul_one]; exact .rfl)
  have he : Moot (x - y) :=
    RBall.congr hf (.of_forall (by
      intro; funext j; simp only [y, Pi.sub_apply, lamSlice_ap, neg_lt_neg_iff, Set.mem_Ici]
      rcases lt_or_ge (lam j.1) q with h|h
      · rw [ite_eq_left h, ite_eq_right h.not_ge, sub_zero]
      · rw [ite_eq_right h.not_gt, ite_eq_left h, sub_self]))

  have he' : OBall faint (full t) (x - y) (q ^ t) :=
    weaken (erase _ he (by aprice [hq, hq'])) (.of_forall (full.le_one ht))
  exact (he'.add hy).congr (.of_forall (sub_add_cancel ..))

end Ledger

theorem temp_dominates {I : Type} [Period] {s : ℝ} (h : s ≤ 0) :
    full s ≤ (temp s : Wt (CIdx × I)) := by
  intro i
  rw [full_apply, temp_apply]
  exact Real.rpow_le_rpow_of_nonpos (tlam_pos _) (tlam_le_lam _) h

namespace Turn

@[expose] def pass [KitPt] (w : Turn) : COp RawIx RawIx :=
  match w with
  | .plain => 1
  | .struck => opK

theorem field_eq [KitPt] (w : Turn) (x) : w.field x = w.pass (injectPair x) := by
  cases w
  · simp [field, pass]
  · rfl

variable [Request] [Design] [Scene] [Kit] [KitCost]

theorem rough [RoughAPI] (w : Turn) : Rough .base 1 0 .T .T w.pass := by
  cases w
  · exact Rough.one
  · exact KitCost.k

theorem mb_time [RoughAPI] (w : Turn) (s : ℝ) :
    OMB .base (temp s) (temp s) w.pass 1 := by
  simpa using w.rough.shift.bound s

theorem mb_positive (w : Turn) : OMB .base (full 1) (full 1) w.pass 1 := by
  cases w
  · exact RMB.one
  · exact KitCost.k_one

theorem mb_negative [KitBasic] (w : Turn) :
    OMB .base (full (-1)) (full (-1)) w.pass 1 := by
  cases w
  · exact RMB.one
  · simpa [pass] using KitCost.k_one.dag.congr KitBasic.k_dag

end Turn

section

variable [Request] [Design] [Scene] [Kit]

theorem u_base [KitCost] [RoughAPI] :
    OMB .base 1 (temp (-0.5)) injectU 1 := by
  have h := KitCost.u.shift.bound (-0.5)
  norm_num at h ⊢
  exact h

theorem lift_base [RunAPI] [RoughAPI] :
    OMB .base 1 1 ellLift 1 := by
  simpa using rough_ellLift.shift.bound 0

theorem lift_neg [RunAPI] :
    OMB .base (full (-1)) (full (-1)) ellLift 1 := by
  simpa using ellLift_dag_one.dag

-- Apply base-budget estimates in a larger budget.

end

namespace Ledger

variable {I J : Type} {b : Budget} {x : Hy (Arr I)}
    {w : Hy (Wt I)} {z : Hy (Wt J)} {A c : Hy ℝ}
    {T : Hy (MatOp I J)}

theorem use_mul (h : OMB .base w z T c)
    (hx : OBall b w x A) : OBall b z (T x) (c * A) :=
  (h.mono (Budget.base_le _)).ap hx

theorem use_one (h : OMB .base w z T 1)
    (hx : OBall b w x A) : OBall b z (T x) A :=
  (h.mono (Budget.base_le _)).ap₁ hx

theorem use_unit (h : OMB .base w z T c)
    (hx : OBall b w x 1) : OBall b z (T x) c :=
  (use_mul h hx).trans (by simp only [mul_one]; exact .rfl)
end Ledger

namespace Modest
open Ledger

variable [Request] [Design] [Scene] [Kit] [RunAPI] [RoughAPI] {x : Hy RunField}

theorem ell_l2 (h : Modest x) :
    OBall faint 1 (ellLift (ellPart x)) 1 :=
  use_one lift_base h.ell_cost

variable [KitCost]

omit [RunAPI] in
theorem u_time (h : Modest x) :
    OBall faint (temp (-0.5)) (injectU (wavePart x)) 1 :=
  use_one u_base h.wave_l2

theorem field_time (h : Modest x) (w : Turn) :
    OBall faint (temp (-0.5)) (w.field x) 1 := by
  simp only [Turn.field_eq]
  apply use_one (w.mb_time _)
  exact (h.u_time.add (weaken h.ell_l2 (.of_forall (temp.le_one (by norm_num))))).congr
    ((inject_formula h.motif.conorm).mono Eq.symm)

theorem field_full (h : Modest x) (w : Turn) :
    OBall faint (full (-0.5)) (w.field x) 1 :=
  weaken (h.field_time w) (.of_forall (temp_dominates (by norm_num)))

theorem field_neg (h : Modest x) (w : Turn) :
    OBall faint (full (-1)) (w.field x) 1 :=
  weaken (h.field_full w) (.of_forall (full.mono (by norm_num)))

theorem field_fast [KitBasic] (h : Modest x) {q : Hy ℝ}
    (hq : Ev (1 ≤ q)) (hq' : q ≲[coarse] 1)
    (hw : Confined (fun j => -(lam j)) (-q) (wavePart x))
    (he : Confined (fun j => -(lam j)) (-q) (ellPart x)) (w : Turn) :
    OBall faint (full (-1)) (w.field x) (q ^ (-0.5 : ℝ)) := by
  have u : OMB .base (full (-0.5)) (temp (-1)) injectU 1 := by
    rw [show (-0.5 : ℝ) = -1 + 0.5 by norm_num]
    exact KitCost.u.shift.bound _
  have ha := use_one u (negative h.wave_l2 hw hq hq' _ (by norm_num))
  have hb := use_one lift_neg (negative h.ell_cost he hq hq' _ (by norm_num))
  simp only [Turn.field_eq]
  apply use_one w.mb_negative
  exact ((weaken ha (.of_forall (temp_dominates (by norm_num)))).add
    (hb.trans (by aprice [hq]))).congr ((inject_formula h.motif.conorm).mono Eq.symm)

theorem field_motif [ConAPI] (h : Modest x) (w : Turn) :
    Motif 7 (w.field x) := by
  have v : Motif 7 (injectPair x) := by
    simpa only [mul_one] using MotifOver.rough_order (k := 7) (n := 1) h.motif
      (rough_injectPair.mono_budget (Budget.base_le _)) (by norm_num)
  simp only [Turn.field_eq]
  simpa only [mul_one] using v.rough (w.rough.mono_budget (Budget.base_le _))
end Modest

theorem ap_eq_of_entry {I J : Type} {X : MatOp I J} {x y : Arr I}
    (h : ∀ j i, X.get j i ≠ 0 → x i = y i) :
    X x = X y := by
  rw [← sub_eq_zero, ← X.ap_sub]
  funext j
  by_contra e
  obtain ⟨i, hi, hn⟩ := exists_of_ap_ne e
  exact hn (sub_eq_zero.mpr (h j i hi))

section

variable [Request] [Design] [Scene] {I J : Type} [Fintype I] [Fintype J]
    {p A Z : Hy ℝ} {X : Hy (COp I J)} {x : Hy (CField I)}

theorem lamp_faint [LampAPI] (h : Swift .cyl .base A p 8 X) (hp : Ev (1 ≤ p)) :
    Lamp faint A p X :=
  LampAPI.swift ⟨h.reg, fun x y => (h.bound x y).mono (Budget.base_le _)⟩ hp le_rfl

theorem lamp_ell (h : Lamp faint A p X) (hx : OBall faint 1 x Z) :
    EllPrice p (A * Z) (X x) := by
  simpa only [EllPrice, mul_assoc] using h.of_l2 hx.fits hx.norm

theorem lift_ell {Z' : Hy ℝ} (hx : EllPrice p Z x) (hz : Z ≲[faint] Z') :
    EllPrice p Z' x :=
  hx.mono hz (.mul .rfl hz) (.mul .rfl hz) (.mul .rfl hz)

theorem lift_slot (hx : EllPrice p 1 x) (hp : Ev (1 ≤ p)) :
    SlotPrice p x :=
  hx.mono (by aprice [hp]) (by aprice []) (by aprice []) (by aprice [])

end

@[expose] def cage (p : ℝ) := Set.Icc (p / 16) (16 * p)

namespace Selector
open Ledger

variable [Request] [Design] [Scene] {I : Type} [Fintype I]
  {p : Hy ℝ} {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)}
  {z : Hy RawField}

theorem enter (sel : Selector p O a) :
    Ev (∀ v, O (lamSlice (cage p) v) = O v) := by
  filter_upwards [sel.column, sel.upper] with _ g h v
  apply ap_eq_of_entry; intro j i hij
  rw [lamSlice_ap, ite_eq_left]
  exact ⟨g j i hij, h j i hij⟩

theorem fare [LampAPI] (sel : Selector p O a)
    {Z : Hy ℝ} (h : OBall faint 1 (lamSlice (cage p) z) Z) :
    EllPrice p Z (O z) :=
  (lift_ell (lamp_ell (lamp_faint (sel.snap 8 1).swift sel.one_le) h)
    (by simp only [one_mul]; exact .rfl)).congr (sel.enter.mono fun e => e _)

theorem fare_neg [LampAPI] (sel : Selector p O a)
    {Z : Hy ℝ} (h : OBall faint (full (-1)) z Z) :
    EllPrice p (p * Z) (O z) := by
  apply sel.fare
  exact ((lift faint (-1) (by norm_num) (S := cage p) (p := 16 * p)
    (by aprice [sel.one_le]) (.of_forall (fun hx => hx.2))).ap h).trans (by aprice [])

end Selector

/-! ## Leakage estimates -/

@[expose] def Fork {I : Type} [Period] (l h : ℝ) (S : Set ℝ) (x : CField I) : Prop :=
  S ⊆ Set.Ici (2 * l) ∧ ∀ i, x i ≠ 0 →
    lam i.1 ≤ l ∨ (1 ≤ h ∧ S ⊆ Set.Iic h ∧ 2 * h ≤ lam i.1)

namespace Ledger
section

variable {I J : Type} [HPeriod]
  {w : Hy (Wt (CIdx × I))} {z : Hy (Wt (CIdx × J))}
  {x : Hy (CField I)} {S : Hy (Set ℝ)} {l h : Hy ℝ}

theorem across {b : Budget} {A B : Hy ℝ} (X : Hy (COp I J))
    (gap : ∀ T : Hy (Set ℝ), Ev (lamGap S T) →
      OMB .base w z (lamSlice S ⊚ X ⊚ lamSlice T) A)
    (hf : Ev (Fork l h S x)) (hx : OBall b w x B) :
    OBall b z (lamSlice S (X x)) (A * B) := by
  have side (W T : Hy (Set ℝ)) (hg : Ev (∀ i, lamSlice W x i ≠ 0 →
        lamGap S T ∧ lam i.1 ∈ T)) :
      OBall b z (lamSlice S (X (lamSlice W x))) (A * B) := by
    by_cases e : Ev (lamGap S T)
    · exact (use_mul (gap T e) ((slice b W).ap₁ hx)).congr
        (hg.mono fun g => lamSlice_mul_ap X (fun i hi => (g i hi).2))

    · apply RBall.zero.congr
      filter_upwards [hg, ev_not.mpr e] with _ g f
      have H : lamSlice W x = 0 :=
        funext fun i => not_ne_iff.mp (fun hi => f (g i hi).1)
      rw [H, map_zero, map_zero]
  let W : Hy (Set ℝ) := Set.Iic l
  refine ((side W W ?_).add (side Wᶜ (Set.Ici (2 * h)) ?_)).congr (.of_forall (by
    intro; rw [← map_add, ← map_add, slice_parts]))
  · refine hf.mono fun f i hi => ?_
    have hlow := (slice_support hi).2
    exact ⟨⟨l, (one_le_lam _).trans hlow, Or.inr ⟨Set.Subset.rfl, f.1⟩⟩, hlow⟩
  · refine hf.mono fun f i hi => ?_
    obtain ⟨a, c⟩ := slice_support hi
    obtain ⟨b, d, e⟩ := (f.2 _ a).resolve_left c
    exact ⟨⟨h, b, Or.inl ⟨d, Set.Subset.rfl⟩⟩, e⟩

end

theorem fork_zero {I : Type} [Period] {l h : ℝ} {S : Set ℝ}
    {x : CField I} (hf : Fork l h S x) : lamSlice S x = 0 := by
  funext i
  by_contra e
  obtain ⟨hi, hl⟩ := slice_support e
  rcases hf.2 _ hi with k | ⟨-, a, k⟩
  · linarith only [lam_pos i.1, k, show 2 * l ≤ lam i.1 from hf.1 hl]
  · linarith only [lam_pos i.1, k, show lam i.1 ≤ h from a hl]

variable [Request] [Design] [Scene] {p d l h : Hy ℝ} {S : Hy (Set ℝ)}

theorem charge_deriv {I : Type} (hp : Ev (1 ≤ p)) (hd : Ev (0 < d))
    (hpd : p ≲[faint] d) (hs : Ev (S ⊆ Set.Ici d)) :
    OMB faint (full 1) 1 (lamSlice (I := I) S) p⁻¹ :=
  (drop faint 1 (by norm_num) hd hs).trans (by aprice [hp, hd, hpd])

theorem moot_tail {I : Type} {x : Hy (CField I)} (h : Confined lam p x) :
    Moot (lamSlice (Set.Iic p)ᶜ x) :=
  RBall.congr h (.of_forall (by intro; funext i; simp [lamSlice_ap]))

variable [Kit]

section
variable [Stage] [KitSym] [RawKit] [ThroughAPI]

theorem turn_gap (w : Turn) {x : Hy RawField} (hf : Ev (Fork l h S x))
    (hx : OBall faint (full (-1)) x 1) :
    OBall faint (full 1) (lamSlice S (w.pass x)) 1 := by
  cases w
  · exact RBall.zero.congr (hf.mono (fun g => by simp [Turn.pass, fork_zero g]))
  · simpa [Turn.pass] using
      across opK (fun _ => ThroughAPI.actual.gap) hf hx

theorem u_leak [KitCost] {x : Hy Wave}
    (hp : Ev (1 ≤ p)) (hd : Ev (0 < d))
    (hpd : p ≲[faint] d) (hs : Ev (S ⊆ Set.Ici d))
    (hf : Ev (Fork l h S x)) (hx : OBall faint 1 x 1) :
    OBall faint 1 (lamSlice S (injectU x)) (p ^ (-0.5 : ℝ)) := by
  let q : Hy ℝ := p ^ (1 / 3 : ℝ)
  let W : Hy (Set ℝ) := Set.Iic q
  have hq : Ev (0 < q) := by unfold q; aprice [hp]
  have a := (charge_deriv hp hd hpd hs).ap
    (use_one KitCost.u_one ((float faint 1.5 (by norm_num) hq (S := W)
      (.of_forall (fun v => v))).ap hx))
  have g : Ev (Fork l h S (lamSlice Wᶜ x)) :=
    hf.mono fun f => ⟨f.1, fun i hi => f.2 _ (slice_support hi).1⟩
  have g' : Ev (Wᶜ ⊆ Set.Ici q) :=
    .of_forall (by intro _ r v; exact le_of_lt (not_le.mp (show ¬ r ≤ q from v)))
  have b := across injectU (fun _ => ThroughAPI.u_gap) g
    ((sink faint (-1.5) (by norm_num) hq g').ap hx)
  exact ((a.trans (by unfold q; aprice [hp])).add
    (b.trans (by unfold q; aprice [hp]))).congr (.of_forall (by
      intro; rw [← map_add, ← map_add, slice_parts]))

end

variable [RunAPI] [RoughAPI]
open scoped Front.Epoch.Rates

theorem discounted_lift {x : Hy RunField}
    (hx : Modest x) (dsc : Discount p x) (hp : Ev (1 ≤ p)) (hp' : p ≲[coarse] 1)
    (hd : Ev (0 < d)) (hpd : p ≲[faint] d) (hs : Ev (S ⊆ Set.Ici d)) :
    OBall faint 1 (lamSlice S (ellLift (ellPart x))) (p ^ (-0.5 : ℝ)) := by
  have void (v : Hy (CField EllIx)) (hv : Moot v) :
      OBall faint 1 (lamSlice S (ellLift v)) (p ^ (-0.5 : ℝ)) :=
    (slice faint S).ap₁ (use_one lift_base (erase _ hv (by aprice [hp, hp'])))
  rcases dsc with e | ⟨q, qlo, e⟩
  · exact void _ e
  let W : Hy (Set ℝ) := Set.Iic (max 1 q)
  have lo := ((float faint 1 (by norm_num) (p := max 1 q) (by aprice []) (S := W)
    (.of_forall (fun v => v))).ap hx.ell_cost)
  have a := (charge_deriv hp hd hpd hs).ap (use_one ellLift_one lo)

  have b := void _ (moot_tail (e.snd.mono (.of_forall (le_max_right 1 q))))
  exact ((a.trans (by aprice [hp, qlo])).add b).congr
    (.of_forall (by intro; rw [← map_add, ← map_add, slice_parts]))

end Ledger

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
