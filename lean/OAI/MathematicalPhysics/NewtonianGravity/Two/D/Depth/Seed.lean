module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth.Runs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Placement
import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
import OAI.MathematicalPhysics.NewtonianGravity.Two.Pass
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Root implementations in soft coordinates

For the machine at depth zero, request a soft model locking in
a sufficiently good realization with access. We arrange a job so
that every sufficiently good implementation of that model also
realizes the root, with comparison of the two table versions as
well as all traces.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth
namespace Seed

open Symp Metric Set Filter Function
open scoped Topology ContDiff
open scoped OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

open Renewal Sync
open Force (Plane)

/-! ## Comparing finite traces in one chart -/

variable {k : ℕ} {X : Set Plane} {u v : Plane → Plane} {x : Plane}
  {J : Job} {C : Plane ≃ Plane} {a : ℝ}

theorem eventually_cb (k : ℕ) (hX : IsCompact X) (h : ContDiff ℝ ω u) :
    ∀ᶠ B in atTop, ∀ x ∈ X, CBound k u x B :=
  eventually_cBound_compact hX (fun _ _ => (h.of_le le_top).contDiffAt)

theorem cb_actual {B e : ℝ} (he : e ≤ 1) (hu : CBound k u x B)
    (huv : CBound k (v - u) x e) : CBound k v x (1 + B) :=
  ((huv.mono he).add hu).congr (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

def cost (k : ℕ) (B H : ℝ) : ℝ :=
  k.factorial * max 1 (1 + B) ^ k + lipCoeff k (1 + B) * H

theorem cmp_step {B H e A : ℝ} (he : e ≤ 1) (hJ : 1 + B ≤ J.radius)
    (hA : cost k B H ≤ A) (hu : CBound k u x B) (huv : CBound k (v - u) x e)
    {f g : Plane → Plane} (hf : ∀ y ∈ J.disk, CBound (k+1) f y H)
    (hfg : ∀ y ∈ J.disk, CBound k (g - f) y e) :
    CBound k (g ∘ v - f ∘ u) x (A * e) := by
  have hv := cb_actual he hu huv
  have hu' := hu.mono (le_add_of_nonneg_left zero_le_one)
  have mu := mem_closedBall_zero_iff.mpr (hu'.norm_le.trans hJ)
  have mv := mem_closedBall_zero_iff.mpr (hv.norm_le.trans hJ)
  have left := (hfg _ mv).comp hv
  have right := CBound.comp_sub
    (fun _ h => hf _ ((convex_closedBall ..).segment_subset mv mu h))
    hv.sub_center hu'.sub_center huv
  refine ((left.add right).congr (Eventually.of_forall fun _ =>
    (sub_add_sub_cancel ..).symm)).mono ?_
  rw [mul_right_comm _ e, ← add_mul]
  exact mul_le_mul_of_nonneg_right hA huv.nonneg

def ret (C : Plane ≃ Plane) (n : ℕ) (Q : Plane → Plane) : Plane → Plane :=
  C.symm ∘ Q^[n] ∘ C

lemma orbit_succ (P : Plane → Plane) (j : ℕ) :
    orbit P (j+1) u = P ∘ orbit P j u := by
  rw [orbit, iterate_succ']
  rfl

lemma smooth_orbit (M : Model) (h : ContDiff ℝ ω u) (j : ℕ) :
    ContDiff ℝ ω (orbit M.T j u) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [orbit_succ]; exact (U.Soft.analytic_T ..).comp ih

/-- Finite trace controls and comparison in the single gate-test chart. -/
structure Tracks (J : Job) (C : Plane ≃ Plane) (X : Set Plane) (n : ℕ)
    (Q : Plane → Plane) (D e : ℝ) : Prop where
  model : ∀ j ≤ n, ∀ x ∈ X, CBound J.high (orbit J.model.T j C) x D
  stays : ∀ j ≤ n, MapsTo (orbit Q j C) X J.disk
  diff : ∀ j ≤ n, ∀ x ∈ X,
    CBound J.high (orbit Q j C - orbit J.model.T j C) x e
  cmp : ∀ x ∈ X, CBound J.high (ret C n Q - ret C n J.model.T) x e

/-- If the job disk covers the model trace with room to spare,
we have Lipschitz comparison of realized finite traces to the model. -/
theorem robust_job {n : ℕ} {B : ℝ} (hc : IsChart (std 2) (std 2) C a)
    (hmodel : ∀ j ≤ n, ∀ x ∈ X, CBound J.high (orbit J.model.T j C) x B)
    (hJ : 1 + B ≤ J.radius) :
    ∃ D > 0, ∀ δ, 0 < δ → D * δ ≤ 1 →
      ∀ Q, Meets J Q δ → Tracks J C X n Q D (D * δ) := by
  have hc' := (hc.symm (isSymp_std _)).analytic
  have hX : IsCompact J.disk := isCompact_closedBall ..
  have ht : ContDiff ℝ ω J.model.T := U.Soft.analytic_T ..
  obtain ⟨H, hT, hC⟩ := ((eventually_cb (J.high+1) hX ht).and
    (eventually_cb (J.high+1) hX hc')).exists
  let A := max 1 (cost J.high B H)
  let D := max (A ^ (n+1)) B
  have hA : 1 ≤ A := le_max_left ..
  have cost_le : cost J.high B H ≤ A := le_max_right ..
  have hD (j) (hj : j ≤ n+1) : A ^ j ≤ D :=
    le_max_of_le_left (pow_le_pow_right₀ hA hj)
  refine ⟨D, lt_of_lt_of_le (pow_pos (zero_lt_one.trans_le hA) _) (hD _ le_rfl), ?_⟩
  intro δ hδ hsmall Q hQ
  have lo (j : ℕ) : δ ≤ A ^ j * δ :=
    le_mul_of_one_le_left hδ.le (one_le_pow₀ hA)
  have hi (j) (hj : j ≤ n) : A ^ j * δ ≤ D * δ :=
    mul_le_mul_of_nonneg_right (hD j (Nat.le_succ_of_le hj)) hδ.le
  have cmp (j) (hj : j ≤ n) (x) (hx : x ∈ X) :
      CBound J.high (orbit Q j C - orbit J.model.T j C) x (A ^ j * δ) := by
    induction j with
    | zero =>
      rw [pow_zero, one_mul]
      change CBound _ (⇑C - ⇑C) _ _
      rw [sub_self]
      exact CBound.zero.mono hδ.le
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      rw [orbit_succ, orbit_succ, pow_succ', mul_assoc]
      exact cmp_step ((hi j hj').trans hsmall) hJ cost_le
        (hmodel j hj' x hx) (ih hj') hT (fun _ hy => (hQ.close.bound hy).mono (lo j))
  refine ⟨fun j hj x hx => (hmodel j hj x hx).mono (le_max_right ..),
    fun j hj x hx => ?_,
    fun j hj x hx => (cmp j hj x hx).mono (hi j hj),
    fun x hx => ?_⟩
  · have h := cb_actual ((hi j hj).trans hsmall) (hmodel j hj x hx) (cmp j hj x hx)
    exact mem_closedBall_zero_iff.mpr (h.norm_le.trans hJ)
  · refine (cmp_step ((hi n le_rfl).trans hsmall) hJ cost_le
      (hmodel n le_rfl x hx) (cmp n le_rfl x hx) hC (g := C.symm) ?_).mono ?_
    · intro y _
      rw [sub_self]
      exact CBound.zero.mono (hδ.le.trans (lo n))
    · rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (hD _ le_rfl) hδ.le

theorem robust (n k : ℕ) (hX : IsCompact X) {M : Model} (hM : M.Valid)
    (hc : IsChart (std 2) (std 2) C a) :
    ∃ r, let J : Job := ⟨M, r, k⟩
      J.Ok ∧ ∃ D > 0, ∀ δ, 0 < δ → D * δ ≤ 1 →
        ∀ Q, Meets J Q δ → Tracks J C X n Q D (D * δ) := by
  have h : ∀ᶠ B in atTop, ∀ j : Fin (n+1), ∀ x ∈ X,
      CBound k (orbit M.T j C) x B :=
    eventually_all.mpr fun j => eventually_cb _ hX (smooth_orbit M hc.analytic j)
  obtain ⟨B, hB⟩ := h.exists
  obtain ⟨r, hr, hr'⟩ := ((hM.eventually_job k).and (eventually_ge_atTop (1+B))).exists
  exact ⟨r, hr, robust_job hc (fun j hj => hB ⟨j, Nat.lt_succ_of_le hj⟩) hr'⟩

variable {n : ℕ} {Q : Plane → Plane} {D e δ : ℝ}

theorem meets_model (J : Job) (hδ : 0 < δ) : Meets J J.model.T δ := by
  have h : IsChart (std 2) (std 2) J.model.T 1 := U.Soft.isChart_T ..
  refine ⟨fun _ _ => h.analytic.contDiffAt, fun _ _ => Eventually.of_forall fun x => ?_, ?_⟩
  · simpa only [one_smul] using h.preserves x
  · rw [sub_self]
    exact Small.zero hδ

theorem Tracks.canonical (h : Tracks J C X n Q D e)
    (hc : IsChart (std 2) (std 2) C a)
    (hQ : Meets J Q δ) (hx : x ∈ X) :
    CanAt (std 2) (std 2) (ret C n Q) x := by
  have h' (j : ℕ) (hj : j ≤ n) : CanAt (std 2) (std 2) (Q^[j]) (C x) := by
    induction j with
    | zero => exact CanAt.id ..
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      have hy := h.stays j hj' hx
      rw [iterate_succ']
      exact CanAt.comp ⟨hQ.analytic _ hy, (hQ.preserves _ hy).self_of_nhds⟩ (ih hj')
  exact (h' n le_rfl).conjugate hc (isSymp_std _)

/-! ## Applying to placed patches -/

variable {m : Machine 2} {p : Placement m} {q : Request 2} {s : m.Phase}
  {ε : ℝ}

def region (p : Placement m) : Set Plane := closedBall 0 p.bound

lemma box (hp : p.Valid q) (hr : q.radius = 1) : BoxRadius p.test width := by
  refine ⟨by unfold width; positivity, by norm_num [width], ?_⟩
  rw [hp.D, hp.A, hr, closedBall_prod_same]
  exact closedBall_subset_closedBall (by norm_num [width])

lemma maps (hp : p.Valid q) (s) : MapsTo (p.shift s) m.disk (region p) :=
  fun _ hx => ball_subset_closedBall (hp.maps s hx)

lemma region_loc (hp : p.Valid q) {i} (hx : x ∈ p.test.K i) :
    region p ∈ 𝓝 (p.test.g i x) := by
  obtain ⟨l, rfl⟩ := hp.index.2 i
  rw [hp.src]
  have hx' := ball_subset_closedBall (hp.disk l hx)
  exact mem_of_superset (isOpen_ball.mem_nhds (hp.maps _ hx')) ball_subset_closedBall

lemma disk (hp : p.Valid q) (l : m.Edge) : l.K ⊆ m.disk :=
  fun _ hx => ball_subset_closedBall (hp.disk l (interior_subset (hp.wide l hx)))

lemma pull (h : CBound k u (p.shift s x) D) :
    CBound k (u ∘ p.shift s) x D := by
  rw [Placement.shift_apply, add_comm] at h
  exact h.translate.congr (Eventually.of_forall fun _ => congrArg u (add_comm ..))

lemma Tracks.cmp_patch (h : Tracks J C (region p) n Q D e)
    (hp : p.Valid q) (hk : k ≤ J.high) (i) (x) (hx : x ∈ p.test.K i) :
    CBound k (ret C n Q - ret C n J.model.T) (p.test.g i x) e :=
  (h.cmp _ (mem_of_mem_nhds (region_loc hp hx))).of_le hk

theorem Tracks.fits (h : Tracks J C (region p) n Q D e)
    (hp : p.Valid q) (hc : IsChart (std 2) (std 2) C a)
    (hQ : Meets J Q δ) (hk : k+1 ≤ J.high) (he : e ≤ ε/2)
    (hm : p.test.Matches (k+1) (ε/2) (ret C n J.model.T)) :
    p.Fits (ret C n Q) k ε where
  match_gate i := by
    obtain ⟨t, ht, hb⟩ := (hm i).exists_bound
    refine small_of_bound ((add_lt_add_of_le_of_lt he ht).trans_eq (add_halves ε)) ?_
    intro x hx
    have ha := h.cmp_patch hp hk i x hx
    have ha' : CBound (k+1) ((ret C n Q - ret C n J.model.T) ∘ p.test.g i) x e := by
      obtain ⟨l, rfl⟩ := hp.index.2 i
      rw [hp.src] at ha ⊢
      exact pull ha
    exact (ha'.add (hb x hx)).congr
      (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)
  analytic _ _ hx :=
    (h.canonical hc hQ (mem_of_mem_nhds (region_loc hp hx))).analytic.analyticAt
  preserves _ _ hx :=
    mem_of_superset (region_loc hp hx) fun _ hy => (h.canonical hc hQ hy).preserves

/-! ## Installing the root layer -/

/-- A single layer for a return table of the gate map.
Only the table changes from model to actual. -/
def layer (p : Placement m) (C : Plane ≃ Plane) (a : ℝ) (T : Table m) : Layer m :=
  ⟨T, fun s => (p.shift s).trans C, Real.sqrt a⟩

variable {T : Table m}

lemma canonical_shift (Ω : Bil Plane) (p : Placement m) (s) (x) :
    CanAt Ω Ω (p.shift s) x := by
  change CanAt Ω Ω (fun y => id y + p.tag s) x
  refine ⟨contDiffAt_id.add contDiffAt_const, ?_⟩
  rw [fderiv_add_const, fderiv_id]
  exact preserves_id Ω

theorem Tracks.runs (h : Tracks J C (region p) n Q D e)
    (hp : p.Valid q) (ha : 0 < a) (hc : IsChart (std 2) (std 2) C a) (hn : 0 < n)
    (hT : p.From (ret C n Q) T) :
    (layer p C a T).Runs Q J.disk n where
  pos := hn
  d_pos := Real.sqrt_pos_of_pos ha
  chart s x hx := by
    refine ⟨h.stays 0 (Nat.zero_le _) (maps hp s hx), ?_⟩
    rw [show (layer p C a T).d ^ 2 = a from Real.sq_sqrt ha.le]
    exact (hc.canAt _).comp (canonical_shift _ p s x)
  step l x hx := by
    have hloc : p.wide l ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (hp.wide l hx)
    exact mem_of_superset hloc fun y hy =>
      (C.apply_symm_apply _).symm.trans (congrArg C (hT.act l y hy))
  stays l _ hx j hj := h.stays j hj.le (maps hp _ (disk hp l hx))

theorem Tracks.traces (h : Tracks J C (region p) n Q D e) (hp : p.Valid q)
    (hk : k ≤ J.high) {B t : ℝ} (hD : D ≤ B) (ht : e ≤ t) (a : ℝ) (T U : Table m) :
    Traces (layer p C a T) (layer p C a U) J.model.T Q n
      (fun f g x => CBound k f x B ∧ CBound k (g - f) x t) := by
  let F (s) := C ∘ p.shift s
  have all (j) (hj : j ≤ n) (s x) (hx : x ∈ m.disk) :
      CBound k (orbit J.model.T j (F s)) x B ∧
      CBound k (orbit Q j (F s) - orbit J.model.T j (F s)) x t :=
    ⟨(pull ((h.model j hj _ (maps hp s hx)).of_le hk)).mono hD,
      (pull ((h.diff j hj _ (maps hp s hx)).of_le hk)).mono ht⟩
  exact ⟨all 0 (Nat.zero_le _), fun l j hj x hx => all j hj.le _ x (disk hp l hx)⟩

end Seed

open Seed Symp Renewal Sync
open scoped OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

public theorem seed : Sync.CanPlace → ModelSupply → Seed := by
  intro place models q hq hr m hmq k η hη
  obtain ⟨p, hp⟩ := place (le_refl 2) hq hmq
  obtain ⟨ε, hε, cost, _, works⟩ := hp.works k η hη
  obtain ⟨M, hM, width_eq, C, ⟨⟨a, ha, hc⟩, n, hn, hm⟩, target⟩ :=
    models _ (k+1) _ _ (half_pos hε) (box hp hr)
  obtain ⟨r, hJ, D, hD, robust⟩ :=
    robust n (k+1) (X := region p) (isCompact_closedBall ..) hM hc
  let J : Job := ⟨M, r, k+1⟩
  let δ₀ := min 1 (ε/2) / D
  have hδ₀ : 0 < δ₀ := div_pos (lt_min one_pos (half_pos hε)) hD
  have setup (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ δ₀) (Q) (hQ : Meets J Q δ) :
      Tracks J C (region p) n Q D (D * δ) ∧ p.Fits (ret C n Q) k ε := by
    obtain ⟨h₁, h₂⟩ := le_min_iff.mp ((le_div_iff₀' hD).mp hδ')
    have tracks := robust δ hδ h₁ Q hQ
    exact ⟨tracks, tracks.fits hp hc hQ le_rfl h₂ hm⟩

  -- Fix the model root once.
  obtain ⟨base, fit⟩ := setup δ₀ hδ₀ le_rfl _ (meets_model J hδ₀)
  obtain ⟨T, hT, root⟩ := works.root fit
  have runs := base.runs hp ha hc hn hT
  let B := max D (cost * D)
  have hB : D ≤ B := le_max_left ..
  refine ⟨J, hJ, layer p C a T, n, hn, runs.d_pos, B, hD.trans_le hB, δ₀, hδ₀, ?_⟩

  -- The actual table, traces, and all comparisons.
  intro δ hδ hδ' Q hQ
  obtain ⟨tracks, fit'⟩ := setup δ hδ hδ' Q hQ
  obtain ⟨U, hU, root'⟩ := works.root fit'
  have hk : k ≤ J.high := Nat.le_succ k
  refine ⟨layer p C a U, rfl, ⟨width_eq, ?_⟩, runs,
    tracks.runs hp ha hc hn hU, root, root', ?_,
    tracks.traces hp hk hB (mul_le_mul_of_nonneg_right hB hδ.le) a T U⟩
  · intro b
    change M.target b = C ∘ p.shift (m.port b)
    rw [target, hp.box]
  · have cmp := works.compare fit' fit hU hT (mul_pos hD hδ) (tracks.cmp_patch hp hk)
    rw [← mul_assoc] at cmp
    exact cmp.mono le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) hδ.le)

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth
