module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooting.PathWayLong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Warranty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathWayDrift

/-!
# Travel cost: tolls and weather

First the tolls (Shooting namespace), then their application to internal
estimates for the through-ray warranty (Way namespace). This file concerns
particularly the reading of the estimates, as opposed to who at a station
can issue the warranty.

## Tolls

General long-ray jet estimates. These will be used both for building
packets and to bound sending from the vertex.

If the metric is well-behaved, then the cost to travel a segment depends on
time, cost of the phase-space derivative, cost of the frequency in both directions.
`Move` gives us that one needn't explicitly estimate high derivatives of
flow to get high-order estimates out. And symplecticity lets us measure
phase-space derivatives on initial segments only.

We use the estimates in two situations:
* For each finite jet order there's an exponential rate bound (payment in
  a polynomial budget).
* All-order estimates in a specified budget; for this the exponential rate
  on initial segments will be small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Shooting.Toll
open Ultra.Extensions

open _root_.Set _root_.Filter Stab.Port Stab.Laser.Ray Ultra Bichar EAlg
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Billed (j : ℕ) (C : ℝ) (f : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ j f x
  cost : jnorm j f x ≤ C

lemma Billed.order {j : ℕ} {C : ℝ} {f : E → F} {x : E} (h : Billed j C f x)
    {k : ℕ} (hk : k ≤ j) : Billed k C f x :=
  ⟨h.cd.of_le (by exact_mod_cast hk), (jnorm_mono hk).trans h.cost⟩

lemma Billed.congr {j : ℕ} {C : ℝ} {f g : E → F} {x : E} (h : Billed j C f x)
    (he : g =ᶠ[𝓝 x] f) : Billed j C g x :=
  ⟨h.cd.congr_of_eventuallyEq he, (jnorm_congr he).le.trans h.cost⟩

lemma Billed.translate {j : ℕ} {C : ℝ} {f : E → F} {x a : E} (h : Billed j C f (x + a)) :
    Billed j C (fun y => f (y + a)) x :=
  ⟨h.cd.comp x (contDiffAt_id.add contDiffAt_const),
    (jnorm_comp_add_right ..).le.trans h.cost⟩

lemma paid {j : Hy ℕ} {C A : Hy ℝ} {f : Hy (E → F)} {x : Hy E}
    {b : Budget} (hC : C ≲[b] A) (h : Ev (Billed j C f x)) :
    JetAt b j A f x :=
  .of_bound hC (h.mono fun h => ⟨h.cd, h.cost⟩)

end

/-! ### Meter -/

/-- The coefficient in sending before the exponential is applied. -/
def raw (G : Mat 4 4) (p : V 3) : Ten ℝ :=
  (Real.sqrt |G.det| * |aff G p|)⁻¹ • Reduced.emit (Reduced.encode G) (wav G p)

lemma send_eq (g : Met) (s t : ℝ) (e : Phase) :
    Signal.send g s (Sky.ofPhase t e) =
      Real.exp (2 * (s - t)) • raw (g (tx t e.1)) e.2 := by
  unfold Signal.send Sky.ofPhase Sky.t Sky.nullVec
  simp only [tx_zero, Pi.neg_apply, abs_neg, raw, smul_smul, div_eq_mul_inv]
  rfl

private lemma emit_smul (u : Ten ℝ) (v : V 4) (r : ℝ) :
    Reduced.emit u (r • v) = r • r • Reduced.emit u v := by
  rw [Reduced.emit, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, map_smul, map_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm _ r, smul_comm _ r]
  rfl

lemma raw_smul (G : Mat 4 4) (p : V 3) {r : ℝ} (hr : 0 < r) :
    raw G (r • p) = r • raw G p := by
  rw [raw, wav_smul _ _ hr.le, aff_smul _ _ hr.le, abs_mul, abs_of_pos hr,
    mul_left_comm _ r, mul_inv_rev, emit_smul, mul_smul, inv_smul_smul₀ hr.ne',
    smul_comm _ r]
  rfl

lemma cd_abs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {n : ℕ∞ω} (hf : ContDiffAt ℝ n f x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun y => |f y|) x := by
  rcases h.lt_or_gt with h | h
  · exact hf.neg.congr_of_eventuallyEq ((hf.continuousAt.eventually
      (gt_mem_nhds h)).mono fun _ => abs_of_neg)
  · exact hf.congr_of_eventuallyEq ((hf.continuousAt.eventually
      (lt_mem_nhds h)).mono fun _ => abs_of_pos)

lemma cd_raw {G : Mat 4 4} {p : V 3} (h : Sliced G) (hp : p ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun z => raw z.1 z.2) (G, p) := by
  have hd := abs_pos.mpr h.det_ne
  have ha := (aff_neg h hp).ne
  exact ((((cd_abs contDiffAt_fst.matrix_det h.det_ne).sqrt hd.ne').mul
    (cd_abs (cd_aff h hp) ha)).inv
    (mul_ne_zero (Real.sqrt_pos.mpr hd).ne' (abs_pos.mpr ha).ne')).smul
    (Reduced.emit_cd (Reduced.encode_cd contDiffAt_fst (Reduced.sliced_entry h).ne')
      (cd_wav h hp) (Reduced.good_encode h))

/-- Collection of field and reading functions needed on a trip.
The meter on unit momenta, with its jets, remains inexpensive along
good metrics. By homogeneity, this will still be true along segments
where the (non-unit) frequency is under control in both directions. -/
def meter (g : Met) (q : ℝ × Phase) : Phase × (V 4 × Ten ℝ) × ℝ :=
  let G := g (tx q.1 q.2.1)
  let p := q.2.2
  (field g q, (wav G p, raw G p), (aff G p)⁻¹)

lemma tends_meter {ι : Type} {l : Filter ι} {g : Met} {gi : ι → Met}
    {q : ℝ × Phase} {n : ℕ∞ω} (h : TendsCAt (n + 1) l gi g (tx q.1 q.2.1))
    (hs : Sliced (g (tx q.1 q.2.1))) (hp : q.2.2 ≠ 0) :
    TendsCAt n l (fun i => meter (gi i)) (meter g) q := by
  have h' : TendsCAt n l (fun _ z => tx z.1 z.2.1) (fun z => tx z.1 z.2.1) q :=
    (contDiffAt_fst.tx contDiffAt_snd.fst).tendsCAt
  have c := (h'.andThen (h.of_le (le_self_add ..))).prodMk tendsCAt_snd.snd
  exact (tends_field (e := q.2) h hs hp).prodMk
    (((c.post (cd_wav hs hp)).prodMk (c.post (cd_raw hs hp))).prodMk
      (c.post ((cd_aff hs hp).inv (aff_neg hs hp).ne)))

lemma meter_shift (g : Met) (a : ℝ) (q : ℝ × Phase) :
    meter (shift a g) q = meter g (q + (a, 0)) := by
  rcases q with ⟨t, e⟩
  simp only [meter, field_shift, Prod.mk_add_mk, add_zero, shift, ← tx_add]

def charge (r : ℝ) (z : Phase × (V 4 × Ten ℝ) × ℝ) :=
  (rescale r z.1, r • z.2.1, r⁻¹ • z.2.2)

lemma meter_rescale (g : Met) (q : ℝ × Phase) {r : ℝ} (hr : 0 < r) :
    meter g (q.1, rescale r q.2) = charge r (meter g q) := by
  simp only [meter, charge, field_rescale hr, rescale_fst, rescale_snd, wav_smul _ _ hr.le,
    aff_smul _ _ hr.le, raw_smul _ _ hr, mul_inv]
  rfl

/-! ### What is paid on a segment -/

structure Fee (C : ℝ) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Prop where
  freq : ‖(ray g s e t).2‖ ≤ C
  inverse : ‖(ray g s e t).2‖⁻¹ ≤ C
  jac : ‖phaseD (ray g) s e t‖ ≤ C

def Kit (j : ℕ) (C : ℝ) (g : Met) (x : V 4) : Prop :=
  ∀ p, ‖p‖ = 1 → Billed j C (meter g) (x 0, sp x, p)

lemma Kit.shift {j : ℕ} {C : ℝ} {g : Met} {x : V 4} (a : ℝ)
    (h : Kit j C g (x + tx a 0)) : Kit j C (Bichar.shift a g) x := by
  intro p hp
  refine (Billed.translate (f := meter g) (a := (a, 0)) ?_).congr
    (Eventually.of_forall (meter_shift g a))
  simpa [sp_add] using h p hp

def dropTime (a : ℝ) (q : ℝ × Phase) : ℝ × Phase := (q.1 - a, q.2)

/-- A single trip from an entry letter at a label. `a` is a time offset
for the cases where the tick may be large. -/
structure Ticket (j : ℕ) (C : ℝ) (g : Met) (a : ℝ) (r : Label → ℝ × Phase)
    (l : Label) (t : ℝ) : Prop where
  entry : Billed j C (fun y => dropTime a (r y)) l
  age : |t - a| ≤ C
  lives : Lives g (r l).1 (r l).2 t
  fee (u : ℝ) : u ∈ uIcc (r l).1 t → Fee C g (r l).1 (r l).2 u
  kit (u : ℝ) : u ∈ uIcc (r l).1 t → Kit j C g (event g (r l).1 (r l).2 u)

def endpoint (g : Met) (r : Label → ℝ × Phase) (z : Label × ℝ) :=
  (z.2, ray g (r z.1).1 (r z.1).2 z.2)

def arrive (g : Met) (r : Label → ℝ × Phase) (z : Label × ℝ) : Sky :=
  Sky.ofPhase z.2 (endpoint g r z).2

/-! ### Bound on transport from initial-segment bounds -/

lemma sym_lower (v : Phase) : ‖v‖ ≤ ‖dtautB v‖ := by
  rw [Prod.norm_def]
  apply max_le <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  · simpa [← dtaut_eq, dtaut, taut, Prod.norm_def, Pi.norm_single] using
      (dtautB v).le_opNorm (0, Pi.single i 1)
  · simpa [← dtaut_eq, dtaut, taut, Prod.norm_def, Pi.norm_single] using
      (dtautB v).le_opNorm (Pi.single i 1, 0)

lemma reverse_right {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t) :
    (phaseD (ray g) s e t).comp (phaseD (ray g) t (ray g s e t) s) =
      ContinuousLinearMap.id ℝ Phase := by
  simpa only [h.back, phaseD_self] using h.rev.comp_phaseD (lives_refl h.finish)

lemma reverse_cost {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t) :
    ‖phaseD (ray g) t (ray g s e t) s‖ ≤ ‖dtautB‖ * ‖phaseD (ray g) s e t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
    (sym_lower _).trans ?_
  have e' :
      dtautB (phaseD (ray g) t (ray g s e t) s v) =
      (dtautB v).comp (phaseD (ray g) s e t) := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [← dtaut_eq, ← h.symplectic, ← ContinuousLinearMap.comp_apply, reverse_right h]
    rfl
  rw [e', mul_right_comm]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_right (dtautB.le_opNorm v) (norm_nonneg _))

lemma span_cost {g : Met} {s t u : ℝ} {e : Phase} (h : Lives g s e t)
    (hu : Lives g s e u) :
    ‖phaseD (ray g) t (ray g s e t) u‖ ≤
      ‖phaseD (ray g) s e u‖ * (‖dtautB‖ * ‖phaseD (ray g) s e t‖) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reverse_cost h) (norm_nonneg _))
  refine le_trans ?_ (ContinuousLinearMap.opNorm_comp_le ..)
  rw [← h.comp_phaseD hu, ContinuousLinearMap.comp_assoc, reverse_right h]
  exact le_rfl

/-! ### Reading in a budget

`hc`: C allowed in budget. `ht`: ticket through order j, covering a
trip to t with this cost. We estimate at standard k ≥ 1 with `hk`: k ≤ j.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {b : Budget} {x : Hy E} {k : Hy ℕ}

lemma jet_var : JetAt b k 1 (fun y => y - x) x := by
  simpa only [neg_add_eq_sub] using
    (JetAt.id (k := k) (b := b) (x := -x + x)
      (by simp only [neg_add_cancel]; exact .const _)).comp_add_left (-x)

lemma jet_center {f : Hy (E → F)} (h : JetAt b k 1 f x) :
    JetAt b k 1 (fun y => f y - f x) x :=
  h.sub (.const h.val)

lemma jet_full {f : Hy (E → F)} (h : JetAt b k 1 (fun y => f y - f x) x)
    (hv : ‖f x‖ ≲[b] 1) : JetAt b k 1 f x := by
  simpa only [sub_add_cancel] using h.add (.const hv)

lemma jet_csmul {f : Hy (E → F)} {r : Hy ℝ} (h : JetAt b k 1 f x) (hr : r ≲[b] 1) :
    JetAt b k 1 (fun y => r • f y) x := by
  simpa only [mul_one] using h.const_smul hr

end

lemma meter_jet {b : Budget} {k : ℕ} {g : Hy Met} {q : Hy (ℝ × Phase)} {r : Hy ℝ}
    (hr : Ev (0 < r)) (hc : r ≲[b] 1) (hd : r⁻¹ ≲[b] 1)
    (h : JetAt b k 1 (meter g) (q.1, rescale r⁻¹ q.2)) :
    JetAt b k 1 (meter g) q := by
  let f : Hy (ℝ × Phase → ℝ × Phase) := fun y => (y.1, rescale r⁻¹ y.2)
  have hf : JetAt b k 1 (fun y => f y - f q) q := by
    have hq := jet_var (b := b) (k := k) (x := q)
    refine (hq.fst.prodMk (hq.snd.fst.prodMk (jet_csmul hq.snd.snd hd))).congr ?_
    exact .of_forall (.of_forall fun y => by simp [f, rescale, smul_sub])
  have j := JetAt.comp_centered (f := f) h hf (.const _)
  have l : JetAt b k 1 (fun y => charge r (meter g (f y))) q :=
    (j.fst.fst.prodMk (jet_csmul j.fst.snd hc)).prodMk
      ((jet_csmul j.snd.fst hc).prodMk (jet_csmul j.snd.snd hd))
  refine l.congr (hr.mono fun hr => .of_forall fun y => ?_)
  beta_reduce
  rw [← meter_rescale _ _ hr]
  simp [f, rescale, hr.ne']

section

variable {b : Budget} {k : ℕ} {g : Hy Met}
  {r : Hy (Label → ℝ × Phase)} {a C t : Hy ℝ} {l : Hy Label}
  {j : Hy ℕ}
  (hc : C ≲[b] 1) (ht : Ev (Ticket j C g a r l t))
  (hk : Ev (k ≤ j))

include hc ht

lemma ticket_age : t - a ≲[b] 1 :=
  (Budget.Bound.of_abs_le (ht.mono fun h => h.age.trans (le_abs_self _))).trans hc

include hk in
lemma ticket_entry : JetAt b k 1 (fun y => dropTime a (r y)) l :=
  (paid hc (ht.mono Ticket.entry)).of_le hk

lemma ticket_jac {u : Hy ℝ} (hu : Ev (u ∈ uIcc (r l).1 t)) :
    ‖phaseD (ray g) (r l).1 (r l).2 u‖ ≲[b] 1 := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hc
  filter_upwards [ht, hu] with i h hu using (h.fee u hu).jac

lemma ticket_leg : Move.Leg b (domain g) (field g) (r l).1 (r l).2 t where
  good := .of_forall (Bichar.good _)
  lives := ht.mono Ticket.lives
  duration := by
    have s : (r l).1 - a ≲[b] 1 := (Budget.Bound.of_abs_le
      (.of_forall (le_abs_self ‖(r l).1 - a‖))).trans
        (paid hc (ht.mono Ticket.entry)).fst.val
    simpa only [sub_sub_sub_cancel_right] using (ticket_age hc ht).sub s
  transport u w hu hw := by
    have hw' : Ev (w ∈ uIcc (r l).1 t) := by
      filter_upwards [hu, hw] with i hu hw using uIcc_subset_uIcc_right hu hw
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      ((ticket_jac hc ht hw').mul_left
        ((Budget.Bound.const ‖dtautB‖).mul_left (ticket_jac hc ht hu)))
    filter_upwards [ht, hu, hw'] with i h hu hw using
      span_cost (h.lives.sub hu) (h.lives.sub hw)

include hk

lemma ticket_meter {u : Hy ℝ} (hu : Ev (u ∈ uIcc (r l).1 t)) :
    JetAt b k 1 (meter g) (endpoint g r (l, u)) := by
  let q : Hy Phase := (endpoint g r (l, u)).2
  have hp : Ev (0 < ‖q.2‖) := by
    filter_upwards [ht, hu] with i h hu using norm_pos_iff.mpr (h.lives.sub hu).finish.2
  refine meter_jet hp (Budget.Bound.trans (.of_le (hp.mono le_of_lt) ?_) hc)
    (Budget.Bound.trans (.of_le (hp.mono fun h => inv_nonneg.mpr h.le) ?_) hc)
    ((paid hc ?_).of_le hk)
  · filter_upwards [ht, hu] with i h hu using (h.fee u hu).freq
  · filter_upwards [ht, hu] with i h hu using (h.fee u hu).inverse
  filter_upwards [ht, hu, hp] with i h hu hp
  simpa only [event, tx_zero, sp_tx] using! h.kit u hu (‖q.2‖⁻¹ • q.2)
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])

lemma ticket_flow (hk' : 1 ≤ k) :
    JetAt b k 1 (inputs (ray g)) ((r l).1, (r l).2, t) := by
  have h : JetAt b k 1 (fun y => inputs (ray g) y - (r l).2) ((r l).1, (r l).2, t) :=
    (ticket_leg hc ht).jet hk' fun _ hu => (ticket_meter hc ht hk hu).fst
  simpa only [dropTime, sub_add_cancel] using h.add (.const (ticket_entry hc ht hk).snd.val)

lemma ticket_phase (hk' : 1 ≤ k) :
    JetAt b k 1 (fun z => (endpoint g r z).2) (l, t) := by
  have hvar := jet_var (b := b) (k := k) (x := (l, t))
  have hent := JetAt.comp_centered (f := Prod.fst) (ticket_entry hc ht hk)
    hvar.fst (.const _)
  let f : Hy (Label × ℝ → ℝ × Phase × ℝ) := fun z => ((r z.1).1, (r z.1).2, z.2)
  refine JetAt.comp_centered (f := f) (ticket_flow hc ht hk hk') ?_ (.const _)
  refine JetAt.prodMk ?_ ((jet_center hent.snd).prodMk hvar.snd)
  simpa only [dropTime, sub_sub_sub_cancel_right] using jet_center hent.fst

lemma ticket_end_meter (hk' : 1 ≤ k) :
    JetAt b k 1 (fun z => meter g (endpoint g r z)) (l, t) :=
  JetAt.comp_centered (f := endpoint g r)
    (ticket_meter hc ht hk (.of_forall right_mem_uIcc))
    ((jet_var (x := (l, t))).snd.prodMk (jet_center (ticket_phase hc ht hk hk'))) (.const _)

omit hk in
lemma ticket_time :
    JetAt b k 1 (fun z => z.2 - a) (l, t) :=
  jet_full
    (by simpa only [sub_sub_sub_cancel_right] using! (jet_var (x := (l, t))).snd)
    (ticket_age hc ht).abs

lemma ticket_arrival (hk' : 1 ≤ k) :
    JetAt b k 1 (fun z => arrive g r z - (tx a 0, 0)) (l, t) := by
  have h := ticket_phase hc ht hk hk'
  have h1 := ((ticket_time hc ht).prodMk h.fst).map (txCLE 3).toContinuousLinearMap
  refine (h1.prodMk h.snd).congr ?_
  refine .of_forall (.of_forall fun z => ?_)
  change (tx _ _ - tx a 0, _ - 0) = _
  rw [← tx_sub, sub_zero, sub_zero]
  rfl

end

lemma jet_exp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → ℝ)} {x : Hy E} {b : Budget} {k : ℕ} (h : JetAt b k 1 f x) :
    JetAt b k (Real.exp (f x)) (fun y => Real.exp (f y)) x := by
  have h0 : JetAt b k 1 Real.exp (f x - f x) := by
    simp only [sub_self]
    exact .of_near Real.contDiff_exp.contDiffAt tendsto_const_nhds
  simpa only [mul_one, smul_eq_mul, ← Real.exp_add, add_sub_cancel] using
    ((jet_center h).comp_left h0 (.const _)).const_smul
      (show Real.exp (f x) ≲[b] Real.exp (f x) from .rfl)

/-! ### Universal polynomial price for sending -/

def sends (g : Met) (r : Label → ℝ × Phase) (s : Label → ℝ)
    (z : Label × ℝ) :=
  Signal.send g (s z.1) (arrive g r z)

lemma ticket_sends {b : Budget} {k : ℕ} (hk : 1 ≤ k)
    {g : Hy Met} {r : Hy (Label → ℝ × Phase)} {s : Hy (Label → ℝ)}
    {C t : Hy ℝ} {l : Hy Label} (hc : C ≲[b] 1)
    (ht : Ev (Ticket k C g 0 r l t))
    (hs : Ev (Billed k C s l)) (he : Ev (s l ≤ t)) :
    JetAt b k 1 (sends g r s) (l, t) := by
  have hj := JetAt.comp_centered (f := Prod.fst) (x := (l, t)) (paid hc hs)
    jet_var.fst (.const _)
  have ht' : JetAt b k 1 Prod.snd (l, t) := by
    simpa only [sub_zero] using ticket_time (k := k) hc ht
  have hexp : JetAt b k 1 (fun z => Real.exp (2 * (s z.1 - z.2))) (l, t) :=
    (jet_exp (jet_csmul (hj.sub ht') (.const 2))).mono
      (.of_le (.of_forall (Real.exp_pos _).le)
        (he.mono fun h => Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h))))
  have hraw := (ticket_end_meter hc ht (.of_forall le_rfl) hk).snd.fst.snd
  refine JetAt.congr ?_ (.of_forall (.of_forall fun z => send_eq g (s z.1) z.2 _))
  simpa only [mul_one] using! hexp.smul hraw (.const _)

/-- Polynomial losses. To see universality, we can test on hyper-families
paying in the polynomial budget in C. An exponent larger than all standard
reals certainly works for those, thus the (standard) statement must hold. -/
theorem universal_cost (k : ℕ) (hk : 1 ≤ k) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (g : Met) (r : Label → ℝ × Phase) (s : Label → ℝ) (l : Label) (t C : ℝ),
      2 ≤ C → Ticket k C g 0 r l t → Billed k C s l → s l ≤ t →
      Billed k (C ^ d) (arrive g r) (l, t) ∧ Billed k (C ^ d) (sends g r s) (l, t) := by
  let d : Hy ℝ := ↑(fresh 0)
  have hd : Huge 0 d := huge_fresh
  refine ev_const.mp (ev_exists.mpr ⟨d, ev_and.mpr ⟨hd.pos, ?_⟩⟩)
  simp only [ev_forall, ev_imp]
  intro g r s l t C hC ht hs he
  let b := Budget.poly 0 C
  have hc : C ≲[b] 1 := b.bound_one.mpr
    ⟨1, .const _, hC.mono fun h => by
      rw [abs_of_nonneg (by linarith only [h]), Real.rpow_one, max_eq_right h]⟩
  have h1 := ticket_sends hk hc ht hs he
  have h2 : JetAt b k 1 (arrive g r) (l, t) := by
    simpa [show ((0, 0) : Sky) = 0 from rfl] using ticket_arrival hc ht (.of_forall le_rfl) hk
  obtain ⟨q, hq, h⟩ := b.bound_one.mp (h2.bound.max h1.bound)
  filter_upwards [hC, h1.cd, h2.cd, h, hd q hq] with i hC a b h hq
  rw [max_eq_right hC] at h
  have j := ((le_abs_self _).trans h).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hC]) hq.le)
  exact ⟨⟨b, (max_le_iff.mp j).1⟩, ⟨a, (max_le_iff.mp j).2⟩⟩

/-! ### Meter supply in periodic families -/

lemma near_huge {C x : Hy ℝ} {x₀ : ℝ} (hc : Huge 0 C) (hx : Near (𝓝 x₀) x) :
    Ev (x ≤ C) := by
  filter_upwards [hc _ (.const (x₀ + 1)), hx.ev (ge_mem_nhds (lt_add_one _))] with
    i h k using k.trans h.le

lemma bill_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Hy ℝ} {j : ℕ} {f : Hy (E → F)} {f₀ : E → F} {x : Hy E} {x₀ : E}
    (hc : Huge 0 C) (h : NearJet j f f₀ x x₀) : Ev (Billed j C f x) := by
  filter_upwards [h.cd, near_huge hc h.jnorm] with i h k using ⟨h, k⟩

/-- A compact part of the sliced matrices. -/
def shelf (C : ℝ) : Set (Mat 4 4) :=
  Metric.closedBall 0 C ∩ {G | G.IsSymm} ∩
    ⋂ M : Mat 4 4, ⋂ (_ : M.IsSymm ∧ ¬ Sliced M), {G | 1 ≤ C * dist M G}

lemma shelf_compact (C : ℝ) : IsCompact (shelf C) :=
  ((isCompact_closedBall _ _).inter_right isClosed_isSymm).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop))

lemma shelf_sliced (C : ℝ) : shelf C ⊆ {G | Sliced G} := by
  intro G h
  by_contra hs
  have h' := mem_iInter₂.mp h.2 G ⟨h.1.2, hs⟩
  norm_num at h'

lemma shelf_mono : Monotone shelf := by
  intro _ _ h _ hx
  refine ⟨⟨Metric.closedBall_subset_closedBall h hx.1.1, hx.1.2⟩,
    mem_iInter₂.mpr fun M hM => ?_⟩
  exact le_trans (mem_iInter₂.mp hx.2 M hM)
    (mul_le_mul_of_nonneg_right h dist_nonneg)

lemma shelf_near {C : Hy ℝ} (hc : Huge 0 C) {G : Hy (Mat 4 4)} {G₀ : Mat 4 4}
    (h : Near (𝓝 G₀) G) (hs : Ev G.IsSymm) (h₀ : Sliced G₀) : Ev (G ∈ shelf C) := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_sliced G₀ (fun _ => h₀)
  filter_upwards [h.ev (Metric.ball_mem_nhds _ (half_pos hr)), hs, hc.pos,
    hc _ (.const (1 / (r / 2))), near_huge hc h.norm] with i h hs hc hc' hn
  refine ⟨⟨by simpa using hn, hs⟩, mem_iInter₂.mpr fun M hM => ?_⟩
  show (1 : ℝ) ≤ _
  refine ((div_lt_iff₀ (half_pos hr)).mp hc').le.trans
    (mul_le_mul_of_nonneg_left ?_ hc.le)
  by_contra! hd
  apply hM.2
  refine hb (Metric.mem_ball.mpr ?_) hM.1
  simpa using (dist_triangle M G G₀).trans_lt (add_lt_add hd h)

def Stock (j : ℕ) (C : ℝ) (g : Met) (x : V 4) : Prop :=
  Billed j C g x ∧ g x ∈ shelf C ∧ Kit j C g x

lemma Stock.shift {j : ℕ} {C : ℝ} {g : Met} {x : V 4} (a : ℝ)
    (h : Stock j C g (x + tx a 0)) : Stock j C (Bichar.shift a g) x :=
  ⟨h.1.translate, h.2.1, Kit.shift a h.2.2⟩

lemma stock_near {C : Hy ℝ} (hc : Huge 0 C)
    {g : Hy Met} {g₀ : Met} {x : Hy (V 4)} {x₀ : V 4}
    {j : ℕ} (hx : Near (𝓝 x₀) x)
    (h : TendsCAt (j + 1) uf @g g₀ x₀)
    (hs : Ev (g x).IsSymm) (h₀ : Sliced (g₀ x₀)) : Ev (Stock j C g x) := by
  have hj := (h.of_le (le_self_add ..)).nearJet hx
  refine (bill_near hc hj).and ((shelf_near hc hj.near hs h₀).and ?_)
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  obtain ⟨p₀, hp₀, hp'⟩ := (isCompact_sphere 0 1).exists_near (x := p)
    (by simpa [Metric.mem_sphere] using hp)
  have hn : p₀ ≠ 0 := by rintro rfl; norm_num [Metric.mem_sphere] at hp₀
  refine bill_near hc ((tends_meter (g := g₀) (q := (x₀ 0, sp x₀, p₀)) ?_ ?_ hn).nearJet ?_)
  · simpa using h
  · simpa using h₀
  · exact (hx.apply 0).prodMk ((hx.map continuous_sp.continuousAt).prodMk hp')

lemma stock_periodic {C : Hy ℝ} (hc : Huge 0 C) {P R : ℝ} (hp : 0 < P)
    {g : Hy Met} {g₀ : Met} {j : ℕ}
    (he : Ev (∀ z : ℤ, shift (z • P) g = g))
    (h : ∀ x : V 4, rad (sp x) ≤ R → TendsCAt (j + 1) uf @g g₀ x)
    (hs : Ev (∀ x : V 4, rad (sp x) ≤ R → (g x).IsSymm))
    (h₀ : ∀ x : V 4, rad (sp x) ≤ R → Sliced (g₀ x)) :
    Ev (∀ x : V 4, rad (sp x) ≤ R → Stock j C g x) := by
  have hb : Ev (∀ t v, t ∈ Icc 0 P → rad v ≤ R → Stock j C g (tx t v)) := by
    simp only [ev_forall, ev_imp]
    intro t v ht hv
    obtain ⟨t₀, -, ht'⟩ := isCompact_Icc.exists_near ht
    obtain ⟨v₀, hv₀, hv'⟩ := (isCompact_rad_le R).exists_near hv
    have h₁ : rad (sp (tx t₀ v₀)) ≤ R := by rw [sp_tx]; exact hv₀
    refine stock_near hc ?_ (h _ h₁) ?_ (h₀ _ h₁)
    · exact (ht'.prodMk hv').map (txCLE 3).continuous.continuousAt
    · filter_upwards [hs, hv] with i hs hv using hs _ (by rwa [sp_tx])
  filter_upwards [he, hb] with i he hb
  intro x hx
  obtain ⟨z, hz⟩ := (existsUnique_add_zsmul_mem_Ico hp (x 0) 0).exists
  rw [zero_add] at hz
  rw [← he z]
  refine Stock.shift _ ?_
  rw [← tx_sp x, ← tx_add, add_zero]
  exact hb _ _ (Ico_subset_Icc_self hz) hx

end Shooting.Toll
end

/-!
## Weather

Internal estimates for a layout, used in proving `WarrantyAPI`. This is
the bridge between estimates near one fixed layout and estimates in the
laser experiment.

* `Weather.Map` is the estimate, here for smooth good geometry. Small
  errors in the tiles; and prices for metric and rays. In particular
  `Wind` asks for a travel ticket (see `Toll`) and a lower bound on
  the vertical differential. Prices use one standard finite order in
  the proof that will issue the warranty. `Weather.rider` uses an
  existential on the price, to be monotone.
* We also go through the reading of the warranty for travel, when
  we have all standard orders (`Deck`). `Post` estimates around the
  tile, `Stop` estimates in ray coordinates, `Landing` estimates in
  event coordinates by local inversion. Flux weighted by the square
  of the age exponential is a unit.
* `Deck.rig` packages all of this (up to a local zoom step elsewhere).
-/

namespace Way

open _root_.Set _root_.Filter Stab.Port Stab.Laser Stab.Laser.Ray Stab.Laser.Polar.Reef EAlg Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Shooting.Toll

namespace Weather
open scoped Ultra.Grow Ultra.JGrow

/-- Smallness for the tile and cone errors. -/
def dust (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹

structure Dust {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (f : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ ∞ f x
  cost : jnorm j f x ≤ dust j

structure Clear (W : Way) (j : ℕ) (i : UnitID) : Prop where
  narrow : W.w i ≤ dust j
  metric {X} : ‖X‖ < 1 →
    Dust j (fun Y => (W.w i)⁻¹ • (W.zoomG i Y - eta 4)) X
  chart {z} : ‖z‖ ≤ 0.6 →
    Dust j (fun y => W.zoom i (W.chart i y) - W.turn i *ᵥ y) z
  loc {X} : ‖X‖ ≤ 0.5 →
    Dust j (fun Y => W.loc i (W.blow i Y) - (W.turn i)ᵀ *ᵥ Y) X
  stamp {t} : |t| ≤ 0.6 → Dust j (fun s => W.zoomTime i (W.stamp i s) - s) t
  phase {q} : q ∈ circle → Dust j (W.zoomModel i).fan.phaseRem q

def entry (W : Way) (b : Bool) (i : UnitID) (l : Label) :=
  (W.start b i l, (W.sky b i l (W.start b i l)).phase)

def vertical (C : ℝ) (f : V 4 → V 4) (y : V 4) : Prop :=
  ∀ v : V 4, v 0 = 0 → (Label.unpack v).1 = 0 →
    ‖v‖ ≤ C * ‖fderiv ℝ f y v‖

/-- Permit exponential costs for travel, with a rate that will be tiny.
Use a high fixed factor since we do not need a sharp rate. -/
def cost (C ξ s t : ℝ) : ℝ :=
  C * Real.exp (100 * ξ * (|s| + |t|)) + |t|

structure Wind (W : Way) (j : ℕ) (D : ℝ)
    (b : Bool) (i : UnitID) (l : Label) (t : ℝ) : Prop where
  ticket : Ticket j D (W.met b) (Cyl.shift i.slot) (entry W b i) l t
  germ : (fun z : Label × ℝ => W.sky b i z.1 z.2) =ᶠ[𝓝 (l, t)]
    arrive (W.met b) (entry W b i)
  contact (v) :
    (orientation b i • Sky.cov (W.met b) (W.sky b i l t)) ⬝ᵥ
      fderiv ℝ (W.map b i) (l.pack t) v = (Label.unpack v).1
  wide : W.Far b i t → vertical D (W.map b i) (l.pack t)

/-- Finite order estimates on all packets at once, with a rate. -/
structure Map (W : Way) (j : ℕ) (C ξ : ℝ) : Prop where
  rate : 0 < ξ
  two : 2 ≤ C
  ticks : W.ticks ≤ C
  count : ({i | W.has i ∧ i.Home W.ticks} : Set UnitID).ncard ≤ C
  width {i} : W.has i → (W.w i)⁻¹ ≤ C
  clear {i} : W.has i → Clear W j i
  covers {i} : W.has i → W.Covers i C
  stock (b) {x} : rad (sp x) ≤ 0.14 → Stock j C (W.met b) x
  reach (b) {i l r} : W.has i → l ∈ W.labels i → r ∈ sleeve →
    Billed j C (fun p : Label × ℝ => i.age (W.reach b i p.1 p.2)) (l, r)
  wind (b) {i l t} : W.has i → l ∈ W.labels i → W.start b i l ≤ t →
    Wind W j (cost C ξ (i.age (W.start b i l)) (i.age t)) b i l t

/-- Rider for the contract in the warranty. -/
def rider (C ξ : ℝ) (j : ℕ) (W : Way) : Prop :=
  Cyl.IsCd ∞ W.g → ∃ D, D ≤ C ∧ Map W j D ξ

/-! ### Reading before the last scale -/

open Stab.Laser.Polar (TameAt)

abbrev tier := Budget.level 1

structure Deck (W : Hy Way) (j : Hy ℕ) (C ξ : Hy ℝ) : Prop where
  high : Huge 0 ↑j
  good : Ev W.Good
  budget : C ≲[tier] 1
  map : Ev (Map W j C ξ)

lemma nat_le_inf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

lemma tier_limit {C : Hy ℝ} (hc : C ≲[tier] 1) :
    ∃ L : Hy ℝ, Std 1 L ∧ Ev (|C| ≤ L) :=
  Budget.ok_level_iff.mp (tier.bound_one.mp hc)

lemma shelf_price {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Mat 4 4 → F} {C : Hy ℝ} (hc : C ≲[tier] 1)
    {G : Hy (Mat 4 4)} (hm : Ev (G ∈ shelf C))
    (hf : ∀ M, Sliced M → ContDiffAt ℝ ∞ f M) : TameAt tier f G := by
  refine ⟨fun k => ?_, fun _ => hm.mono fun h => hf _ (shelf_sliced _ h)⟩
  have a (d : ℝ) := (shelf_compact d).exists_bound_of_continuousOn
    (f := jnorm k f)
    (fun _ h =>
      ((hf _ (shelf_sliced _ h)).of_le (nat_le_inf k)).continuousAt_jnorm.continuousWithinAt)
  choose B hB using a
  obtain ⟨L, hL, hL'⟩ := tier_limit hc
  refine .of_bound (hL.map B).level_bound ?_
  filter_upwards [hm, hL'] with i hm hL'
  exact ⟨(hf _ (shelf_sliced _ hm)).of_le (nat_le_inf k),
    (le_abs_self _).trans (hB L _ (shelf_mono ((le_abs_self _).trans hL') hm))⟩

lemma shelf_order {f : Mat 4 4 → ℝ} {C : Hy ℝ} (hc : C ≲[tier] 1)
    {G : Hy (Mat 4 4)} (hm : Ev (G ∈ shelf C))
    (hf : ∀ M, Sliced M → ContDiffAt ℝ ∞ f M)
    (hn : ∀ M, Sliced M → f M ≠ 0) : f G ≐[tier] 1 := by
  have hf₁ := (shelf_price hc hm hf).val
  have hf₂ := (shelf_price hc hm (f := fun M => (f M)⁻¹)
    (fun M h => (hf M h).inv (hn M h))).val
  have hf₃ : Ev (f G ≠ 0) := hm.mono fun h => hn _ (shelf_sliced _ h)
  ugrow [hf₁, hf₂, hf₃]

namespace Deck

variable {W : Hy Way} {j : Hy ℕ} {C ξ : Hy ℝ}
  (d : Deck W j C ξ)

include d

lemma order (k : ℕ) : Ev (k ≤ j) := (d.high _ (.const (k : ℝ))).mono
  (fun h => Nat.cast_le (α := ℝ) |>.mp h.le)

lemma paid {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {x : Hy E} (h : Ev (Billed j C f x))
    (hs : Ev (ContDiffAt ℝ ∞ f x)) : TameAt tier f x :=
  ⟨fun k => (Shooting.Toll.paid d.budget h).of_le (d.order k), fun _ => hs⟩

lemma ticks : Std 1 W.ticks :=
  Budget.natCast_level_iff.mp <| Budget.Bound.trans
    (.of_le (.of_forall (Nat.cast_nonneg _)) (d.map.mono Map.ticks)) d.budget

lemma count : Std 1 ({i | W.has i ∧ i.Home W.ticks} : Set UnitID).ncard :=
  Budget.natCast_level_iff.mp <| Budget.Bound.trans
    (.of_le (.of_forall (Nat.cast_nonneg _)) (d.map.mono Map.count)) d.budget

lemma cabinet : ∃ S : Hy (Set (Mat 4 4)), Std 1 S ∧
    Ev (IsCompact S ∧ S ⊆ {G | Sliced G} ∧ ∀ b x, rad (sp x) ≤ 0.14 → W.met b x ∈ S) := by
  obtain ⟨L, hL, hL'⟩ := tier_limit d.budget
  refine ⟨shelf L, hL.map shelf, ?_⟩
  filter_upwards [d.map, hL'] with i h hL'
  exact ⟨shelf_compact _, shelf_sliced _, fun b _ hx =>
    shelf_mono ((le_abs_self _).trans hL') (h.stock b hx).2.1⟩

lemma metric (b : Hy Bool) {x : Hy (V 4)} (hx : Ev (rad (sp x) ≤ 0.14)) :
    MetFare W b x := by
  have s := (d.map.and hx).mono (q := Stock j C (W.met b) x) fun h => h.1.stock b h.2
  have hp := d.paid (s.mono fun h => h.1)
    (d.good.mono fun h => (h.met_cd b).contDiffAt)
  have hm : Ev (W.met b x ∈ shelf C) := s.mono fun h => h.2.1
  have vol (M) (h : Sliced M) : ContDiffAt ℝ ∞ (fun G : Mat 4 4 => Real.sqrt |G.det|) M :=
    (cd_abs contDiffAt_id.matrix_det h.det_ne).sqrt (abs_pos.mpr h.det_ne).ne'
  exact {
    met := hp
    base := hp.comp_left (shelf_price d.budget hm (fun _ h =>
      Reduced.encode_cd contDiffAt_id (Reduced.sliced_entry h).ne'))
    inv := hp.comp_left (shelf_price d.budget hm (fun _ h => contDiffAt_id.matrix_inv h.det_ne))
    vol := hp.comp_left (shelf_price d.budget hm vol)
    vol_order := shelf_order d.budget hm vol
      (fun _ h => (Real.sqrt_pos.mpr (abs_pos.mpr h.det_ne)).ne')
    det := shelf_order d.budget hm (fun _ _ => contDiffAt_id.matrix_det) (fun _ h => h.det_ne)
    lapse := shelf_order d.budget hm
      (fun _ h => (contDiffAt_id.matrix_inv h.det_ne).matrix_elem 0 0) (fun _ h => h.inv_neg.ne)
    one := shelf_order d.budget hm (fun _ _ => contDiffAt_id.matrix_elem 1 1)
      (fun _ h => (Reduced.sliced_entry h).ne')
  }

omit d in
lemma dust_pos (j : ℕ) : 0 < dust j := by unfold dust; positivity

lemma dust_tiny : dust j ≺ 1 := by
  unfold dust
  ugrow [d.high.pos, d.high.one_strict.strict]

lemma dusty {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {x : Hy E} (h : Ev (Dust j f x)) :
    SmoothJetAt .base (dust j) f x :=
  ⟨fun k => JetAt.of_le (JetAt.of_bound .rfl
    (h.mono fun h => ⟨h.cd.of_le (nat_le_inf _), h.cost⟩)) (d.order k),
    fun _ => h.mono Dust.cd⟩

end Deck

structure Post (W : Hy Way) (j : Hy ℕ) (C ξ : Hy ℝ) (i : Hy UnitID) : Prop
    extends Deck W j C ξ where
  has : Ev (W.has i)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Budget}

lemma tame_var {x : Hy E} : TameAt B (fun y => y - x) x :=
  ⟨fun _ => jet_var, fun _ => .of_forall (contDiffAt_id.sub contDiffAt_const)⟩

lemma tame_offset {x o : Hy E} (hx : ‖x - o‖ ≲[B] 1) : TameAt B (fun y => y - o) x := by
  simpa only [sub_add_sub_cancel] using
    (tame_var (x := x)).add (.const hx)

lemma tame_mv {A : Hy (E → Mat 4 4)} {v : Hy (E → V 4)} {x : Hy E}
    (ha : TameAt B A x) (hv : TameAt B v x) :
    TameAt B (fun y => A y *ᵥ v y) x := by
  simpa only [one_mul] using! ha.bilinear mulVecB hv

lemma tame_inc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Hy (E → F)} {x : Hy E} {A : Hy ℝ}
    (hf : SmoothJetAt B A (fun y => f y - g y) x)
    (hg : TameAt B g x) (h : A ≲[B] 1) : TameAt B f x := by
  simpa only [sub_add_cancel] using (hf.mono h).add hg

end
namespace Post

variable {W : Hy Way} {j : Hy ℕ} {C ξ : Hy ℝ} {i : Hy UnitID}
  (p : Post W j C ξ i)

include p

lemma clear : Ev (Clear W j i) :=
  (p.map.and p.has).mono fun h => h.1.clear h.2

lemma w_pos : Ev (0 < W.w i) :=
  (p.good.and p.has).mono fun h => h.1.w_pos h.2

lemma narrow : W.w i ≺ 1 := by
  ugrow [p.clear.mono Clear.narrow, p.dust_tiny, p.w_pos]

lemma w : W.w i ≐[tier] 1 := by
  have h : Ev ((W.w i)⁻¹ ≤ C) := (p.map.and p.has).mono fun h => h.1.width h.2
  ugrow [p.narrow, p.w_pos, h, p.budget]

lemma ζ : W.ζ i ≐[tier] 1 := by unfold Way.ζ; ugrow [p.w]

lemma whitened {X : Hy (V 4)} (hx : Ev (‖X‖ < 1)) :
    SmoothJetAt .base (dust j)
      (fun Y => (W.w i)⁻¹ • (W.zoomG i Y - eta 4)) X :=
  p.dusty ((p.clear.and hx).mono fun h => h.1.metric h.2)

lemma fine : Fine W i (dust j) where
  metric {X} hx := by
    have hw : ‖W.w i‖ ≲[.base] 1 := Budget.of_bound _ p.narrow.bound.abs
    refine ((JAt.const hw).smul (p.whitened hx)).mono ?_ |>.congr ?_
    · simp only [one_mul]; exact .rfl
    · exact p.w_pos.mono fun hw => .of_forall fun _ => (smul_inv_smul₀ hw.ne' _).symm
  chart hx := p.dusty ((p.clear.and hx).mono fun h => h.1.chart h.2)
  loc hx := p.dusty ((p.clear.and hx).mono fun h => h.1.loc h.2)
  stamp hx := p.dusty ((p.clear.and hx).mono fun h => h.1.stamp h.2)
  phaseRem _ {_} hx := p.dusty ((p.clear.and hx).mono fun h => h.1.phase h.2)

lemma flat (k : ℕ) (X : V 4) (h : ‖X‖ < 1) :
    TendsCAt k uf (fun _ Y => (W.w i)⁻¹ • (W.zoomG i Y - eta 4)) 0 X := by
  refine .of_nearJet fun Y hy => ?_
  have q := (p.whitened (hy.norm.ev (gt_mem_nhds h))).jet k
  refine NearJet.of_jnorm hy q.cd (near_zero_iff.mpr ?_)
  ugrow [q.bound, p.dust_tiny]

lemma zoomG {X : Hy (V 4)} (hx : Ev (‖X‖ < 1)) :
    TameAt .base (W.zoomG i) X := by
  have h := (p.fine.metric hx).mono (Budget.of_bound _ p.dust_tiny.bound)
  simpa only [sub_add_cancel] using h.add (.const (.const ‖eta 4‖))

lemma zoomBase {X : Hy (V 4)} (hx : Ev (‖X‖ < 1)) :
    TameAt .base (W.zoomBase i) X := by
  have a : Near (𝓝 (eta 4)) (W.zoomG i X) := by
    rw [near_nhds_iff]
    simp only [dist_eq_norm]
    ugrow [(p.fine.metric hx).val, p.dust_tiny]
  refine (p.zoomG hx).comp_left (g := Reduced.encode) (.of_near ?_ a)
  have c : ContinuousAt (fun M : Mat 4 4 => M 1 1) (eta 4) :=
    ((contDiffAt_id (n := 1)).matrix_elem 1 1).continuousAt
  exact (c.eventually_ne (Reduced.sliced_entry (sliced_eta 4)).ne').mono
    fun _ h => Reduced.encode_cd contDiffAt_id h

lemma center : Ev (rad (sp (W.event i)) < 0.10) :=
  (p.good.and p.has).mono fun h => h.1.near h.2 _ (by simp)

lemma shelf_center : Ev (W.met i.origin (W.event i) ∈ shelf C) :=
  (p.map.and p.center).mono fun h => (h.1.stock _ (h.2.le.trans (by norm_num))).2.1

lemma basis : ‖W.basis i‖ ≲[tier] 1 :=
  (shelf_price p.budget p.shelf_center (fun _ => Mesh.basisMatrix_cd)).val

lemma basis_inv : ‖(W.basis i)⁻¹‖ ≲[tier] 1 :=
  (shelf_price p.budget p.shelf_center (fun _ h =>
    (Mesh.basisMatrix_cd h).matrix_inv (Mesh.basisMatrix_det h))).val

lemma basis_det : (W.basis i).det ≐[tier] 1 :=
  shelf_order (f := fun M => (basisMatrix M).det) p.budget p.shelf_center
    (fun _ h => (Mesh.basisMatrix_cd h).matrix_det)
    (fun _ => Mesh.basisMatrix_det)

lemma span : W.span i ≐[tier] 1 := by
  have h : W.basis i 0 0 ≐[tier] 1 := shelf_order p.budget p.shelf_center
    (fun _ h => (Mesh.basisMatrix_cd h).matrix_elem 0 0)
    (fun _ h => (Mesh.basisMatrix_pos h).ne')
  unfold Way.span
  ugrow [p.ζ, h]

lemma turn : ‖W.turn i‖ ≲ 1 := by
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [p.good, p.has] with _ h hi
  refine (Matrix.norm_le_iff zero_le_one).mpr fun a b => ?_
  have eq : ∑ j, W.turn i j b * W.turn i j b = 1 := by
    change ((W.turn i)ᵀ * W.turn i) b b = 1
    rw [h.turn_orth hi, Matrix.one_apply_eq]
  have hsq : W.turn i a b * W.turn i a b ≤ 1 :=
    eq ▸ Finset.single_le_sum (fun j _ => mul_self_nonneg (W.turn i j b))
      (Finset.mem_univ a)
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq (by simpa [sq] using hsq) zero_le_one

lemma blow {X : Hy (V 4)} (h : ‖X‖ ≲[tier] 1) :
    TameAt tier (fun Y => W.blow i Y - W.event i) X := by
  have a := tame_mv (.const p.basis) (.id h)
  unfold Way.blow
  simp only [add_sub_cancel_left]
  jgrow [a, p.ζ]

lemma zoom {x : Hy (V 4)} (hx : ‖x - W.event i‖ ≲[tier] 1) :
    TameAt tier (W.zoom i) x := by
  have a := tame_mv (.const p.basis_inv) (tame_offset hx)
  unfold Way.zoom
  jgrow [a, p.ζ]

lemma event_time : i.age (W.time i) ≲ 1 := by
  have h := (p.good.and p.has).mono (q := i.age (W.time i) ∈ Ioo 0.11 (Real.log 2 - 0.11))
    (fun h => h.1.time_in_slot h.2)
  exact (.of_le (h.mono fun h => (by norm_num : (0 : ℝ) ≤ 0.11).trans h.1.le)
    (h.mono fun h => h.2.le) : i.age (W.time i) ≲ Real.log 2 - 0.11).trans (.const _)

lemma zoomTime {t : Hy ℝ} (h : i.age t ≲[tier] 1) : TameAt tier (W.zoomTime i) t := by
  have h₁ : ‖t - W.time i‖ ≲[tier] 1 := by
    simpa only [UnitID.age, sub_sub_sub_cancel_right] using!
      (h.sub (Budget.of_bound _ p.event_time)).abs
  unfold Way.zoomTime
  jgrow [tame_offset h₁, p.span]

lemma chart {z : Hy (V 4)} (hz : Ev (‖z‖ ≤ 0.6)) :
    TameAt tier (fun y => W.chart i y - W.event i) z := by
  have hn : ‖z‖ ≲[.base] 1 := by ugrow [hz]
  have q := tame_inc (p.fine.chart hz)
    (tame_mv (.const (Budget.of_bound _ p.turn)) (.id hn))
    (Budget.of_bound _ p.dust_tiny.bound)
  have qt := q.mono_budget (Budget.base_le tier)
  refine (qt.comp_left (p.blow qt.val)).congr ?_
  exact (p.good.and p.has).mono fun h => .of_forall fun y => by simp only [h.1.blow_zoom h.2]

lemma loc {x : Hy (V 4)} (hx : Ev (‖W.zoom i x‖ ≤ 0.5)) :
    TameAt tier (W.loc i) x := by
  have hn : ‖W.zoom i x‖ ≲[.base] 1 := by ugrow [hx]
  have ht : ‖(W.turn i)ᵀ‖ ≲[.base] 1 := by
    simp only [Matrix.norm_transpose]
    exact Budget.of_bound _ p.turn
  have q := tame_inc (p.fine.loc hx) (tame_mv (.const ht) (.id hn))
    (Budget.of_bound _ p.dust_tiny.bound)
  have b := (p.blow (hn.mono (Budget.base_le tier))).val
  have hb : ‖x - W.event i‖ ≲[tier] 1 :=
    Budget.Bound.trans (.of_ev_eq ((p.good.and p.has).mono fun h => by
      rw [h.1.blow_zoom h.2])) b
  refine ((p.zoom hb).comp_left (q.mono_budget (Budget.base_le tier))).congr ?_
  exact (p.good.and p.has).mono fun h => .of_forall fun y => by simp only [h.1.blow_zoom h.2]

lemma stamp {s : Hy ℝ} (hs : Ev (|s| ≤ 0.6)) :
    TameAt tier (fun u => i.age (W.stamp i u)) s := by
  have hn : ‖s‖ ≲[.base] 1 := by ugrow [hs]
  have q := tame_inc (p.fine.stamp hs) (.id hn) (Budget.of_bound _ p.dust_tiny.bound)
  have h : TameAt tier
      (fun u => i.age (W.time i) + W.span i * W.zoomTime i (W.stamp i u)) s := by
    jgrow [p.event_time, p.span, q]
  refine h.congr ((p.good.and p.has).mono fun h => .of_forall fun y => ?_)
  simp only [UnitID.age, Way.zoomTime]
  rw [mul_div_cancel₀ _ (h.1.span_pos h.2).ne']
  abel

lemma size {l : Hy Label} (hl : ‖l‖ ≲[tier] 1) : TameAt tier (W.size i) l := by
  have i₂ : TameAt tier Prod.snd l := (JAt.id hl).snd
  have a : TameAt tier (fun y => y.2 ⬝ᵥ y.2) l := by
    simpa only [one_mul] using! i₂.bilinear dotProductB i₂
  have h : TameAt tier (fun y =>
      (y.1 / W.ζ i / tw) ^ 2 + (y.2 ⬝ᵥ y.2) / W.w i ^ 2) l := by
    jgrow [a, hl, p.ζ, tw_pos, p.w]
  exact h.congr (.of_forall (.of_forall fun y => by simp [Way.size, div_pow, rad_sq]))

lemma relabel {l : Hy Label} (hl : ‖l‖ ≲[tier] 1) : TameAt tier (W.relabel i) l := by
  unfold Way.relabel; jgrow [p.ζ, hl]

lemma zoomLabel {l : Hy Label} (hl : ‖l‖ ≲[tier] 1) : TameAt tier (W.zoomLabel i) l := by
  unfold Way.zoomLabel; jgrow [p.ζ, hl]

lemma label_time {l : Hy Label} (hl : Ev (l ∈ W.labels i)) :
    Ev (|l.1 / W.ζ i| ≤ 0.6) := by
  filter_upwards [p.good, p.has, hl] with _ h hi hl using
    (h.label_time hi hl).le.trans (by norm_num [tw, L])

lemma label_first {l : Hy Label} (hl : Ev (l ∈ W.labels i)) : l.1 ≲ 1 := by
  have h := p.label_time hl
  unfold Way.ζ at h
  ugrow [p.w_pos, p.narrow, h]

lemma label {l : Hy Label} (hl : Ev (l ∈ W.labels i)) : ‖l‖ ≲ 1 := by
  have h : Ev (‖l.2‖ ≤ 4 * W.w i) := by
    filter_upwards [p.good, p.has, hl] with _ g hi hl using
      (norm_le_rad _).trans (g.label_dir hi hl).le
  simp only [Prod.norm_def]
  refine Budget.bound_base.mp (.max (Budget.of_bound _ (p.label_first hl).abs) ?_)
  ugrow [h, p.narrow]

lemma clock {l : Hy Label} (hl : Ev (l ∈ W.labels i)) :
    TameAt tier (fun s => i.age (W.clock i s)) l.1 := by
  have f : TameAt tier (fun s => s / W.ζ i) l.1 := by jgrow [p.label_first hl, p.ζ]
  refine (f.comp_left (p.stamp (p.label_time hl))).congr ?_
  filter_upwards [p.good, p.has] with _ h hi
  exact .of_forall fun _ => by simp only [Way.stamp, mul_div_cancel₀ _ (h.ζ_pos hi).ne']

lemma reach (b : Hy Bool) {l : Hy Label} {r : Hy ℝ}
    (hl : Ev (l ∈ W.labels i)) (hr : Ev (r ∈ sleeve)) :
    TameAt tier (fun z => i.age (W.reach b i z.1 z.2)) (l, r) := by
  refine p.paid ?_ ?_
  · filter_upwards [p.map, p.has, hl, hr] with _ h hi hl hr using h.reach _ hi hl hr
  · filter_upwards [p.good, p.has, hl, hr] with _ h hi hl hr using
      (h.reach_cd b hi hl hr).sub contDiffAt_const

lemma reach_age (b : Hy Bool) {l : Hy Label} {r : Hy ℝ}
    (hl : Ev (l ∈ W.labels i)) (hr : Ev (r ∈ sleeve)) :
    i.age (W.reach b i l r) ≲[tier] 1 := by ugrow [(p.reach b hl hr).val]

lemma start (b : Hy Bool) {l : Hy Label} (hl : Ev (l ∈ W.labels i)) :
    TameAt tier (fun y => i.age (W.start b i y)) l :=
  ((JAt.id (Budget.of_bound _ (p.label hl))).prodMk
    (.const (.const ‖(0.138 : ℝ)‖))).comp_left (p.reach b hl (.of_forall sleeve_top))

lemma start_age (b : Hy Bool) {l : Hy Label} (hl : Ev (l ∈ W.labels i)) :
    i.age (W.start b i l) ≲[tier] 1 := p.reach_age b hl (.of_forall sleeve_top)

lemma kick_age (b : Hy Bool) : i.age (W.kick b i) ≲[tier] 1 :=
  p.reach_age b (.of_forall (W.zero_label _))
    (.of_forall (sleeve_mem (by norm_num) (by norm_num)))

lemma covers {h : Hy ℝ} (hh : Huge 1 h) : Ev (W.Covers i h) := by
  obtain ⟨L, hL, hc⟩ := tier_limit p.budget
  filter_upwards [p.map, p.has, hc, hh L hL] with _ m hi hc hh using
    (m.covers hi).mono (((le_abs_self _).trans hc).trans hh.le)
end Post

/-! ### Passing from vertical to full non-degeneracy

The angular-plane inverse estimate is the expensive one. Time preservation
and preservation of the contact form handle the other two variables.
-/

structure Pin (f : V 4 → V 4) (y k : V 4) : Prop where
  time (v) : fderiv ℝ f y v 0 = v 0
  contact (v) : k ⬝ᵥ fderiv ℝ f y v = (Label.unpack v).1

namespace Pin

variable {f : V 4 → V 4} {y k : V 4} (p : Pin f y k)

include p

lemma inj (hv : ∀ v, v 0 = 0 → (Label.unpack v).1 = 0 → fderiv ℝ f y v = 0 → v = 0) :
    Function.Injective (fderiv ℝ f y) := by
  refine (injective_iff_map_eq_zero _).mpr fun v h =>
    hv v (by rw [← p.time v, h]; rfl) (by rw [← p.contact, h, dotProduct_zero]) h

lemma invertible {C : ℝ} (hv : vertical C f y) :
    (fderiv ℝ f y).IsInvertible := by
  have h : Function.Injective (fderiv ℝ f y) := by
    refine p.inj fun v h₁ h₂ h => ?_
    simpa [h] using hv v h₁ h₂
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp h)), rfl⟩

def base (k : V 4) : ℝ := 1 + ‖dotProductB (n := Fin 4)‖ * ‖k‖

lemma lower {C : ℝ} (hc : 0 ≤ C) (hv : vertical C f y) (v : V 4) :
    ‖v‖ ≤ (C * (1 + ‖fderiv ℝ f y‖ * base k) + base k) * ‖fderiv ℝ f y v‖ := by
  let F := fderiv ℝ f y
  let z : V 4 := tx (v 0) (tx ((Label.unpack v).1) 0)
  have hz : ‖z‖ ≤ base k * ‖F v‖ := by
    unfold z base
    rw [norm_tx, norm_tx, norm_zero, ← p.time v, ← p.contact, add_mul, one_mul]
    exact max_le
      ((norm_le_pi_norm _ _).trans (le_add_of_nonneg_right (by positivity)))
      (max_le ((dotProductB.le_opNorm₂ k (F v)).trans
        (le_add_of_nonneg_left (norm_nonneg _))) (by positivity))
  have h₁ : (v - z) 0 = 0 := sub_self _
  have h₂ : (Label.unpack (v - z)).1 = 0 := sub_self _
  have h : ‖F (v - z)‖ ≤ ‖F v‖ + ‖F‖ * (base k * ‖F v‖) := by
    rw [map_sub]
    exact (norm_sub_le ..).trans (add_le_add le_rfl ((F.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))))
  refine (norm_le_norm_sub_add v z).trans ?_
  rw [add_mul, mul_assoc, add_mul, one_mul, mul_assoc]
  exact add_le_add ((hv _ h₁ h₂).trans (mul_le_mul_of_nonneg_left h hc)) hz

lemma norm_inverse {C : ℝ} (hc : 0 ≤ C) (hv : vertical C f y) :
    ‖(fderiv ℝ f y).inverse‖ ≤ C * (1 + ‖fderiv ℝ f y‖ * base k) + base k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold base; positivity) fun v => ?_
  simpa only [(p.invertible hv).self_apply_inverse] using
    p.lower hc hv ((fderiv ℝ f y).inverse v)

end Pin

lemma pin_unit {C : Hy ℝ} {k y : Hy (V 4)} {f : Hy (V 4 → V 4)} {B : Budget}
    (hp : Ev (Pin f y k)) (hv : Ev (vertical C f y)) (hn : Ev (0 ≤ C))
    (hc : C ≲[B] 1) (hk : ‖k‖ ≲[B] 1) (hf : ‖fderiv ℝ f y‖ ≲[B] 1) :
    UnitOn B (fderiv ℝ f y) where
  isInvertible := (hp.and hv).mono fun h => h.1.invertible h.2
  bound := by
    have h : Ev (‖(fderiv ℝ f y).inverse‖ ≤
        C * (1 + ‖fderiv ℝ f y‖ * Pin.base k) + Pin.base k) := by
      filter_upwards [hp, hv, hn] with _ hp hv hn using hp.norm_inverse hn hv
    have hb : Pin.base k ≲[B] 1 := Budget.Bound.rfl.add ((Budget.Bound.const _).mul_left hk)
    exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) h)
      ((hc.mul_left (.add .rfl (hf.mul_left hb))).add hb)

lemma tame_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Hy (E → ℝ)} {x : Hy E} {B : Budget}
    (hf : TameAt B f x) (hg : TameAt B g x) :
    TameAt B (fun y => f y * g y) x := by simpa only [one_mul] using hf.mul hg

lemma tame_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → Mat 4 4)} {x : Hy E} {B : Budget} (h : TameAt B f x) :
    TameAt B (fun y => (f y).det) x := by
  simp only [Matrix.det_apply']
  refine JAt.sum (f := fun σ y => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f y (σ i) i) fun σ _ =>
    tame_mul (.const (.const _)) ?_
  generalize (Finset.univ : Finset (Fin 4)) = s
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact .const (.const _)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact tame_mul (h.map (Matrix.entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap) ih

private lemma determinant_inverse {F : V 4 →L[ℝ] V 4} (hm : F.IsInvertible) :
    ((matCL 4 4).symm F).det * ((matCL 4 4).symm F.inverse).det = 1 := by
  rw [← Matrix.det_mul, ← Matrix.det_one (n := Fin 4)]
  have a (F : V 4 →L[ℝ] V 4) (v) : (matCL 4 4).symm F *ᵥ v = F v :=
    congrArg (fun L : V 4 →L[ℝ] V 4 => L v) ((matCL 4 4).apply_symm_apply F)
  congr 1
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, a, a, hm.self_apply_inverse, Matrix.one_mulVec]

lemma cl_det_upper {F : Hy (V 4 →L[ℝ] V 4)} {B : Budget} (h : ‖F‖ ≲[B] 1) :
    ((matCL 4 4).symm F).det ≲[B] 1 := by
  have a : TameAt B (fun _ : ℝ => F) 0 := .const h
  have c : TameAt B (fun _ : ℝ => (matCL 4 4).symm F) 0 :=
    a.map (matCL 4 4).symm.toContinuousLinearMap
  have b := (tame_det c).val
  exact Budget.Bound.trans (.of_abs_le (.of_forall (by simp))) b

lemma cl_det {F : Hy (V 4 →L[ℝ] V 4)} {B : Budget} (h : ‖F‖ ≲[B] 1) (u : UnitOn B F) :
    ((matCL 4 4).symm F).det ≐[B] 1 :=
  ⟨cl_det_upper h, Budget.Bound.trans
    (.of_ev_eq (u.isInvertible.mono fun hi => (determinant_inverse hi).symm))
    (Budget.Bound.rfl.mul_right (cl_det_upper u.bound))⟩

lemma tame_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : Hy (E → E)} {x : Hy E} {B : Budget}
    (hf : TameAt B (fun y => f y - f (g x)) (g x))
    (hu : UnitOn B (fderiv ℝ f (g x)))
    (hs : Ev (ContDiffAt ℝ ∞ g x)) (hi : Ev (∀ᶠ z in 𝓝 x, f (g z) = z)) :
    TameAt B (fun z => g z - g x) x := by
  let R : Hy (E × E → E) := fun p => f p.2 - p.1
  have hv := tame_var (B := B) (x := (x, g x))
  have h : TameAt B R (x, g x) := by
    refine ((hf.comp_centered (f := Prod.snd) hv.snd).sub hv.fst).congr ?_
    exact hi.mono fun h => .of_forall fun _ => by simp [R, h.self_of_nhds]
  refine ⟨fun k => ((h.jet (k + 1)).implicit (g := g) (by omega)
    (hu.congr ?_) (hs.mono fun h => h.continuousAt) ?_).of_le
      (.of_forall (Nat.le_succ k)), fun _ => hs.mono fun h => h.sub contDiffAt_const⟩
  · exact h.sm.mono fun h => ContinuousLinearMap.ext fun v =>
      Eq.symm (by simpa only [R, fderiv_sub_const] using!
        Bichar.prod_right (h.differentiableAt (by simp)) v)
  · exact hi.mono fun h => h.mono fun _ he => sub_eq_zero.mpr he

/-! ### Reading at a paid stop -/

lemma map_time {W : Way} {b i y} (h : DifferentiableAt ℝ (W.map b i) y)
    (v) : fderiv ℝ (W.map b i) y v 0 = v 0 := by
  have e : fderiv ℝ (fun y => W.map b i y 0) y = ContinuousLinearMap.proj 0 :=
    (hasFDerivAt_apply 0 y).fderiv
  rw [fderiv_apply h] at e
  exact congrArg (fun L : V 4 →L[ℝ] ℝ => L v) e

def charge (W : Way) (C ξ : ℝ) (b : Bool) (i : UnitID) (l : Label) (t : ℝ) :=
  cost C ξ (i.age (W.start b i l)) (i.age t)

structure Stop (W : Hy Way) (j : Hy ℕ) (C ξ : Hy ℝ) (B : Budget)
    (b : Hy Bool) (i : Hy UnitID) (l : Hy Label) (t : Hy ℝ) : Prop
    extends Post W j C ξ i where
  le : tier ≤ B
  small : Ev (l ∈ W.labels i)
  after : Ev (W.start b i l ≤ t)
  paidStop : charge W C ξ b i l t ≲[B] 1

namespace Stop

variable {W : Hy Way} {j : Hy ℕ} {C ξ : Hy ℝ} {B : Budget}
  {b : Hy Bool} {i : Hy UnitID} {l : Hy Label} {t : Hy ℝ}
  (s : Stop W j C ξ B b i l t)
include s

lemma wind : Ev (Wind W j (charge W C ξ b i l t) b i l t) := by
  filter_upwards [s.map, s.has, s.small, s.after] with _ m h hl ht using m.wind _ h hl ht

lemma age : i.age t ≲[B] 1 :=
  ticket_age s.paidStop (s.wind.mono Wind.ticket)

lemma arriving :
    TameAt B (fun z : Label × ℝ => W.sky b i z.1 z.2 -
      (tx (Cyl.shift i.slot) 0, 0)) (l, t) := by
  refine ⟨fun k => ?_, fun _ => ?_⟩
  · refine ((ticket_arrival s.paidStop (s.wind.mono Wind.ticket)
      (s.order (k + 1)) (by omega)).congr ?_).of_le (.of_forall (Nat.le_succ k))
    exact s.wind.mono fun h => h.germ.sub (.refl _ _)
  · filter_upwards [s.good, s.has, s.small, s.after] with _ g hi hl ht using
      (g.sky_cd hi (size_le hl) ht).sub contDiffAt_const

lemma offset : ‖W.event i - tx (Cyl.shift i.slot) 0‖ ≲[B] 1 := by
  suffices h : ‖sp (W.event i)‖ ≲[B] 1 by
    refine Budget.Bound.trans (.of_ev_eq ?_)
      ((Budget.of_bound B s.event_time.abs).max h)
    apply Ev.of_forall; intro
    conv_lhs =>
      rw [← tx_sp (W.event i), ← tx_sub, sub_zero, norm_tx]
    rfl
  exact Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (s.center.mono fun h => (norm_le_rad _).trans h.le))
    (.const _)

lemma sky : TameAt B (fun z : Label × ℝ => W.sky b i z.1 z.2 - (W.event i, 0)) (l, t) := by
  have h : ‖(W.event i, (0 : V 3)) - (tx (Cyl.shift i.slot) 0, 0)‖ ≲[B] 1 := by
    simpa [Prod.norm_def] using s.offset
  simpa only [sub_sub_sub_cancel_right] using s.arriving.sub (.const h)

lemma place : TameAt B (fun z : Label × ℝ => W.place b i z.1 z.2 - W.event i) (l, t) :=
  s.sky.fst.congr (.of_forall (.of_forall fun _ => by simp [sky_place]))

lemma space : TameAt B (fun z : Label × ℝ => sp (W.place b i z.1 z.2)) (l, t) := by
  refine (s.arriving.fst.map (spCLM 3)).congr ?_
  exact .of_forall (.of_forall fun z => by
    change sp (W.place b i z.1 z.2) = sp ((W.sky _ _ _ _).1 - tx (Cyl.shift i.slot) 0)
    simp [sky_place, sp_sub])

lemma coord : TameAt B (fun y => W.map b i y - W.event i) (l.pack t) := by
  let L := Shooting.unpackL.prod (ContinuousLinearMap.proj 0)
  have eq : Ev ((l, t) = L (l.pack t)) :=
    .of_forall (Prod.ext (Label.unpack_pack l t).symm rfl)
  refine (s.place.congr_point eq).comp_centered (f := L) ?_
  simpa only [map_sub] using (tame_var (x := l.pack t) (B := B)).map L

lemma deriv : TameAt B (fderiv ℝ (W.map b i)) (l.pack t) :=
  s.coord.fderiv.congr
    (.of_forall (.of_forall fun _ => by rw [fderiv_sub_const]))

lemma jac : TameAt B (jacmat (W.map b i)) (l.pack t) :=
  s.deriv.map (matCL 4 4).symm.toContinuousLinearMap

lemma probe :
    ‖Sky.cov (W.met b) (W.sky b i l t)‖ ≲[B] 1 ∧
    ‖(Bichar.aff (W.met b (W.sky b i l t).1) (W.sky b i l t).2)⁻¹‖ ≲[B] 1 := by
  have h := (ticket_meter s.paidStop (s.wind.mono Wind.ticket)
    (s.order 0) (.of_forall right_mem_uIcc)).snd
  refine ⟨Budget.Bound.trans (.of_ev_eq ?_) h.fst.fst.val,
    Budget.Bound.trans (.of_ev_eq ?_) h.snd.val⟩
  all_goals
    filter_upwards [s.wind] with _ w
    have he : W.sky b i l t = _ := w.germ.self_of_nhds
    rw [he]
    rfl

omit s in
lemma orientation_abs (b : Bool) (i : UnitID) : |orientation b i| = 1 := by
  unfold orientation
  split <;> simp

lemma unit (hf : Ev (W.Far b i t)) :
    UnitOn B (fderiv ℝ (W.map b i) (l.pack t)) := by
  let k : Hy (V 4) := orientation b i • Sky.cov (W.met b) (W.sky b i l t)
  refine pin_unit (k := k) ?_ ((s.wind.and hf).mono fun h => h.1.wide h.2)
    ?_ s.paidStop ?_ s.deriv.val
  · filter_upwards [s.wind, s.coord.sm] with _ w h
    refine ⟨map_time ?_, w.contact⟩
    simpa only [sub_add_cancel] using (h.differentiableAt (by simp)).add_const (W.event i)
  · filter_upwards [s.map] with _ h
    have : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 2).trans h.two
    unfold charge cost
    positivity
  · simp only [k, norm_smul, Real.norm_eq_abs, orientation_abs, one_mul]
    exact s.probe.1

lemma ray : RayBill W B b i l t :=
  ⟨s.age, s.sky, s.place, s.space, s.coord, s.jac, fun hf => cl_det s.deriv.val (s.unit hf)⟩

end Stop

structure Landing (W : Hy Way) (j : Hy ℕ) (C ξ : Hy ℝ) (B : Budget)
    (b : Hy Bool) (i : Hy UnitID) (l : Hy Label) (x : Hy (V 4)) : Prop
    extends Stop W j C ξ B b i l (x 0) where
  on : Ev (W.On b i l x)
  far : Ev (W.Far b i (x 0))

namespace Landing

variable {W : Hy Way} {j : Hy ℕ} {C ξ : Hy ℝ} {B : Budget}
  {b : Hy Bool} {i : Hy UnitID} {l : Hy Label} {x : Hy (V 4)}
  (p : Landing W j C ξ B b i l x)

include p

lemma letter : Ev (W.label b x = l) :=
  (p.good.and p.on).mono fun h => h.1.label_eq h.2

lemma foot : Ev (l.pack (x 0) = W.inv b x) :=
  (p.good.and p.on).mono fun h => (h.1.inv_eq h.2).symm

lemma met : MetFare W b x := by
  refine p.metric b ?_
  filter_upwards [p.good, p.on] with _ g hon
  have h : rad (sp x) < 0.138 := g.lanes_field b hon.lanes
  exact h.le.trans (by norm_num)

lemma key : TameAt B (fun y => W.inv b y - W.inv b x) x := by
  have h := p.coord.congr_point p.foot
  refine tame_inverse (f := W.map b i) ?_ ?_ ?_ ?_
  · simpa only [sub_sub_sub_cancel_right] using h.sub (.const h.val)
  · exact (p.unit p.far).congr (p.foot.mono fun h => by rw [h])
  · filter_upwards [p.good, p.on] with _ g hon using
      Label.cd_pack.contDiffAt.comp x
        ((g.label_cd hon.lanes).prodMk (contDiff_apply ℝ ℝ 0).contDiffAt)
  · filter_upwards [p.good, p.on] with _ g hon using (g.near_on hon).mono fun y h => by
      rw [inv, map_pack, h.1.eq]

lemma letter_tame : TameAt B (W.label b) x := by
  refine ((p.key.map Shooting.unpackL).add (.const
    (Budget.of_bound _ (p.label p.small)))).congr ?_
  refine p.letter.mono fun h => .of_forall fun y => ?_
  beta_reduce
  rw [map_sub, ← h]
  change _ = Label.unpack (W.inv b y) - Label.unpack (W.inv b x) + _
  rw [inv, inv, Label.unpack_pack, Label.unpack_pack, sub_add_cancel]

lemma proper : TameAt B (W.proper b) x := p.letter_tame.fst

lemma phase : TameAt B (W.phase b) x := by
  have h : TameAt B (fun y => W.proper b y / W.ζ i) x := by
    jgrow [p.proper, p.ζ, p.le]
  exact h.congr ((p.good.and p.on).mono fun h =>
    (h.1.near_on h.2).mono fun _ g => by simp only [Way.phase, h.1.index_eq g.1])

lemma wave : TameAt B (W.k b) x := by
  refine JAt.pi fun a => ?_
  simpa only [one_mul] using! p.proper.fderiv.clm_apply
    (.const (.const ‖(Pi.single a 1 : V 4)‖))

lemma null : TameAt B (W.nullVec b) x :=
  (tame_mv (p.met.inv.mono_budget p.le) p.wave).neg

lemma null_order : W.nullVec b x 0 ≐[B] 1 := by
  have hl : ‖(W.nullVec b x 0)⁻¹‖ ≲[B] 1 := by
    refine Budget.Bound.trans (.of_ev_eq ?_) p.probe.2
    filter_upwards [p.good, p.on] with _ g hon
    have he : (W.sky b i l (x 0)).1 = x := (W.sky_place ..).trans hon.eq
    rw [Way.nullVec, g.k_sky hon, Matrix.mulVec_smul, Sky.cov, he]
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_inv, inv_neg,
      norm_neg, norm_mul, norm_inv, Real.norm_eq_abs, Stop.orientation_abs, inv_one, one_mul]
    rfl
  have hn : Ev (W.nullVec b x 0 ≠ 0) :=
    (p.good.and p.on).mono fun h => h.1.null_ne h.2.lanes
  ugrow [hl, (p.null.apply 0).val, hn]

lemma velocity : TameAt B (W.velocity b) x := by
  unfold Way.velocity
  jgrow [p.null, p.null.apply 0, p.null_order]

lemma wave_order : ‖W.k b x‖ ≐[B] 1 := by
  have h : Ev (‖W.nullVec b x 0‖ ≤
      ‖mulVecB (m := Fin 4) (n := Fin 4)‖ * ‖(W.met b x)⁻¹‖ * ‖W.k b x‖) := by
    apply Ev.of_forall; intro
    refine (norm_le_pi_norm _ _).trans ?_
    rw [Way.nullVec, norm_neg]
    exact (show Mat 4 4 →L[ℝ] V 4 →L[ℝ] V 4 from mulVecB).le_opNorm₂ (W.met b x)⁻¹ (W.k b x)
  ugrow [h, p.null_order, p.met.inv.val, p.le, p.wave.val]

lemma phase_grad : ‖grad (W.phase b) x‖ ≐[B] 1 := by
  have h : Ev (‖grad (W.phase b) x‖ = ‖(W.ζ i)⁻¹‖ * ‖W.k b x‖) :=
    (p.good.and p.on).mono fun h => by rw [h.1.grad_phase h.2, norm_smul]
  ugrow [h, p.wave_order, p.ζ, p.le]

lemma matrix : TameAt B (fun y => jacmat (W.map b i) (W.inv b y)) x :=
  (p.jac.congr_point p.foot).comp_centered p.key

lemma determinant : (jacmat (W.map b i) (W.inv b x)).det ≐[B] 1 := by
  have h : Ev ((jacmat (W.map b i) (W.inv b x)).det =
      (jacmat (W.map b i) (l.pack (x 0))).det) := p.foot.mono fun h => by rw [h]
  ugrow [h, p.ray.det p.far]

end Landing

/-! #### Unit costs; the flux -/

structure Rich (B : Budget) (f : Hy (V 4 → ℝ)) (x : Hy (V 4)) : Prop where
  tame : TameAt B f x
  order : f x ≐[B] 1

namespace Rich

variable {B : Budget} {f g : Hy (V 4 → ℝ)} {x : Hy (V 4)}

lemma mul (h : Rich B f x) (k : Rich B g x) : Rich B (fun y => f y * g y) x where
  tame := tame_mul h.tame k.tame
  order := by ugrow [h.order, k.order]

lemma div (h : Rich B f x) (k : Rich B g x) : Rich B (fun y => f y / g y) x where
  tame := by jgrow [h.tame, k.tame, k.order]
  order := by ugrow [h.order, k.order]

lemma congr (h : Rich B f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Rich B g x where
  tame := h.tame.congr he
  order := by
    have a : Ev (g x = f x) := he.mono fun h => h.self_of_nhds
    ugrow [a, h.order]

lemma modulus (h : Rich B f x) : Rich B (fun y => |f y|) x where
  order := by ugrow [h.order]
  tame := by
    have hn : Ev (f x ≠ 0) := h.order.2.nz (.of_forall one_ne_zero)
    rcases ev_or.mp (hn.mono (q := f x < 0 ∨ 0 < f x) Ne.lt_or_gt) with a | a
    · exact h.tame.neg.congr ((h.tame.sm.and a).mono fun h =>
        (h.1.continuousAt.eventually (gt_mem_nhds h.2)).mono fun _ => abs_of_neg)
    · exact h.tame.congr ((h.tame.sm.and a).mono fun h =>
        (h.1.continuousAt.eventually (lt_mem_nhds h.2)).mono fun _ => abs_of_pos)

lemma exp_cost (h : TameAt B f x) :
    SmoothJetAt B (Real.exp (f x)) (fun y => Real.exp (f y)) x :=
  ⟨fun k => jet_exp (h.jet k), fun _ => h.sm.mono fun h => h.exp⟩

lemma exp (h : TameAt B f x) {a b : ℝ} (h' : Ev (f x ∈ Icc a b)) :
    Rich B (fun y => Real.exp (f y)) x := by
  have l : Ev (Real.exp a ≤ Real.exp (f x)) := h'.mono fun h => Real.exp_le_exp.mpr h.1
  have u : Ev (Real.exp (f x) ≤ Real.exp b) := h'.mono fun h => Real.exp_le_exp.mpr h.2
  have k : Real.exp (f x) ≐[B] 1 := by ugrow [l, u, Real.exp_pos a]
  exact ⟨(exp_cost h).mono k.1, k⟩

end Rich

namespace Landing

variable {W : Hy Way} {j : Hy ℕ} {C ξ : Hy ℝ} {B : Budget}
  {b : Hy Bool} {i : Hy UnitID} {l : Hy Label} {x : Hy (V 4)}
  (p : Landing W j C ξ B b i l x)

include p

lemma birth : TameAt B (fun y => i.age (W.clock i (W.proper b y))) x := by
  refine p.proper.comp_left (g := fun s => i.age (W.clock i s)) ?_
  exact (((p.clock p.small).mono_budget p.le).congr_point (p.letter.mono fun h => by
    rw [Way.proper, h]))

lemma fuel : Rich B (fun y => Real.exp (2 * i.age (W.clock i (W.proper b y)))) x := by
  refine Rich.exp (a := 2 * 0.11) (b := 2 * (Real.log 2 - 0.11)) (by jgrow [p.birth]) ?_
  filter_upwards [p.good, p.has, p.small, p.letter] with _ g hi hl he
  rw [Way.proper, he]
  exact ⟨mul_le_mul_of_nonneg_left (g.clock_in_slot hi hl).1.le (by norm_num),
    mul_le_mul_of_nonneg_left (g.clock_in_slot hi hl).2.le (by norm_num)⟩

lemma freight : Rich B (fun y =>
    W.vol b y * |W.nullVec b y 0| * |(jacmat (W.map b i) (W.inv b y)).det|) x :=
  Rich.mul (Rich.mul
    ⟨p.met.vol.mono_budget p.le,
      ⟨p.met.vol_order.1.mono p.le, p.met.vol_order.2.mono p.le⟩⟩
    (.modulus ⟨p.null.apply 0, p.null_order⟩))
    (.modulus ⟨tame_det p.matrix, p.determinant⟩)

lemma weighted : Rich B (fun y => Real.exp (2 * i.age (y 0)) * W.flux b y) x := by
  refine (p.fuel.div p.freight).congr ?_
  filter_upwards [p.good, p.on] with _ g hon
  refine (g.near_on hon).mono fun y h => ?_
  simp only [Way.flux, g.index_eq h.1, mul_div_assoc', ← Real.exp_add]
  congr 2
  unfold UnitID.age
  ring

lemma travel : TameAt B (fun y => i.age (y 0)) x := by
  have h := (tame_var (x := x) (B := B)).apply 0
  simpa only [UnitID.age, Pi.sub_apply, sub_add_sub_cancel] using h.add (.const p.age.abs)

lemma flux : SmoothJetAt B (Real.exp (-2 * i.age (x 0))) (W.flux b) x := by
  have h : TameAt B (fun y => -2 * i.age (y 0)) x := by jgrow [p.travel]
  simpa only [← mul_assoc, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul, mul_one] using (Rich.exp_cost h).mul p.weighted.tame

lemma flux_order : W.flux b x ≐[B] Real.exp (-2 * i.age (x 0)) := by
  simp only [neg_mul, Real.exp_neg]
  have h : Ev (0 < Real.exp (2 * i.age (x 0))) := .of_forall (Real.exp_pos _)
  ugrow [p.weighted.order, h]

lemma lane : LaneBill W B b i x :=
  ⟨p.age, p.letter_tame, p.phase, p.proper, p.wave, p.null, p.velocity, p.matrix,
    p.determinant, p.wave_order, p.null_order, p.phase_grad, p.flux, p.flux_order, p.weighted.tame⟩

end Landing

/-! ### Paying for stops -/

lemma tier_exp {a : Hy ℝ} (ha : a ≲[tier] 1) : Real.exp a ≲[tier] 1 := by
  obtain ⟨r, hr, h⟩ := tier_limit ha
  exact Budget.Bound.trans (.of_le (.of_forall (Real.exp_pos _).le)
    (h.mono fun h => Real.exp_le_exp.mpr ((le_abs_self _).trans h))) (hr.map Real.exp).level_bound

lemma tier_subpow (K : Hy ℝ) : tier ≤ Budget.subpow 1 K := by
  intro a h
  obtain ⟨r, hr, h⟩ := Budget.ok_level_iff.mp h
  exact (Budget.subpow 1 K).down (h.mono fun h => h.trans (le_abs_self _)) (hr.subpow_ok K)

lemma budget_exp {K a : Hy ℝ} (hk : Huge 1 K) (ha : a ≺ Real.log K) :
    Real.exp a ≲[.subpow 0 K] 1 := by
  have hk₀ : Huge 0 K := fun _ h => hk _ (h.mono (by decide))
  refine (Budget.bound_one _).mpr (hk₀.subpow_ok_iff.mpr fun ε he he' => ?_)
  obtain ⟨r, hr⟩ := std_zero_iff.mp he
  have hp : 0 < r := ev_const.mp ((hr.and he').mono fun h => by rw [← h.1]; exact h.2)
  have l : Ev (a ≤ Real.log K * r) := by ugrow [ha, hp, hk.log.pos]
  filter_upwards [hr, l, hk.pos] with _ hr l h
  rw [abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos h, hr]
  exact Real.exp_le_exp.mpr l

lemma charge_short {C ξ s t : Hy ℝ} (hc : C ≲[tier] 1) (hξ : ξ ≺ 1)
    (hs : s ≲[tier] 1) (ht : t ≲[tier] 1) : cost C ξ s t ≲[tier] 1 :=
  (hc.mul_left (tier_exp (by ugrow [hξ, hs, ht]))).add ht.abs

lemma tier_long {K : Hy ℝ} (hk : Huge 1 K) : tier ≤ Budget.subpow 0 K :=
  (tier_subpow K).trans (hk.subpow_anti (by decide))

lemma charge_long {C ξ s t K h : Hy ℝ} (hk : Huge 1 K)
    (hc : C ≲[tier] 1) (hξ : ξ ≺ 1) (hs : s ≲[tier] 1)
    (ht : Ev (s ≤ t)) (hu : Ev (t ≤ 100 * h)) (hh : h ≲[.subpow 0 K] 1)
    (hr : ξ * h ≺ Real.log K) :
    cost C ξ s t ≲[.subpow 0 K] 1 := by
  have hb : Ev (|t| ≤ |s| + 100 * |h|) := by
    filter_upwards [ht, hu] with _ ht hu
    apply abs_le.mpr
    constructor <;> linarith only [ht, hu, abs_nonneg s, abs_nonneg h, neg_le_abs s, le_abs_self h]
  have hl := tier_long hk
  refine ((hc.mono hl).mul_left (budget_exp hk ?_)).add ?_
  · have h' : s ≺ Real.log K := by
      ugrow [hs, tier_subpow (Real.log K), hk.log.one_strict]
    ugrow [hr, hξ, h', hb]
  · ugrow [hl, hs, hb, hh]

namespace Deck

variable {W : Hy Way} {j : Hy ℕ} {C ξ K : Hy ℝ} {H : Hy (UnitID → ℝ)}
  (d : Deck W j C ξ) {b : Hy Bool} {i : Hy UnitID} {l : Hy Label} {t : Hy ℝ}
  (hξ : ξ ≺ 1) (hk : Huge 1 K)
  (hp : ∀ i : Hy UnitID, Ev (W.has i) →
    H i ≲[Budget.subpow 0 K] 1 ∧ ξ * H i ≺ Real.log K)

include d

lemma post (hi : Ev (W.has i)) : Post W j C ξ i := ⟨d, hi⟩

include hξ

lemma short (hi : Ev (W.has i)) (hl : Ev (l ∈ W.labels i))
    (ht : Ev (W.start b i l ≤ t)) (ha : i.age t ≲[tier] 1) :
    Stop W j C ξ tier b i l t :=
  ⟨d.post hi, le_rfl, hl, ht,
    charge_short d.budget hξ ((d.post hi).start_age b hl) ha⟩

include hk hp

lemma long (hi : Ev (W.has i)) (hl : Ev (l ∈ W.labels i))
    (ht : Ev (W.start b i l ≤ t)) (ha : Ev (i.age t ≤ 100 * H i)) :
    Stop W j C ξ (.subpow 0 K) b i l t :=
  ⟨d.post hi, tier_long hk, hl, ht,
    charge_long hk d.budget hξ ((d.post hi).start_age b hl)
      (ht.mono fun h => sub_le_sub_right h _) ha (hp i hi).1 (hp i hi).2⟩

/-- With the local zoom module for completing packet estimates, this
gives the Rig in the laser experiment. -/
lemma rig (fare : ∀ i : Hy UnitID, Post W j C ξ i → Fare W i) :
    Rig W K H where
  good := d.good
  huge := hk
  ticks := d.ticks
  count := d.count
  fare hi := fare _ (d.post hi)
  fine := ⟨dust j, .of_forall (dust_pos _), d.dust_tiny,
    fun _ hi => (d.post hi).fine⟩
  metric := d.metric
  cabinet := d.cabinet
  ray_short hi hl ht ha := (d.short hξ hi hl ht ha).ray
  ray hi hl ht ha := (d.long hξ hk hp hi hl ht ha).ray
  lane_short hon hf ha := Landing.lane
    ⟨d.short hξ (hon.mono fun h => h.has) (hon.mono fun h => h.small)
      (hon.mono fun h => h.after.le) ha, hon, hf⟩
  lane hon hf ha := Landing.lane
    ⟨d.long hξ hk hp (hon.mono fun h => h.has) (hon.mono fun h => h.small)
      (hon.mono fun h => h.after.le) ha, hon, hf⟩

end Deck
end Weather
end Way

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
